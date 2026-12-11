# Per-strategy results for gap triage (WP5 of Notes/benchmark_and_gap_plan.md).
# Runs every strategy of `Portfolio.wide_strategies(width)` alone, for the full
# limit, on every problem of a split, one strategy per scheduler, and writes
# one CSV row per (problem, strategy).
#
# Every problem is lowered once and its strategies run one after another, so only
# `--concurrency` lowered problems are in memory at a time. Splits other than the
# corpus tiers are read from benchmarks/manifests/tptp_thf0_<split>.txt (e.g. train).
#
# Usage (in astraea/): mix run ../scripts/astraea_per_strategy.exs dev|train \
#   [--width 16] [--timeout MS] [--concurrency N] [--csv PATH] [--problems A,B,...]
alias Astraea.{Portfolio, TptpCorpus, TptpLower}

args = System.argv()
split = Enum.at(args, 0, "dev")
if String.contains?(split, "holdout"), do: raise("refusing the holdout split")

opt = fn name, default, parse ->
  case Enum.find_index(args, &(&1 == name)) do
    nil -> default
    i -> parse.(Enum.at(args, i + 1))
  end
end

width = opt.("--width", 16, &String.to_integer/1)
timeout_ms = opt.("--timeout", 2_500, &String.to_integer/1)
conc = opt.("--concurrency", System.schedulers_online(), &String.to_integer/1)
csv = opt.("--csv", "per_strategy.csv", & &1)
only = opt.("--problems", nil, &String.split(&1, ",", trim: true))

root = TptpCorpus.default_tptp_root()

entries =
  if split in ~w(smoke dev extended) do
    TptpCorpus.load_split_entries(String.to_existing_atom(split))
  else
    cat = TptpCorpus.load_catalog_map()

    Path.join([__DIR__, "..", "benchmarks", "manifests", "tptp_thf0_#{split}.txt"])
    |> File.read!()
    |> String.split()
    |> Enum.map(&Map.fetch!(cat, &1))
  end

entries = if only, do: Enum.filter(entries, &(&1.problem in only)), else: entries
strategies = Portfolio.wide_strategies(width)
total = length(entries)
counter = :atomics.new(1, [])

row = fn e, name, res, ms ->
  {tag, stats} =
    case res do
      {t, _steps, s} when is_map(s) -> {t, s}
      {t, s} when is_map(s) -> {t, s}
      {t, _} -> {t, %{}}
      t -> {t, %{}}
    end

  reasons = stats |> Map.get(:incomplete_reasons, []) |> Enum.map_join(";", &inspect/1) |> String.replace(",", ";")

  Enum.join(
    [e.problem, e.status, e.rating, name, tag, ms, Map.get(stats, :iterations, ""),
     Map.get(stats, :active_clauses, ""), Map.get(stats, :passive_clauses, ""),
     Map.get(stats, :complete, ""), reasons],
    ","
  )
end

run_problem = fn e ->
  path = Path.join(root, e.rel_path)

  lowered =
    Task.async(fn -> TptpLower.from_file(path, tptp_root: root) end)
    |> Task.yield(120_000)
    |> Kernel.||({:error, :lower_timeout})
    |> case do
      {:ok, {:ok, low}} -> {:ok, low}
      {:ok, err} -> err
      err -> err
    end

  lines =
    for {name, sopts} <- strategies do
      t0 = System.monotonic_time(:millisecond)

      res =
        case lowered do
          {:ok, low} ->
            task =
              Task.async(fn ->
                Portfolio.prove_lowered(low,
                  strategies: [{name, sopts}],
                  timeout_ms: timeout_ms,
                  problem_path: path,
                  compress: false
                )
              end)

            case Task.yield(task, timeout_ms * 4 + 30_000) || Task.shutdown(task, :brutal_kill) do
              {:ok, r} -> r
              _ -> :killed
            end

          err ->
            err
        end

      row.(e, name, res, System.monotonic_time(:millisecond) - t0)
    end

  idx = :atomics.add_get(counter, 1, 1)
  if rem(idx, 50) == 0, do: IO.puts("#{idx}/#{total}")
  Enum.join(lines, "\n") <> "\n"
end

File.write!(csv, "problem,status,rating,strategy,result,ms,iterations,active,passive,complete,incomplete\n")

entries
|> Task.async_stream(run_problem,
  max_concurrency: conc,
  ordered: false,
  timeout: :infinity
)
|> Enum.each(fn {:ok, lines} -> File.write!(csv, lines, [:append]) end)

IO.puts("wrote #{csv}")
