# Usage: mix run ../scripts/astraea_avatar_ablation.exs dev|smoke [concurrency] [--runs N] [--timeout MS] [--csv PATH] [--force]
#
# AVATAR ablation: each AVATAR default strategy alone, with AVATAR off, with every
# component active (label mode), model-guided, and model-guided with the other
# branch choices. Prints solved, wrong answers and crashes per configuration and
# run, and the problems one mode solves that AVATAR off does not. Refuses to start
# while the machine's load exceeds half its cores, unless `--force`.
alias Astraea.{Portfolio, TptpCorpus}

args = System.argv()
split = String.to_existing_atom(Enum.at(args, 0, "dev"))

conc =
  case Integer.parse(Enum.at(args, 1, "")) do
    {n, _} -> n
    :error -> 4
  end

opt = fn name, default ->
  case Enum.find_index(args, &(&1 == name)) do
    nil -> default
    i -> Enum.at(args, i + 1)
  end
end

runs = String.to_integer(opt.("--runs", "2"))
timeout_ms = String.to_integer(opt.("--timeout", "2500"))
csv = opt.("--csv", "avatar_ablation_#{split}_#{timeout_ms}ms.csv")

cores = System.schedulers_online()

case File.read("/proc/loadavg") do
  {:ok, text} ->
    load = text |> String.split() |> hd() |> String.to_float()
    IO.puts("load #{load} on #{cores} cores")

    if load > cores / 2 and "--force" not in args do
      IO.puts("machine is busy; rerun later or pass --force")
      System.halt(1)
    end

  {:error, _} ->
    IO.puts("no /proc/loadavg; not checking load")
end

root = TptpCorpus.default_tptp_root()
entries = TptpCorpus.load_split_entries(split)
strats = Map.new(Portfolio.default_strategies())

modes = [
  off: [avatar: false],
  label: [avatar: true, avatar_model: false],
  model: [avatar: true],
  model_last: [avatar: true, avatar_branch: :last],
  model_random: [avatar: true, avatar_branch: {:random, 1}]
]

positive = ["Theorem", "Unsatisfiable", "ContradictoryAxioms"]
negative = ["CounterSatisfiable", "Satisfiable"]
proof_szs = [:theorem, :unsatisfiable, :contradictory_axioms]
model_szs = [:counter_satisfiable, :satisfiable]

configs =
  for run <- 1..runs, name <- [:sine_tight_unit, :broad_breadth], {mode, mode_opts} <- modes,
      do: {run, name, mode, Keyword.merge(strats[name], mode_opts)}

rows =
  Enum.flat_map(configs, fn {run, name, mode, opts} ->
    results =
      entries
      |> Task.async_stream(
        fn e ->
          t0 = System.monotonic_time(:millisecond)

          res =
            try do
              Portfolio.prove_file(Path.join(root, e.rel_path),
                tptp_root: root,
                timeout_ms: timeout_ms,
                strategies: [{name, opts}]
              )
            rescue
              err -> {:error, {:crash, Exception.message(err)}}
            end

          {e, res, System.monotonic_time(:millisecond) - t0}
        end,
        max_concurrency: conc,
        timeout: timeout_ms * 10,
        on_timeout: :kill_task
      )
      |> Enum.zip(entries)
      |> Enum.map(fn
        {{:ok, r}, _} -> r
        {{:exit, _}, e} -> {e, {:error, :killed}, timeout_ms * 10}
      end)

    rows =
      for {e, res, ms} <- results do
        stats =
          case res do
            {_, _, s} when is_map(s) -> s
            {_, s} when is_map(s) -> s
            _ -> %{}
          end

        szs = Portfolio.szs_status(res)

        wrong =
          (e.status in positive and szs in model_szs) or
            (e.status in negative and szs in proof_szs)

        %{
          run: run,
          strategy: name,
          mode: mode,
          problem: e.problem,
          status: e.status,
          szs: szs,
          solved: szs in proof_szs or szs in model_szs,
          wrong: wrong,
          crash: szs == :error,
          ms: ms,
          iterations: Map.get(stats, :iterations, ""),
          avatar_splits: Map.get(stats, :avatar_splits, ""),
          avatar_models: Map.get(stats, :avatar_models, ""),
          avatar_locked: Map.get(stats, :avatar_locked, ""),
          avatar_unchecked: :avatar_unchecked in Map.get(stats, :incomplete_reasons, [])
        }
      end

    count = fn key -> Enum.count(rows, & &1[key]) end

    IO.puts(
      "run #{run} #{name} #{mode}: solved #{count.(:solved)}/#{length(rows)}, " <>
        "wrong #{count.(:wrong)}, crashes #{count.(:crash)}"
    )

    for r <- rows, r.wrong, do: IO.puts("  WRONG #{r.problem} expected #{r.status} got #{r.szs}")
    rows
  end)

columns = [
  :run, :strategy, :mode, :problem, :status, :szs, :solved, :wrong, :crash, :ms, :iterations,
  :avatar_splits, :avatar_models, :avatar_locked, :avatar_unchecked
]

File.write!(
  csv,
  Enum.join(columns, ",") <>
    "\n" <> Enum.map_join(rows, "\n", fn r -> Enum.map_join(columns, ",", &r[&1]) end) <> "\n"
)

IO.puts("\nwrote #{csv}")

# Problems solved in some run of a mode but in no run with AVATAR off, and back.
solved_by = fn name, mode ->
  for r <- rows, r.strategy == name, r.mode == mode, r.solved, into: MapSet.new(), do: r.problem
end

for name <- [:sine_tight_unit, :broad_breadth], {mode, _} <- modes, mode != :off do
  off = solved_by.(name, :off)
  on = solved_by.(name, mode)

  IO.puts(
    "#{name} #{mode} vs off: +#{MapSet.size(MapSet.difference(on, off))} " <>
      "-#{MapSet.size(MapSet.difference(off, on))}"
  )
end
