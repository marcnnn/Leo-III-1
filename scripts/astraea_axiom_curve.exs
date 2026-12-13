# Robustness against irrelevant axioms (Entry 021 experiment, repeatable).
#
#   mix run ../scripts/astraea_axiom_curve.exs --names AGT029^1,ITP124^1 \
#     --proofs ~/tmp/axcurve --model ~/tmp/axcurve/s1_p1.etf \
#     --ks 0,2,4,6,8,12,16,20,32,64,all --timeout 10000 --mode goal,schedule \
#     --out /tmp/curve.csv
#
# For each problem the axioms cited by the external (E/Vampire) proof form the
# core. The remaining non-definition axioms are ranked by the premise model
# (`--model`, an `Astraea.Engine.ClauseModel` file) or, without a model, kept in
# file order. The problem is reduced to definitions + core + the k best-ranked
# extras ("all" = the unreduced problem) and proved with
#   * `goal`: the `:goal_standard` strategy alone, SInE off (core + k is the
#     premise set already), or
#   * `schedule`: the default 1-core `Astraea.Schedule` (its own SInE), or
#   * `premise<N>`: `:goal_standard` keeping the premise model's top N axioms
#     (use with k = all).
# Every proof is LCF-checked by the prover. One CSV row per (problem, k, mode):
# status, wall ms, given clauses, given clauses per second.

alias Astraea.{Clausifier, TptpLower, Prover, Schedule, Portfolio}
alias Astraea.Engine.{ClauseModel, PremiseModel}
alias Astraea.External.Reconstruct

{args, _, _} =
  OptionParser.parse(System.argv(),
    strict: [
      names: :string,
      proofs: :string,
      model: :string,
      ks: :string,
      timeout: :integer,
      mode: :string,
      out: :string,
      cores: :integer,
      profile: :boolean,
      opts: :string
    ]
  )

repo = Path.expand("..", File.cwd!())
root = Astraea.TptpCorpus.default_tptp_root()
proofs = args |> Keyword.get(:proofs, "~/tmp/axcurve") |> Path.expand()
timeout = Keyword.get(args, :timeout, 10_000)
modes = args |> Keyword.get(:mode, "goal") |> String.split(",")
out = Keyword.get(args, :out)
cores = Keyword.get(args, :cores, 1)
profile? = Keyword.get(args, :profile, false)
if profile?, do: Mix.ensure_application!(:tools)

ks =
  args
  |> Keyword.get(:ks, "0,2,4,6,8,12,16,20,32,64,all")
  |> String.split(",")
  |> Enum.map(fn
    "all" -> :all
    k -> String.to_integer(k)
  end)

model = if path = args[:model], do: ClauseModel.cached(Path.expand(path))

catalog =
  repo
  |> Path.join("benchmarks/manifests/thf_catalog.csv")
  |> File.stream!()
  |> Stream.drop(1)
  |> Map.new(fn line ->
    [name, _, _, rel | _] = String.split(line, ",")
    {name, rel}
  end)

core_of = fn name ->
  Enum.find_value(["E", "V"], fn tag ->
    file = Path.join(proofs, "#{tag}_#{name}.out")

    if File.exists?(file) and File.read!(file) =~ "SZS output start" do
      file
      |> File.read!()
      |> String.split("\n")
      |> Enum.drop_while(&(not String.contains?(&1, "SZS output start")))
      |> Reconstruct.core_names()
    end
  end)
end

# `--opts "sos: true"`: extra prover options on top of `goal_standard`.
extra_opts =
  case args[:opts] do
    nil -> []
    text -> text |> then(&Code.eval_string("[" <> &1 <> "]")) |> elem(0)
  end

goal_opts =
  Portfolio.default_strategies()
  |> Keyword.fetch!(:goal_standard)
  |> Keyword.put(:sine_limit, nil)
  |> Keyword.merge(extra_opts)

run = fn reduced, mode ->
  t0 = System.monotonic_time(:millisecond)

  result =
    case mode do
      "goal" ->
        Prover.prove_lowered(reduced, goal_opts ++ [timeout_ms: timeout])

      "schedule" ->
        Schedule.prove_lowered(reduced, timeout_ms: timeout, cores: cores)

      # `premise<N>`: goal_standard on the given problem, the premise model's
      # top N axioms instead of SInE (Entry 021 configuration P1).
      "premise" <> n ->
        opts =
          goal_opts
          |> Keyword.put(:sine_limit, String.to_integer(n))
          |> Keyword.put(:premise_model, model || raise("premise mode needs --model"))

        Prover.prove_lowered(reduced, opts ++ [timeout_ms: timeout])
    end

  ms = System.monotonic_time(:millisecond) - t0

  {status, st} =
    case result do
      {:proved, _steps, st} -> {"proved", st}
      {:error, reason} -> {"error:" <> String.slice(inspect(reason), 0, 40), %{}}
      {tag, st} when is_map(st) -> {to_string(tag), st}
      other -> {"other:" <> String.slice(inspect(other), 0, 40), %{}}
    end

  given = Map.get(st, :iterations, 0)
  {status, ms, given, Float.round(given * 1000 / max(ms, 1), 1), Map.get(st, :winning_strategy, "")}
end

header = "problem,k,mode,axioms,core,worst_core_rank,status,ms,given,given_per_s,strategy"
IO.puts(header)
if out, do: File.write!(out, header <> "\n")

for name <- String.split(Keyword.fetch!(args, :names), ",") do
  core = core_of.(name) || raise "no external proof for #{name}"
  {:ok, lowered} = TptpLower.from_file(Path.join(root, catalog[name]))

  ranked =
    case model do
      nil ->
        Enum.map(Clausifier.premise_samples(lowered), &elem(&1, 0))

      m ->
        lowered |> Clausifier.premise_samples() |> then(&PremiseModel.rank(m, &1))
    end

  worst_core_rank =
    ranked
    |> Enum.with_index(1)
    |> Enum.filter(fn {ax, _} -> MapSet.member?(core, ax) end)
    |> Enum.map(&elem(&1, 1))
    |> Enum.max(fn -> 0 end)

  extras = Enum.reject(ranked, &MapSet.member?(core, &1))

  for k <- ks, mode <- modes do
    reduced =
      case k do
        :all ->
          lowered

        k ->
          keep = MapSet.union(core, MapSet.new(Enum.take(extras, k)))

          axioms =
            Enum.filter(lowered.axioms, fn {n, role, _} ->
              role == "definition" or MapSet.member?(keep, n)
            end)

          %{lowered | axioms: axioms}
      end

    {status, ms, given, gps, strat} =
      if profile? do
        # Own (exclusive) time per function, all processes the run spawns.
        {r, {:call_time, rows}} =
          :tprof.profile(fn -> run.(reduced, mode) end, %{
            type: :call_time,
            report: :return,
            set_on_spawn: true
          })
          |> then(fn {r, prof} -> {r, :tprof.inspect(prof, :total, :measurement)} end)
          |> then(fn {r, %{all: {:call_time, _total, rows}}} -> {r, {:call_time, rows}} end)

        total = Enum.reduce(rows, 0, fn row, acc -> acc + elem(row, 3) end)
        IO.puts("# profile #{name} k=#{k} #{mode}: total #{div(total, 1000)} ms own time (all processes)")

        rows
        |> Enum.sort_by(&(-elem(&1, 3)))
        |> Enum.take(40)
        |> Enum.each(fn {m, {f, a}, calls, t, _, _} ->
          IO.puts("#   #{Float.round(100 * t / max(total, 1), 1)}%  #{inspect(m)}.#{f}/#{a}  calls=#{calls}")
        end)

        by_mod =
          rows
          |> Enum.group_by(&elem(&1, 0), &elem(&1, 3))
          |> Enum.map(fn {m, ts} -> {m, Enum.sum(ts)} end)
          |> Enum.sort_by(&(-elem(&1, 1)))
          |> Enum.take(15)

        for {m, t} <- by_mod, do: IO.puts("# mod #{Float.round(100 * t / max(total, 1), 1)}%  #{inspect(m)}")
        r
      else
        run.(reduced, mode)
      end

    row =
      Enum.join(
        [name, k, mode, length(reduced.axioms), MapSet.size(core), worst_core_rank, status, ms,
         given, gps, strat],
        ","
      )

    IO.puts(row)
    if out, do: File.write!(out, row <> "\n", [:append])
  end
end
