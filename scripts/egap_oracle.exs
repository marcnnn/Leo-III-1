# Oracle-axiom triage for any TPTP problem (THF, TFF, FOF), extending the
# Entry 019/028 method beyond the THF catalog.
#
#   cd astraea && mix run ../scripts/egap_oracle.exs --list pairs.tsv \
#     --root $TPTP --timeout 60000 --sweep-ms 15000 \
#     --modes full_schedule,core_schedule,core_sweep --out triage.csv
#
# pairs.tsv: <problem path>\t<external proof path> per line (E or Vampire
# output with `--proof-object`). The core is the set of input formulas the proof
# cites (`Astraea.External.Reconstruct.core_names/1`); the reduced problem keeps
# definitions + core.
#   full_schedule / core_schedule: the default 1-core `Astraea.Schedule`,
#   core_sweep: each strategy of `Portfolio.wide_strategies/0` alone on the core
#     (SInE off) for --sweep-ms, so "some strategy proves it" (schedule/time
#     share) can be told apart from "no strategy does" (search or calculus).
# Every proof is LCF-checked by the prover. One CSV row per run.

alias Astraea.{TptpLower, Prover, Schedule, Portfolio}
alias Astraea.External.Reconstruct

{args, _, _} =
  OptionParser.parse(System.argv(),
    strict: [list: :string, root: :string, timeout: :integer, sweep_ms: :integer,
             modes: :string, out: :string]
  )

root = Path.expand(args[:root] || System.get_env("TPTP") || Astraea.TptpCorpus.default_tptp_root())
timeout = Keyword.get(args, :timeout, 60_000)
sweep_ms = Keyword.get(args, :sweep_ms, 15_000)
modes = args |> Keyword.get(:modes, "full_schedule,core_schedule,core_sweep") |> String.split(",")
out = args[:out]

pairs =
  args
  |> Keyword.fetch!(:list)
  |> File.read!()
  |> String.split("\n", trim: true)
  |> Enum.map(&String.split(&1, "\t"))

summarize = fn result, ms ->
  {status, st} =
    case result do
      {:proved, _steps, st} -> {"proved", st}
      {:error, reason} -> {"error:" <> String.slice(inspect(reason), 0, 60), %{}}
      {tag, st} when is_map(st) -> {to_string(tag), st}
      other -> {"other:" <> String.slice(inspect(other), 0, 60), %{}}
    end

  given = Map.get(st, :iterations, 0)
  {status, given, Float.round(given * 1000 / max(ms, 1), 1), Map.get(st, :winning_strategy, "")}
end

timed = fn f ->
  t0 = System.monotonic_time(:millisecond)
  r = f.()
  {r, System.monotonic_time(:millisecond) - t0}
end

header = "problem,mode,strategy,axioms,core,status,ms,given,given_per_s,winner"
IO.puts(header)
if out, do: File.write!(out, header <> "\n")

emit = fn fields ->
  row = Enum.join(fields, ",")
  IO.puts(row)
  if out, do: File.write!(out, row <> "\n", [:append])
end

for [path, proof] <- pairs do
  name = Path.basename(path, ".p")
  core =
    proof
    |> File.read!()
    |> String.split("\n")
    |> Enum.drop_while(&(not String.contains?(&1, "SZS output start")))
    |> Reconstruct.core_names()

  case TptpLower.from_file(path, tptp_root: root) do
    {:error, reason} ->
      emit.([name, "lower", "", 0, MapSet.size(core), "error:" <> String.slice(inspect(reason), 0, 60), 0, 0, 0, ""])

    {:ok, lowered} ->
      reduced = %{
        lowered
        | axioms:
            Enum.filter(lowered.axioms, fn {n, role, _} ->
              role == "definition" or MapSet.member?(core, n)
            end)
      }

      for mode <- modes do
        problem = if String.starts_with?(mode, "full"), do: lowered, else: reduced

        if String.ends_with?(mode, "sweep") do
          goal = Keyword.fetch!(Portfolio.wide_strategies(), :goal_standard)
          # Ordered resolution/superposition variants (no wide strategy is ordered).
          variants = [
            goal_ordered: Keyword.put(goal, :ordered, true),
            goal_ordered_negmax: Keyword.merge(goal, ordered: true, literal_selection: :neg_max)
          ]

          for {sname, sopts} <- Portfolio.wide_strategies() ++ variants do
            opts = sopts |> Keyword.put(:sine_limit, nil) |> Keyword.put(:sine, nil)
            {r, ms} = timed.(fn -> Prover.prove_lowered(problem, opts ++ [timeout_ms: sweep_ms]) end)
            {status, given, gps, _} = summarize.(r, ms)
            emit.([name, mode, sname, length(problem.axioms), MapSet.size(core), status, ms, given, gps, ""])
          end
        else
          {r, ms} = timed.(fn -> Schedule.prove_lowered(problem, timeout_ms: timeout, cores: 1) end)
          {status, given, gps, win} = summarize.(r, ms)
          emit.([name, mode, "schedule", length(problem.axioms), MapSet.size(core), status, ms, given, gps, win])
        end
      end
  end
end
