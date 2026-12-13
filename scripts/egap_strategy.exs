# One Astraea strategy alone on one problem, for release `eval` runs:
#   bin/astraea_release eval 'Code.eval_file("egap_strategy.exs")' PROBLEM STRATEGY MS
# STRATEGY is a `Portfolio.wide_strategies/0` name or one of the variants below.
[path, strat, ms] = System.argv()
w = Astraea.Portfolio.wide_strategies()
g = Keyword.fetch!(w, :goal_standard)

opts =
  case strat do
    "goal_ordered_negmax" -> Keyword.merge(g, ordered: true, literal_selection: :neg_max)
    "goal_ordered" -> Keyword.put(g, :ordered, true)
    "goal_nolim" -> Keyword.merge(g, max_clause_weight: nil, max_clause_lits: nil)
    name -> Keyword.fetch!(w, String.to_existing_atom(name))
  end

{:ok, low} = Astraea.TptpLower.from_file(path, tptp_root: System.get_env("TPTP"))
t0 = System.monotonic_time(:millisecond)
r = Astraea.Prover.prove_lowered(low, opts ++ [timeout_ms: String.to_integer(ms)])
dt = System.monotonic_time(:millisecond) - t0

# `Prover` passes every refutation through `ProofChecker.verify_refutation/2`
# before it returns `:proved` (prover.ex), so `:proved` is a checked proof.
status =
  case r do
    {:proved, _steps, _} -> "Theorem"
    {tag, _} -> to_string(tag)
    other -> inspect(other)
  end

IO.puts("% SZS status #{status} : #{dt} ms")
