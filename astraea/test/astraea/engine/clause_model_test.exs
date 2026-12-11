defmodule Astraea.Engine.ClauseModelTest do
  use ExUnit.Case, async: true

  alias Astraea.Engine.{ClauseModel, PassiveQueue}
  alias Astraea.Prover

  @src """
  thf(p_type, type, p: $i > $o).
  thf(q_type, type, q: $i > $o).
  thf(r_type, type, r: $i > $o).
  thf(a_type, type, a: $i).
  thf(b_type, type, b: $i).
  thf(ax1, axiom, p @ a).
  thf(ax2, axiom, ! [X: $i]: ((p @ X) => (q @ X))).
  thf(ax3, axiom, r @ b).
  thf(ax4, axiom, ! [X: $i]: ((r @ X) => (p @ X))).
  thf(c, conjecture, q @ a).
  """

  test "the :learned priority pops the item with the highest logit first" do
    q =
      [learned: 1]
      |> PassiveQueue.new(fn item -> -item.logit end)
      |> PassiveQueue.insert(%{id: 1, score: 0, logit: 0.5})
      |> PassiveQueue.insert(%{id: 2, score: 0, logit: 2.0})
      |> PassiveQueue.insert(%{id: 3, score: 0, logit: -1.0})

    {first, q} = PassiveQueue.pop(q)
    {second, _q} = PassiveQueue.pop(q)
    assert {first.id, second.id} == {2, 1}
  end

  test "trace_given labels the given clauses of a verified proof" do
    {:proved, steps, stats} =
      Prover.prove_string(@src, timeout_ms: 3_000, trace_given: true, clause_model: false)

    trace = stats.given_trace
    assert trace != []

    assert Enum.all?(trace, fn {feats, label} ->
             length(feats) == ClauseModel.num_features() and label in [0, 1]
           end)

    assert Enum.any?(trace, &(elem(&1, 1) == 1))
    assert Enum.count(trace, &(elem(&1, 1) == 1)) <= length(steps)
  end

  test "a trained model guides the prover to a verified proof" do
    {:proved, _steps, stats} =
      Prover.prove_string(@src, timeout_ms: 3_000, trace_given: true, clause_model: false)

    samples = Enum.map(stats.given_trace, fn {f, l} -> {f, l, 1.0} end)
    model = ClauseModel.train(samples, epochs: 30, hidden: 4)

    assert is_float(ClauseModel.logit(model, samples |> hd() |> elem(0)))
    assert {:proved, _, _} = Prover.prove_string(@src, timeout_ms: 3_000, clause_model: model)
  end

  test "clauses derived from guessing rules are tracked and become features" do
    # Not a theorem (a, b, c may be equal), so the search keeps guessing `R`.
    src = """
    thf(a_type, type, a: $i).
    thf(b_type, type, b: $i).
    thf(c_type, type, c: $i).
    thf(c, conjecture, ? [R: $i > $o]: ((R @ a) & (R @ b) & ~ (R @ c))).
    """

    {_, stats} =
      Prover.prove_string(src,
        timeout_ms: 500,
        trace_given: true,
        clause_model: false,
        prim_subst: 2
      )

    assert stats.guessed_clauses > 0

    info = %{
      num_lits: 1,
      weight: 1,
      depth: 1,
      num_fvars: 0,
      max_lit_weight: 1,
      iteration: 1,
      fv: List.duplicate(0, 16),
      guess: 0b101
    }

    {:ok, low} = Astraea.TptpLower.from_string("thf(a_type, type, a: $i).")
    feats = ClauseModel.features(low.arena, [], info, MapSet.new())
    # The guess bits follow the 14 base features.
    assert Enum.slice(feats, 14, 6) == [1.0, 0.0, 1.0, 0.0, 0.0, 0.0]
    assert length(ClauseModel.with_goal(feats, false)) == ClauseModel.num_features()
  end
end
