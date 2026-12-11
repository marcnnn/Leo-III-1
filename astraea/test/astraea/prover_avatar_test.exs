defmodule Astraea.ProverAvatarTest do
  use ExUnit.Case, async: true
  alias Astraea.Arena
  alias Astraea.ProofChecker
  alias Astraea.Prover

  setup do
    arena = Arena.new()
    {:ok, arena: arena}
  end

  test "proves propositional problem requiring AVATAR clause splitting with LCF certificate", %{
    arena: arena
  } do
    # Axioms (no unit clauses on p or q):
    # 1. p | q
    # 2. ~p | r
    # 3. ~q | r
    # 4. ~r
    {arena, p} = Arena.mk_const(arena, "p", :o)
    {arena, q} = Arena.mk_const(arena, "q", :o)
    {arena, r} = Arena.mk_const(arena, "r", :o)

    clauses = [
      MapSet.new([{:pos, p}, {:pos, q}]),
      MapSet.new([{:neg, p}, {:pos, r}]),
      MapSet.new([{:neg, q}, {:pos, r}]),
      MapSet.new([{:neg, r}])
    ]

    assert {:proved, steps, stats} = Prover.prove_clauses(arena, clauses, avatar: true)
    assert stats.avatar_splits >= 1
    assert :ok == ProofChecker.verify_refutation(stats.arena, steps)
  end

  test "proves first-order problem with independent ground components under AVATAR", %{
    arena: arena
  } do
    # Problem:
    # 1. p(a) | q(b)
    # 2. ~p(X) | r(X)
    # 3. ~q(Y) | r(Y)
    # 4. ~r(a)
    # 5. ~r(b)
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, b} = Arena.mk_const(arena, "b", :i)
    {arena, p} = Arena.mk_const(arena, "p", {:arrow, :i, :o})
    {arena, q} = Arena.mk_const(arena, "q", {:arrow, :i, :o})
    {arena, r} = Arena.mk_const(arena, "r", {:arrow, :i, :o})
    {arena, x} = Arena.mk_fvar(arena, 1, :i)
    {arena, y} = Arena.mk_fvar(arena, 2, :i)

    {arena, pa} = Arena.mk_app(arena, p, a)
    {arena, qb} = Arena.mk_app(arena, q, b)
    {arena, px} = Arena.mk_app(arena, p, x)
    {arena, rx} = Arena.mk_app(arena, r, x)
    {arena, qy} = Arena.mk_app(arena, q, y)
    {arena, ry} = Arena.mk_app(arena, r, y)
    {arena, ra} = Arena.mk_app(arena, r, a)
    {arena, rb} = Arena.mk_app(arena, r, b)

    clauses = [
      MapSet.new([{:pos, pa}, {:pos, qb}]),
      MapSet.new([{:neg, px}, {:pos, rx}]),
      MapSet.new([{:neg, qy}, {:pos, ry}]),
      MapSet.new([{:neg, ra}]),
      MapSet.new([{:neg, rb}])
    ]

    assert {:proved, steps, stats} = Prover.prove_clauses(arena, clauses, avatar: true)
    assert stats.avatar_splits >= 1
    assert :ok == ProofChecker.verify_refutation(stats.arena, steps)
  end

  test "a guarded clause does not delete a clause with fewer guards", %{arena: arena} do
    # 1. p(X) | q               splits into p(X) <- [A] and q <- [B]
    # 2. p(Y) | s(g(g(g(Y))))  unsplittable, subsumed by p(X) but not under [A]
    # 3. ~p(c)                 refutes [A]
    # 4. ~s(g(g(g(c))))        with 2 and 3 the problem is unsatisfiable
    # Weight-only selection activates p(X) <- [A] before the heavy clause 2. If it
    # deleted clause 2, the run saturated as `complete` once [A] was refuted.
    {arena, c} = Arena.mk_const(arena, "c", :i)
    {arena, g} = Arena.mk_const(arena, "g", {:arrow, :i, :i})
    {arena, p} = Arena.mk_const(arena, "p", {:arrow, :i, :o})
    {arena, s} = Arena.mk_const(arena, "s", {:arrow, :i, :o})
    {arena, q} = Arena.mk_const(arena, "q", :o)
    {arena, x} = Arena.mk_fvar(arena, 1, :i)
    {arena, y} = Arena.mk_fvar(arena, 2, :i)

    g3 = fn arena, t ->
      Enum.reduce(1..3, {arena, t}, fn _, {ar, u} -> Arena.mk_app(ar, g, u) end)
    end

    {arena, px} = Arena.mk_app(arena, p, x)
    {arena, py} = Arena.mk_app(arena, p, y)
    {arena, g3y} = g3.(arena, y)
    {arena, sy} = Arena.mk_app(arena, s, g3y)
    {arena, pc} = Arena.mk_app(arena, p, c)
    {arena, g3c} = g3.(arena, c)
    {arena, sc} = Arena.mk_app(arena, s, g3c)

    clauses = [
      MapSet.new([{:pos, px}, {:pos, q}]),
      MapSet.new([{:pos, py}, {:pos, sy}]),
      MapSet.new([{:neg, pc}]),
      MapSet.new([{:neg, sc}])
    ]

    for model? <- [true, false] do
      opts = [avatar: true, avatar_model: model?, pick_ratio: [score: 1]]
      assert {:proved, steps, stats} = Prover.prove_clauses(arena, clauses, opts)
      assert stats.avatar_splits >= 1
      assert :ok == ProofChecker.verify_refutation(stats.arena, steps)
    end
  end

  describe "SAT model" do
    setup %{arena: arena} do
      {arena, a} = Arena.mk_const(arena, "a", :i)
      {arena, b} = Arena.mk_const(arena, "b", :i)
      {arena, x} = Arena.mk_fvar(arena, 1, :i)

      {arena, preds} =
        Enum.reduce(~w(p q r s t), {arena, %{}}, fn name, {ar, acc} ->
          {ar, f} = Arena.mk_const(ar, name, {:arrow, :i, :o})
          {ar, Map.put(acc, name, f)}
        end)

      atom = fn arena, name, arg -> Arena.mk_app(arena, preds[name], arg) end
      {:ok, arena: arena, a: a, b: b, x: x, atom: atom}
    end

    test "a refuted branch is locked and the model moves to the other one", ctx do
      # p(a) | q(b), ~p(X) | r(X), ~r(a): the first model picks [p(a)], whose
      # refutation makes the next model pick [q(b)].
      %{arena: arena, a: a, b: b, x: x, atom: atom} = ctx
      {arena, pa} = atom.(arena, "p", a)
      {arena, qb} = atom.(arena, "q", b)
      {arena, px} = atom.(arena, "p", x)
      {arena, rx} = atom.(arena, "r", x)
      {arena, ra} = atom.(arena, "r", a)

      clauses = [
        MapSet.new([{:pos, pa}, {:pos, qb}]),
        MapSet.new([{:neg, px}, {:pos, rx}]),
        MapSet.new([{:neg, ra}])
      ]

      assert {:saturated, stats} = Prover.prove_clauses(arena, clauses, avatar: true)
      assert stats.complete
      assert stats.avatar_models >= 1
      assert stats.avatar_locked >= 1

      assert {:saturated, stats} =
               Prover.prove_clauses(arena, clauses, avatar: true, avatar_model: false)

      assert stats.complete
      assert stats.avatar_locked == 0
    end

    test "a refutation that needs a SAT case split is certified", ctx do
      # p(a) | q(a) and s(a) | t(a) split into ground components; each of the four
      # combinations is refuted by ~A(X) | ~B(X), so the SAT clauses have no units.
      %{arena: arena, a: a, x: x, atom: atom} = ctx

      {arena, lits} =
        Enum.reduce(~w(p q s t), {arena, %{}}, fn name, {ar, acc} ->
          {ar, ground} = atom.(ar, name, a)
          {ar, open} = atom.(ar, name, x)
          {ar, Map.put(acc, name, {ground, open})}
        end)

      ground = &elem(lits[&1], 0)
      open = &elem(lits[&1], 1)

      clauses =
        [
          MapSet.new([{:pos, ground.("p")}, {:pos, ground.("q")}]),
          MapSet.new([{:pos, ground.("s")}, {:pos, ground.("t")}])
        ] ++ for l <- ~w(p q), r <- ~w(s t), do: MapSet.new([{:neg, open.(l)}, {:neg, open.(r)}])

      for opts <- [
            [avatar_model: false],
            [avatar_branch: :first],
            [avatar_branch: :last],
            [avatar_branch: {:random, 7}]
          ] do
        assert {:proved, steps, stats} =
                 Prover.prove_clauses(arena, clauses, [avatar: true] ++ opts)

        assert stats.avatar_splits == 2
        assert :ok == ProofChecker.verify_refutation(stats.arena, steps)
      end
    end
  end
end
