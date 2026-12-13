defmodule Astraea.Engine.CsrTest do
  use ExUnit.Case, async: true

  alias Astraea.{Arena, ProofChecker, Prover}
  alias Astraea.Engine.Csr

  defp signature do
    arena = Arena.new()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, :o})
    {arena, oo} = Arena.intern_type(arena, {:arrow, :o, :o})

    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, b} = Arena.mk_const(arena, "b", :i)
    {arena, f} = Arena.mk_const(arena, "f", ii)
    {arena, p} = Arena.mk_const(arena, "p", io)
    {arena, q} = Arena.mk_const(arena, "q", io)
    {arena, r} = Arena.mk_const(arena, "r", io)
    {arena, s} = Arena.mk_const(arena, "s", :o)
    {arena, t} = Arena.mk_const(arena, "t", :o)
    {arena, u} = Arena.mk_const(arena, "u", :o)
    {arena, v} = Arena.mk_const(arena, "v", :o)
    {arena, hp} = Arena.mk_const(arena, "hp", oo)
    {arena, x} = Arena.mk_fvar(arena, 1, :i)
    {arena, y} = Arena.mk_fvar(arena, 2, :i)

    {arena,
     %{
       a: a,
       b: b,
       f: f,
       p: p,
       q: q,
       r: r,
       s: s,
       t: t,
       u: u,
       v: v,
       hp: hp,
       x: x,
       y: y
     }}
  end

  defp app(arena, fun, arg), do: Arena.mk_app(arena, fun, arg)

  defp clause_item(id, lits, guards \\ []) do
    %{id: id, lits: MapSet.new(lits), guards: MapSet.new(guards)}
  end

  defp verify_reduction!(arena, target, active, reduction) do
    assert reduction.active.id == active.id
    assert MapSet.member?(active.lits, reduction.active_lit)
    assert MapSet.member?(target.lits, reduction.target_lit)

    {active_pol, _active_atom} = reduction.active_lit
    {target_pol, target_atom} = reduction.target_lit
    assert active_pol != target_pol

    base_steps = [
      {:axiom, target.id, target.lits},
      {:axiom, active.id, active.lits}
    ]

    {steps, active_inst_id} =
      if map_size(reduction.subst) > 0 do
        {base_steps ++ [{:subst, 100, active.id, reduction.subst}], 100}
      else
        {base_steps, active.id}
      end

    {pos_id, neg_id} =
      if target_pol == :pos do
        {target.id, active_inst_id}
      else
        {active_inst_id, target.id}
      end

    steps = steps ++ [{:resolve, 101, pos_id, neg_id, {:pos, target_atom}}]

    assert {:ok, _arena, derived} = ProofChecker.derive_steps(arena, steps)
    expected = MapSet.delete(target.lits, reduction.target_lit)
    assert derived[101] == expected
    expected
  end

  test "2-literal CSR simplifies target and passes ProofChecker" do
    {arena, sig} = signature()
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, pa} = app(arena, sig.p, sig.a)
    {arena, qa} = app(arena, sig.q, sig.a)
    {arena, rb} = app(arena, sig.r, sig.b)

    # active: ~p(X) | q(X), target: p(a) | q(a) | r(b) -> q(a) | r(b)
    active = clause_item(2, [{:neg, px}, {:pos, qx}])
    target = clause_item(1, [{:pos, pa}, {:pos, qa}, {:pos, rb}])

    assert {:ok, red} = Csr.reduce_clause(arena, target, active)
    assert red.active_lit == {:neg, px}
    assert red.target_lit == {:pos, pa}
    assert red.subst == %{1 => sig.a}

    reduced = verify_reduction!(arena, target, active, red)
    assert reduced == MapSet.new([{:pos, qa}, {:pos, rb}])
  end

  test "2-literal CSR flipping a positive literal in active" do
    {arena, sig} = signature()
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, pa} = app(arena, sig.p, sig.a)
    {arena, qa} = app(arena, sig.q, sig.a)

    # active: p(X) | ~q(X), target: ~p(a) | ~q(a) -> ~q(a)
    active = clause_item(2, [{:pos, px}, {:neg, qx}])
    target = clause_item(1, [{:neg, pa}, {:neg, qa}])

    assert {:ok, red} = Csr.reduce_clause(arena, target, active)
    assert red.active_lit == {:pos, px}
    assert red.target_lit == {:neg, pa}
    assert red.subst == %{1 => sig.a}

    reduced = verify_reduction!(arena, target, active, red)
    assert reduced == MapSet.new([{:neg, qa}])
  end

  test "3-literal CSR simplifies target and passes ProofChecker" do
    {arena, sig} = signature()
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, rx} = app(arena, sig.r, sig.x)
    {arena, pa} = app(arena, sig.p, sig.a)
    {arena, qa} = app(arena, sig.q, sig.a)
    {arena, ra} = app(arena, sig.r, sig.a)

    # active: ~p(X) | ~q(X) | r(X), target: p(a) | ~q(a) | r(a) | s -> ~q(a) | r(a) | s
    active = clause_item(2, [{:neg, px}, {:neg, qx}, {:pos, rx}])
    target = clause_item(1, [{:pos, pa}, {:neg, qa}, {:pos, ra}, {:pos, sig.s}])

    assert {:ok, red} = Csr.reduce_clause(arena, target, active)
    assert red.active_lit == {:neg, px}
    assert red.target_lit == {:pos, pa}
    assert red.subst == %{1 => sig.a}

    reduced = verify_reduction!(arena, target, active, red)
    assert reduced == MapSet.new([{:neg, qa}, {:pos, ra}, {:pos, sig.s}])
  end

  test "non-injective subset matching simplifies target and passes ProofChecker" do
    {arena, sig} = signature()
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, qy} = app(arena, sig.q, sig.y)
    {arena, pa} = app(arena, sig.p, sig.a)
    {arena, qa} = app(arena, sig.q, sig.a)

    # active: ~p(X) | q(X) | q(Y), target: p(a) | q(a) | s -> q(a) | s
    active = clause_item(2, [{:neg, px}, {:pos, qx}, {:pos, qy}])
    target = clause_item(1, [{:pos, pa}, {:pos, qa}, {:pos, sig.s}])

    assert {:ok, red} = Csr.reduce_clause(arena, target, active)
    assert red.active_lit == {:neg, px}
    assert red.target_lit == {:pos, pa}
    assert red.subst == %{1 => sig.a, 2 => sig.a}

    reduced = verify_reduction!(arena, target, active, red)
    assert reduced == MapSet.new([{:pos, qa}, {:pos, sig.s}])
  end

  test "equations: swapped non-flipped equation is rejected, exact orientation passes ProofChecker" do
    {arena, sig} = signature()
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, pb} = app(arena, sig.p, sig.b)
    {arena, eq_x_a} = Arena.mk_eq(arena, sig.x, sig.a)
    {arena, eq_a_x} = Arena.mk_eq(arena, sig.a, sig.x)
    {arena, eq_a_b} = Arena.mk_eq(arena, sig.a, sig.b)

    # Target: p(b) | (a = b) | s
    target = clause_item(1, [{:pos, pb}, {:pos, eq_a_b}, {:pos, sig.s}])

    # Swapped non-flipped eq: ~p(X) | (X = a) instantiates to ~p(b) | (b = a),
    # which would NOT merge with (a = b) under :resolve and must be rejected.
    swapped_active = clause_item(2, [{:neg, px}, {:pos, eq_x_a}])
    assert Csr.reduce_clause(arena, target, swapped_active) == :none

    # Exact-orientation non-flipped eq: ~p(X) | (a = X) instantiates to ~p(b) | (a = b).
    exact_active = clause_item(3, [{:neg, px}, {:pos, eq_a_x}])
    assert {:ok, red} = Csr.reduce_clause(arena, target, exact_active)
    assert red.subst == %{1 => sig.b}

    reduced = verify_reduction!(arena, target, exact_active, red)
    assert reduced == MapSet.new([{:pos, eq_a_b}, {:pos, sig.s}])
  end

  test "equations: top-level flipped equation supports symmetry and passes ProofChecker, nested does not" do
    {arena, sig} = signature()
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, qb} = app(arena, sig.q, sig.b)
    {arena, eq_x_a} = Arena.mk_eq(arena, sig.x, sig.a)
    {arena, eq_a_b} = Arena.mk_eq(arena, sig.a, sig.b)

    # Top-level flipped eq: (X != a) | q(X) reduces (a = b) | q(b) | s via swapped orientation.
    active = clause_item(2, [{:neg, eq_x_a}, {:pos, qx}])
    target = clause_item(1, [{:pos, eq_a_b}, {:pos, qb}, {:pos, sig.s}])

    assert {:ok, red} = Csr.reduce_clause(arena, target, active)
    assert red.active_lit == {:neg, eq_x_a}
    assert red.target_lit == {:pos, eq_a_b}
    assert red.subst == %{1 => sig.b}

    reduced = verify_reduction!(arena, target, active, red)
    assert reduced == MapSet.new([{:pos, qb}, {:pos, sig.s}])

    # Nested eq inside a predicate: ~hp(X = a) | q(X) must NOT match hp(a = b) | q(b) | s.
    {arena, hp_x_a} = app(arena, sig.hp, eq_x_a)
    {arena, hp_a_b} = app(arena, sig.hp, eq_a_b)
    nested_active = clause_item(3, [{:neg, hp_x_a}, {:pos, qx}])
    nested_target = clause_item(4, [{:pos, hp_a_b}, {:pos, qb}, {:pos, sig.s}])

    assert Csr.reduce_clause(arena, nested_target, nested_active) == :none
  end

  test "AVATAR guards: extra guards on active are rejected, subset guards are accepted" do
    {arena, sig} = signature()
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, pa} = app(arena, sig.p, sig.a)
    {arena, qa} = app(arena, sig.q, sig.a)

    target = clause_item(1, [{:pos, pa}, {:pos, qa}, {:pos, sig.s}], [10, 20])
    extra_guard_active = clause_item(2, [{:neg, px}, {:pos, qx}], [10, 30])
    subset_guard_active = clause_item(3, [{:neg, px}, {:pos, qx}], [10])

    assert Csr.reduce_clause(arena, target, extra_guard_active) == :none
    assert {:ok, red} = Csr.reduce_clause(arena, target, subset_guard_active)
    verify_reduction!(arena, target, subset_guard_active, red)
  end

  test "non-idempotent substitutions are rejected while trivial shared variables succeed" do
    {arena, sig} = signature()
    {arena, fx} = app(arena, sig.f, sig.x)
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, py} = app(arena, sig.p, sig.y)
    {arena, qy} = app(arena, sig.q, sig.y)
    {arena, pfx} = app(arena, sig.p, fx)
    {arena, qfx} = app(arena, sig.q, fx)

    # X => f(X) is non-idempotent and must be rejected.
    active = clause_item(2, [{:neg, px}, {:pos, qx}])
    target_non_idem = clause_item(1, [{:pos, pfx}, {:pos, qfx}, {:pos, sig.s}])
    assert Csr.reduce_clause(arena, target_non_idem, active) == :none

    # Variable swap {X => Y, Y => X} is non-idempotent and must be rejected.
    swap_active = clause_item(3, [{:neg, px}, {:pos, qy}])
    swap_target = clause_item(4, [{:pos, py}, {:pos, qx}, {:pos, sig.s}])
    assert Csr.reduce_clause(arena, swap_target, swap_active) == :none

    # Shared variable with trivial identity binding X => X produces empty subst and succeeds.
    same_var_target = clause_item(5, [{:pos, px}, {:pos, qx}, {:pos, sig.s}])
    assert {:ok, red} = Csr.reduce_clause(arena, same_var_target, active)
    assert red.subst == %{}
    verify_reduction!(arena, same_var_target, active, red)
  end

  test "negative cases, eligibility filter, and find_reduction candidate scanning" do
    {arena, sig} = signature()
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, pa} = app(arena, sig.p, sig.a)
    {arena, qa} = app(arena, sig.q, sig.a)
    {arena, pb} = app(arena, sig.p, sig.b)
    {arena, qb} = app(arena, sig.q, sig.b)

    unit_active = clause_item(10, [{:neg, px}])
    two_lit_active = clause_item(11, [{:neg, px}, {:pos, qx}])

    five_lit_active =
      clause_item(12, [{:neg, px}, {:pos, qx}, {:pos, sig.s}, {:pos, sig.t}, {:pos, sig.u}])

    six_lit_active =
      clause_item(15, [
        {:neg, px},
        {:pos, qx},
        {:pos, sig.s},
        {:pos, sig.t},
        {:pos, sig.u},
        {:pos, sig.v}
      ])

    assert Csr.max_clause_lits() == 5
    refute Csr.eligible_active?(unit_active)
    assert Csr.eligible_active?(two_lit_active)
    assert Csr.eligible_active?(five_lit_active)
    refute Csr.eligible_active?(six_lit_active)
    assert Csr.eligible_active?(six_lit_active, 6)

    target_two = clause_item(1, [{:pos, pa}, {:pos, qa}])
    target_one = clause_item(2, [{:pos, pa}])

    target_five =
      clause_item(3, [{:pos, pa}, {:pos, qa}, {:pos, sig.s}, {:pos, sig.t}, {:pos, sig.u}])

    target_six =
      clause_item(4, [
        {:pos, pa},
        {:pos, qa},
        {:pos, sig.s},
        {:pos, sig.t},
        {:pos, sig.u},
        {:pos, sig.v}
      ])

    active_three = clause_item(13, [{:neg, px}, {:pos, qx}, {:pos, sig.s}])
    unmatchable_active = clause_item(14, [{:neg, pb}, {:pos, qb}])

    # |D| == 1 rejected
    assert Csr.reduce_clause(arena, target_two, unit_active) == :none
    # |C| == 1 rejected
    assert Csr.reduce_clause(arena, target_one, two_lit_active) == :none
    # |D| > |C| rejected
    assert Csr.reduce_clause(arena, target_two, active_three) == :none
    # |D| == 5 accepted by default, |D| == 6 rejected by default and accepted with max_lits: 6
    assert {:ok, red5} = Csr.reduce_clause(arena, target_five, five_lit_active)
    verify_reduction!(arena, target_five, five_lit_active, red5)
    assert Csr.reduce_clause(arena, target_six, six_lit_active) == :none
    assert {:ok, red6} = Csr.reduce_clause(arena, target_six, six_lit_active, max_lits: 6)
    verify_reduction!(arena, target_six, six_lit_active, red6)
    # Same clause id rejected
    assert Csr.reduce_clause(arena, two_lit_active, two_lit_active) == :none
    # Unmatchable literals rejected
    assert Csr.reduce_clause(arena, target_two, unmatchable_active) == :none

    # find_reduction skips ineligible/unmatchable actives and finds the matching one
    candidates = [unit_active, unmatchable_active, active_three, two_lit_active]
    assert {:ok, red} = Csr.find_reduction(arena, target_two, candidates)
    assert red.active.id == two_lit_active.id
    verify_reduction!(arena, target_two, two_lit_active, red)
  end

  test "prover immediately refutes oversized reflexive negative unit equation" do
    {arena, sig} = signature()
    {arena, fa} = app(arena, sig.f, sig.a)
    {arena, ffa} = app(arena, sig.f, fa)
    {arena, fffa} = app(arena, sig.f, ffa)
    {arena, eq_refl} = Arena.mk_eq(arena, fffa, fffa)

    # Tree size of eq_refl exceeds max_input_weight: 5, yet it is refuted directly
    # in 3 verified kernel steps (:axiom, :refl, :resolve) before drop_oversized.
    refl_clause = MapSet.new([{:neg, eq_refl}])

    assert {:proved, steps, stats} =
             Prover.prove_clauses(arena, [refl_clause], max_input_weight: 5)

    assert :ok == ProofChecker.verify_refutation(stats.arena, steps)
    assert length(steps) == 3
    assert stats.iterations == 0

    # Non-reflexive oversized input clauses are still dropped and marked incomplete.
    {arena, fb} = app(arena, sig.f, sig.b)
    {arena, ffb} = app(arena, sig.f, fb)
    {arena, fffb} = app(arena, sig.f, ffb)
    {arena, eq_non_refl} = Arena.mk_eq(arena, fffa, fffb)
    non_refl_clause = MapSet.new([{:neg, eq_non_refl}])

    assert {:saturated, sat_stats} =
             Prover.prove_clauses(arena, [non_refl_clause], max_input_weight: 5)

    refute sat_stats.complete
    assert :input in sat_stats.incomplete_reasons
  end

  test "prover backward CSR simplifies active clauses and forward + backward CSR refutes with LCF verification" do
    {arena, sig} = signature()
    {arena, px} = app(arena, sig.p, sig.x)
    {arena, qx} = app(arena, sig.q, sig.x)
    {arena, rx} = app(arena, sig.r, sig.x)
    {arena, pa} = app(arena, sig.p, sig.a)
    {arena, qa} = app(arena, sig.q, sig.a)
    {arena, ra} = app(arena, sig.r, sig.a)

    # 1. Backward CSR directly simplifies an already-active 3-lit clause when a
    #    shorter 2-lit clause arrives later (FIFO age order).
    c1 = MapSet.new([{:pos, pa}, {:pos, qa}, {:pos, ra}])
    c2 = MapSet.new([{:neg, px}, {:pos, qx}])

    assert {:saturated, sat_stats} =
             Prover.prove_clauses(arena, [c1, c2],
               csr: true,
               pick_ratio: [age: 1],
               keep_clauses: true
             )

    assert sat_stats.csr_reductions >= 1
    assert MapSet.new([{:pos, qa}, {:pos, ra}]) in sat_stats.final_clauses
    refute c1 in sat_stats.final_clauses

    # 2. Full refutation exercising both backward CSR (C2 reduces active C1) and
    #    forward CSR (active C4 reduces C5 to ~q(a), active C3 reduces q(a)|r(a) to q(a)).
    c3 = MapSet.new([{:neg, rx}, {:pos, qx}])
    c4 = MapSet.new([{:neg, qa}, {:pos, sig.s}])
    c5 = MapSet.new([{:neg, qa}, {:neg, sig.s}])

    assert {:proved, steps, stats} =
             Prover.prove_clauses(arena, [c1, c2, c3, c4, c5],
               csr: true,
               pick_ratio: [age: 1]
             )

    assert stats.csr_reductions >= 2
    assert :ok == ProofChecker.verify_refutation(stats.arena, steps)
  end
end
