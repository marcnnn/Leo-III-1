defmodule Astraea.CalculusTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Astraea.{Arena, ProofChecker, Prover}

  alias Astraea.Calculus.{
    ArgCong,
    Choice,
    Cnf,
    EqFact,
    FingerprintIndex,
    Fluid,
    FuncSpec,
    Ordering,
    PrimSubst,
    SpecialInstances,
    Terms,
    Unify
  }

  # ---------------------------------------------------------------------------
  # Random terms over a small higher-order signature:
  #   a, b : $i      f : $i > $i      g : $i > $i > $i
  #   X, Y : $i      F, G : $i > $i   (free variables, F and G give flex heads)
  # ---------------------------------------------------------------------------

  defp signature do
    arena = Arena.new()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, iii} = Arena.intern_type(arena, {:arrow, :i, ii})
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, b} = Arena.mk_const(arena, "b", :i)
    {arena, f} = Arena.mk_const(arena, "f", ii)
    {arena, g} = Arena.mk_const(arena, "g", iii)
    {arena, x} = Arena.mk_fvar(arena, 1, :i)
    {arena, y} = Arena.mk_fvar(arena, 2, :i)
    {arena, ff} = Arena.mk_fvar(arena, 3, ii)
    {arena, gg} = Arena.mk_fvar(arena, 4, ii)
    {arena, %{a: a, b: b, f: f, g: g, x: x, y: y, F: ff, G: gg}}
  end

  defp term_spec do
    leaf = member_of([:a, :b, :x, :y])

    tree(leaf, fn child ->
      one_of([
        tuple({constant(:f), child}),
        tuple({constant(:g), child, child}),
        tuple({constant(:F), child}),
        tuple({constant(:G), child})
      ])
    end)
  end

  defp build(arena, sig, leaf) when is_atom(leaf), do: {arena, Map.fetch!(sig, leaf)}

  defp build(arena, sig, {head, arg}) do
    {arena, t} = build(arena, sig, arg)
    Arena.mk_app(arena, Map.fetch!(sig, head), t)
  end

  defp build(arena, sig, {:g, l, r}) do
    {arena, tl} = build(arena, sig, l)
    {arena, tr} = build(arena, sig, r)
    {arena, gl} = Arena.mk_app(arena, sig.g, tl)
    Arena.mk_app(arena, gl, tr)
  end

  defp instantiate(arena, term, subst) do
    Arena.subst_fvar(arena, term, subst)
  end

  # ---------------------------------------------------------------------------
  # Pre-unification
  # ---------------------------------------------------------------------------

  property "every returned pre-unifier unifies the pair" do
    check all(s_spec <- term_spec(), t_spec <- term_spec(), max_runs: 300) do
      {arena, sig} = signature()
      {arena, s} = build(arena, sig, s_spec)
      {arena, t} = build(arena, sig, t_spec)

      {arena, _nf, unifiers, _cut} =
        Unify.unifiers(arena, [{s, t}], 100, max_depth: 3, max_unifiers: 4)

      for subst <- unifiers do
        {arena, s1} = instantiate(arena, s, subst)
        {_arena, t1} = instantiate(arena, t, subst)
        assert s1 == t1
      end
    end
  end

  property "the fingerprint filter accepts every pair the unifier solves" do
    check all(s_spec <- term_spec(), t_spec <- term_spec(), max_runs: 300) do
      {arena, sig} = signature()
      {arena, s} = build(arena, sig, s_spec)
      {arena, t} = build(arena, sig, t_spec)
      {arena, _nf, unifiers, _cut} = Unify.unifiers(arena, [{s, t}], 100, max_depth: 3)

      if unifiers != [] do
        fs = FingerprintIndex.fingerprint(arena, s)
        ft = FingerprintIndex.fingerprint(arena, t)
        assert FingerprintIndex.compatible?(:unify, fs, ft)
        assert FingerprintIndex.compatible?(:unify, ft, fs)

        {index, _slot} = FingerprintIndex.insert(FingerprintIndex.new(), arena, t, :target)
        assert [[:target]] == FingerprintIndex.query(index, [fs], :unify, backend: :elixir)
      end
    end
  end

  property "the matching filter accepts every instance of a pattern" do
    check all(s_spec <- term_spec(), t_spec <- term_spec(), max_runs: 200) do
      {arena, sig} = signature()
      {arena, s} = build(arena, sig, s_spec)
      {arena, t} = build(arena, sig, t_spec)
      {arena, inst} = instantiate(arena, s, %{1 => t, 3 => sig.f})

      assert FingerprintIndex.compatible?(
               :match,
               FingerprintIndex.fingerprint(arena, s),
               FingerprintIndex.fingerprint(arena, inst)
             )
    end
  end

  # Pattern fragment reference: `^ [xs]: F @ xs = ^ [xs]: t` has the unique most general
  # unifier `F := ^ [xs]: t` whenever `F` does not occur in `t`.
  property "pattern problems get exactly their most general unifier" do
    check all(spec <- pattern_body_spec(), n <- integer(1..2), max_runs: 200) do
      arena = Arena.new()
      {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
      {arena, f} = Arena.mk_const(arena, "f", ii)
      {arena, c} = Arena.mk_const(arena, "c", :i)
      {arena, h} = Arena.mk_fvar(arena, 7, :i)
      taus = List.duplicate(Arena.ty_i(), n)
      {arena, fty} = Terms.mk_arrows(arena, taus, Arena.ty_i())
      {arena, ff} = Arena.mk_fvar(arena, 9, fty)
      {arena, xs} = Terms.bound_args(arena, taus)
      {arena, body} = build_pattern_body(arena, %{f: f, c: c, h: h}, xs, spec)
      {arena, lhs_body} = Terms.mk_apps(arena, ff, xs)
      {arena, lhs} = Terms.mk_lams(arena, taus, lhs_body)
      {arena, rhs} = Terms.mk_lams(arena, taus, body)
      {arena, lhs} = Arena.beta_eta_norm(arena, lhs)
      {arena, rhs} = Arena.beta_eta_norm(arena, rhs)

      {arena, _nf, unifiers, cutoffs} = Unify.unifiers(arena, [{lhs, rhs}], 100)
      assert cutoffs == 0
      assert [subst] = unifiers
      assert Map.keys(subst) == [9]
      {arena, bound} = Arena.beta_eta_norm(arena, subst[9])
      assert bound == rhs
      {_arena, applied} = instantiate(arena, lhs, subst)
      assert applied == rhs
    end
  end

  defp pattern_body_spec do
    tree(member_of([:c, :h, {:x, 0}, {:x, 1}]), fn child -> tuple({constant(:f), child}) end)
  end

  defp build_pattern_body(arena, sig, _xs, :c), do: {arena, sig.c}
  defp build_pattern_body(arena, sig, _xs, :h), do: {arena, sig.h}

  defp build_pattern_body(arena, _sig, xs, {:x, j}),
    do: {arena, Enum.at(xs, min(j, length(xs) - 1))}

  defp build_pattern_body(arena, sig, xs, {:f, child}) do
    {arena, t} = build_pattern_body(arena, sig, xs, child)
    Arena.mk_app(arena, sig.f, t)
  end

  test "imitation and projection enumerate several unifiers; occurs check fails" do
    {arena, sig} = signature()
    {arena, fa} = Arena.mk_app(arena, sig[:F], sig.a)
    {arena, ffa} = Arena.mk_app(arena, sig.f, sig.a)

    {arena, _nf, unifiers, _cut} =
      Unify.unifiers(arena, [{fa, ffa}], 100, max_depth: 3, max_unifiers: 8)

    # F := ^[x]: f a,  F := ^[x]: f x  (plus nothing else)
    assert length(unifiers) == 2

    {arena, fx} = Arena.mk_app(arena, sig.f, sig.x)
    assert {_, _, [], 0} = Unify.unifiers(arena, [{sig.x, fx}], 100)
  end

  test "partial bindings and primitive substitution templates are well typed" do
    {arena, sig} = signature()
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, :o})
    {arena, p} = Arena.mk_fvar(arena, 20, io)
    {arena, pa} = Arena.mk_app(arena, p, sig.a)
    lits = MapSet.new([{:pos, pa}])

    assert [{20, ^io}] = PrimSubst.head_vars(arena, lits)

    for level <- 1..3 do
      {arena, _nf, substs} = PrimSubst.substitutions(arena, lits, 100, level)
      assert length(substs) >= 4

      for subst <- substs do
        {arena, inst} = Arena.subst_fvar(arena, pa, subst)
        assert Arena.type_of(arena, inst) == Arena.ty_o()
      end
    end
  end

  test "literal eligibility respects KBO maximality and negative selection" do
    {arena, sig} = signature()
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, :o})
    {arena, p} = Arena.mk_const(arena, "p", io)
    {arena, fa} = Arena.mk_app(arena, sig.f, sig.a)
    {arena, pa} = Arena.mk_app(arena, p, sig.a)
    {arena, pfa} = Arena.mk_app(arena, p, fa)
    lits = MapSet.new([{:pos, pa}, {:pos, pfa}, {:neg, pa}])

    assert Ordering.eligible(arena, lits, %{ordered: true, select: :none}) ==
             MapSet.new([{:pos, pfa}])

    assert Ordering.eligible(arena, lits, %{ordered: false, select: :neg_max}) ==
             MapSet.new([{:neg, pa}])
  end

  # ---------------------------------------------------------------------------
  # Kernel: `:cnf` and `:choice` rules accept sound steps and reject forgeries
  # ---------------------------------------------------------------------------

  defp prop_sig do
    arena = Arena.new()
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, :o})
    {arena, p} = Arena.mk_const(arena, "p", io)
    {arena, q} = Arena.mk_const(arena, "q", io)
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, pa} = Arena.mk_app(arena, p, a)
    {arena, qa} = Arena.mk_app(arena, q, a)
    {arena, %{p: p, q: q, a: a, pa: pa, qa: qa, io: io}}
  end

  test "kernel :cnf expands connectives, quantifiers and truth constants" do
    {arena, s} = prop_sig()
    {arena, or_pq} = Arena.mk_or(arena, s.pa, s.qa)
    {arena, x0} = Arena.mk_bvar(arena, 0, :i)
    {arena, px} = Arena.mk_app(arena, s.p, x0)
    {arena, all_p} = Arena.mk_forall(arena, :i, px)

    # p(a) | q(a),  ~p(a),  ~q(a)  refuted through `:or`
    proof = [
      {:axiom, 1, MapSet.new([{:pos, or_pq}])},
      {:axiom, 2, MapSet.new([{:neg, s.pa}])},
      {:axiom, 3, MapSet.new([{:neg, s.qa}])},
      {:cnf, 4, 1, {:pos, or_pq}, :or},
      {:resolve, 5, 4, 2, {:pos, s.pa}},
      {:resolve, 6, 5, 3, {:pos, s.qa}}
    ]

    assert :ok == ProofChecker.verify_refutation(arena, proof)

    # ! [X]: p(X)  and  ~p(a)  refuted through `{:forall, X}` + `:subst`
    {arena, x} = Arena.mk_fvar(arena, 5, :i)
    {arena, px_free} = Arena.mk_app(arena, s.p, x)

    proof = [
      {:axiom, 1, MapSet.new([{:pos, all_p}])},
      {:axiom, 2, MapSet.new([{:neg, s.pa}])},
      {:cnf, 3, 1, {:pos, all_p}, {:forall, 5}},
      {:subst, 4, 3, %{5 => s.a}},
      {:resolve, 5, 4, 2, {:pos, s.pa}}
    ]

    assert :ok == ProofChecker.verify_refutation(arena, proof)

    assert {:ok, _, [{:pos, ^px_free}]} =
             ProofChecker.expand_literal(arena, {:pos, all_p}, {:forall, 5})

    # ~$true is dropped, $false is dropped
    {arena, truth} = Arena.mk_const(arena, "$true", :o)
    {arena, falsum} = Arena.mk_const(arena, "$false", :o)

    proof = [
      {:axiom, 1, MapSet.new([{:neg, truth}, {:pos, falsum}])},
      {:cnf, 2, 1, {:neg, truth}, :truth},
      {:cnf, 3, 2, {:pos, falsum}, :truth}
    ]

    assert :ok == ProofChecker.verify_refutation(arena, proof)
  end

  test "kernel rejects forged :cnf, :choice and Skolem steps" do
    {arena, s} = prop_sig()
    {arena, or_pq} = Arena.mk_or(arena, s.pa, s.qa)
    {arena, truth} = Arena.mk_const(arena, "$true", :o)
    {arena, eq_ia} = Arena.mk_eq(arena, s.a, s.a)

    forged = [
      # picking one disjunct of a *positive* disjunction is unsound
      {:cnf, 2, 1, {:pos, or_pq}, {:or, :left}},
      # `$true` is not removable from a positive literal
      {:cnf, 2, 1, {:pos, truth}, :truth},
      # Boolean extensionality only applies to equations at `$o`
      {:cnf, 2, 1, {:pos, eq_ia}, {:bool_eq, :left}},
      # functional extensionality needs an arrow type
      {:cnf, 2, 1, {:pos, eq_ia}, :ext},
      # positive literals are not Skolemized
      {:cnf, 2, 1, {:pos, or_pq}, :skolem},
      # the literal must belong to the parent clause
      {:cnf, 2, 1, {:pos, s.qa}, :not}
    ]

    parent = MapSet.new([{:pos, or_pq}, {:pos, truth}, {:pos, eq_ia}])

    for step <- forged do
      assert {:error, {:invalid_cnf, 2, 1, _}} =
               ProofChecker.verify_refutation(arena, [{:axiom, 1, parent}, step])
    end

    # choice instances need a closed predicate `T > $o`
    assert {:error, {:invalid_choice, 1, _}} =
             ProofChecker.verify_refutation(arena, [{:choice, 1, s.a, 3}])

    # a hand-made Skolem constant is not the kernel's witness for `~ ! [X]: p(X)`
    {arena, x0} = Arena.mk_bvar(arena, 0, :i)
    {arena, px} = Arena.mk_app(arena, s.p, x0)
    {arena, all_p} = Arena.mk_forall(arena, :i, px)

    {:ok, arena2, [{:neg, witness_lit}]} =
      ProofChecker.expand_literal(arena, {:neg, all_p}, :skolem)

    assert witness_lit != s.pa

    proof = [
      {:axiom, 1, MapSet.new([{:neg, all_p}])},
      {:axiom, 2, MapSet.new([{:pos, s.pa}])},
      {:cnf, 3, 1, {:neg, all_p}, :skolem},
      {:resolve, 4, 2, 3, {:pos, s.pa}}
    ]

    assert {:error, {:invalid_resolve, 4, 2, 3, _}} =
             ProofChecker.verify_refutation(arena2, proof)
  end

  test "Cnf expansion trees replay as kernel steps" do
    {arena, s} = prop_sig()
    {arena, neg_q} = Arena.mk_not(arena, s.qa)
    {arena, or_pq} = Arena.mk_or(arena, s.pa, neg_q)
    {arena, not_or} = Arena.mk_not(arena, or_pq)
    lits = MapSet.new([{:pos, not_or}])

    {_arena, _nf, tree, 0} = Cnf.expand(arena, lits, 50)
    assert Cnf.leaves(tree, lits) == [MapSet.new([{:neg, s.pa}]), MapSet.new([{:pos, s.qa}])]
  end

  # ---------------------------------------------------------------------------
  # End-to-end refutations through the prover (LCF verified)
  # ---------------------------------------------------------------------------

  defp kinds(steps), do: steps |> Enum.map(&elem(&1, 0)) |> MapSet.new()

  test "Huet imitation solves an existential function goal" do
    src = """
    thf(a_type, type, a: $i).
    thf(b_type, type, b: $i).
    thf(conj, conjecture, ? [F: $i > $i]: ((F @ a) = b)).
    """

    assert {:proved, _steps, stats} = Prover.prove_string(src, timeout_ms: 2_000)
    assert is_integer(stats.unification_cutoffs)
  end

  test "Boolean hoisting splits formulas in argument positions (SYN983^1)" do
    src = """
    thf(a_const, type, a: $o).
    thf(b_const, type, b: $o).
    thf(p_const, type, p: $o > $o).
    thf(thm, conjecture, (((p @ a) & (p @ b)) => (p @ (a & b)))).
    """

    assert {:proved, steps, _} =
             Prover.prove_string(src, timeout_ms: 2_000, constraint_resolution: false)

    assert :paramod in kinds(steps)

    assert {:saturated, _} =
             Prover.prove_string(src,
               timeout_ms: 2_000,
               bool_hoist: false,
               constraint_resolution: false
             )
  end

  test "constraint resolution keeps functional disagreements (SYO026^1)" do
    src = """
    thf(p_decl, type, p: ($o > $o) > $o).
    thf(conj, conjecture,
        (((p @ ^[X: $o]: X) & (p @ ^[X: $o]: ~ X) & (p @ ^[X: $o]: $false)
          & (p @ ^[X: $o]: $true))
         => ! [Y: $o > $o]: (p @ Y))).
    """

    assert {:proved, steps, _} =
             Prover.prove_string(src, timeout_ms: 5_000, constraint_resolution: true)

    assert :paramod in kinds(steps)

    assert {:saturated, _} =
             Prover.prove_string(src, timeout_ms: 5_000, constraint_resolution: false)
  end

  test "constraint resolution on equations with crossed disagreements (SYO505^1)" do
    # `f a = g b` and `f b != g a` give `a != b` only if `a -> b` is applied to
    # both atoms; extensionality then refutes `! [X]: a @ X = b @ X`.
    src = """
    thf(a_decl, type, a: $o > $o).
    thf(b_decl, type, b: $o > $o).
    thf(f_decl, type, f: ($o > $o) > $i).
    thf(g_decl, type, g: ($o > $o) > $i).
    thf(ax1, axiom, (f @ a) = (g @ b)).
    thf(ax2, axiom, (f @ b) != (g @ a)).
    thf(conj, conjecture, ? [X: $o]: ((a @ X) != (b @ X))).
    """

    assert {:proved, steps, _} =
             Prover.prove_string(src, timeout_ms: 5_000, constraint_resolution: true)

    assert :paramod in kinds(steps)

    assert {:saturated, _} =
             Prover.prove_string(src, timeout_ms: 5_000, constraint_resolution: false)
  end

  test "green paramodulation targets keep proofs that need ArgCong" do
    # `f = g` must reach `f a` through ArgCong, since the prefix `f` of `f a` is
    # not a green subterm.
    src = """
    thf(f_decl, type, f: $i > $i).
    thf(g_decl, type, g: $i > $i).
    thf(a_decl, type, a: $i).
    thf(ax, axiom, f = g).
    thf(conj, conjecture, (f @ a) = (g @ a)).
    """

    assert {:proved, _, _} = Prover.prove_string(src, timeout_ms: 5_000, green_targets: true)
  end

  test "delayed flex constraints keep countersatisfiable problems open" do
    src = """
    thf(p_decl, type, p: $i > $o).
    thf(g_decl, type, g: $i > $i).
    thf(a_decl, type, a: $i).
    thf(b_decl, type, b: $i).
    thf(ax, axiom, ! [F: $i > $i]: ~ (p @ (F @ a))).
    thf(conj, conjecture, ~ (p @ (g @ b))).
    """

    assert {:proved, _, _} =
             Prover.prove_string(src,
               timeout_ms: 5_000,
               constraint_resolution: true,
               constraint_flex: true
             )

    bad = """
    thf(p_decl, type, p: $i > $o).
    thf(g_decl, type, g: $i > $i).
    thf(a_decl, type, a: $i).
    thf(ax, axiom, p @ (g @ a)).
    thf(conj, conjecture, ! [F: $i > $i]: (p @ (F @ (g @ a)))).
    """

    refute match?(
             {:proved, _, _},
             Prover.prove_string(bad,
               timeout_ms: 2_000,
               constraint_resolution: true,
               constraint_flex: true
             )
           )
  end

  test "primitive substitution plus search-time clausification" do
    src = """
    thf(a_type, type, a: $i).
    thf(conj, conjecture, ? [P: $i > $o]: ! [X: $i]: (P @ X)).
    """

    assert {:proved, steps, _} = Prover.prove_string(src, timeout_ms: 2_000)
    assert :cnf in kinds(steps)
  end

  test "search-time functional and Boolean extensionality" do
    arena = Arena.new()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, f} = Arena.mk_const(arena, "f", ii)
    {arena, g} = Arena.mk_const(arena, "g", ii)
    {arena, x} = Arena.mk_fvar(arena, 1, :i)
    {arena, fx} = Arena.mk_app(arena, f, x)
    {arena, gx} = Arena.mk_app(arena, g, x)
    {arena, eq_x} = Arena.mk_eq(arena, fx, gx)
    {arena, eq_fg} = Arena.mk_eq(arena, f, g)

    clauses = [MapSet.new([{:pos, eq_x}]), MapSet.new([{:neg, eq_fg}])]
    assert {:proved, steps, _} = Prover.prove_clauses(arena, clauses, timeout_ms: 2_000)
    assert :cnf in kinds(steps)

    {arena, s} = prop_sig()
    {arena, bool_eq} = Arena.mk_eq(arena, s.pa, s.qa)

    clauses = [
      MapSet.new([{:neg, bool_eq}]),
      MapSet.new([{:pos, s.pa}]),
      MapSet.new([{:pos, s.qa}])
    ]

    assert {:proved, steps, _} = Prover.prove_clauses(arena, clauses, timeout_ms: 2_000)
    assert :cnf in kinds(steps)
  end

  test "Hilbert choice instances" do
    {arena, s} = prop_sig()
    {arena, choice} = Arena.mk_const(arena, "$choice", {:arrow, s.io, :i})
    {arena, eps_p} = Arena.mk_app(arena, choice, s.p)
    {arena, p_eps} = Arena.mk_app(arena, s.p, eps_p)

    # p(a), ~p($choice @ p)
    clauses = [MapSet.new([{:pos, s.pa}]), MapSet.new([{:neg, p_eps}])]
    assert {:proved, steps, _} = Prover.prove_clauses(arena, clauses, timeout_ms: 2_000)
    assert :choice in kinds(steps)

    assert {:saturated, _} =
             Prover.prove_clauses(arena, clauses, timeout_ms: 1_000, choice: false)
  end

  test "applied choice-typed variables are instantiated with $choice" do
    {arena, s} = prop_sig()
    {arena, x} = Arena.mk_fvar(arena, 10, {:arrow, s.io, :i})
    {arena, b} = Arena.mk_const(arena, "b", :i)
    {arena, pb} = Arena.mk_app(arena, s.p, b)
    {arena, x_p} = Arena.mk_app(arena, x, s.p)
    {arena, x_q} = Arena.mk_app(arena, x, s.q)
    {arena, p_x_p} = Arena.mk_app(arena, s.p, x_p)
    {arena, q_x_q} = Arena.mk_app(arena, s.q, x_q)

    # p(b), q(a), ~p(X @ p) | ~q(X @ q): no constant function works for X, the
    # proof needs X := $choice and two choice instances
    clauses = [
      MapSet.new([{:pos, pb}]),
      MapSet.new([{:pos, s.qa}]),
      MapSet.new([{:neg, p_x_p}, {:neg, q_x_q}])
    ]

    assert {:proved, steps, _} = Prover.prove_clauses(arena, clauses, timeout_ms: 2_000)
    assert :choice in kinds(steps)

    assert {:saturated, _} =
             Prover.prove_clauses(arena, clauses, timeout_ms: 1_000, choice_flex: false)
  end

  test "user-defined choice axiom detection and instantiation" do
    {arena, s} = prop_sig()
    # Define a choice operator constant: eps: (i > $o) > i
    {arena, eps} = Arena.mk_const(arena, "eps", {:arrow, s.io, :i})

    # Choice axiom: ~ (P @ X) | P @ (eps @ P)
    # P: i > $o (fvar 10), X: i (fvar 11)
    {arena, p_var} = Arena.mk_fvar(arena, 10, s.io)
    {arena, x_var} = Arena.mk_fvar(arena, 11, :i)
    {arena, px} = Arena.mk_app(arena, p_var, x_var)
    {arena, eps_p} = Arena.mk_app(arena, eps, p_var)
    {arena, p_eps} = Arena.mk_app(arena, p_var, eps_p)

    choice_ax = MapSet.new([{:neg, px}, {:pos, p_eps}])

    assert {:ok, info} = Choice.detect_axiom(arena, choice_ax)
    assert info.choice_head == eps
    assert info.pred_fvar_id == 10
    assert info.witness_fvar_id == 11

    # Goal: p(a), ~ p(eps @ p), plus choice axiom
    {arena, eps_sp} = Arena.mk_app(arena, eps, s.p)
    {arena, sp_eps} = Arena.mk_app(arena, s.p, eps_sp)

    clauses = [choice_ax, MapSet.new([{:pos, s.pa}]), MapSet.new([{:neg, sp_eps}])]

    assert {:proved, steps, _} = Prover.prove_clauses(arena, clauses, timeout_ms: 2_000)
    assert :subst in kinds(steps)
  end

  test "soundness trap: an invalid higher-order goal is not proved" do
    src = """
    thf(a_type, type, a: $i).
    thf(b_type, type, b: $i).
    thf(p_type, type, p: $i > $o).
    thf(conj, conjecture, ! [F: $i > $i]: ((F @ a) = b)).
    """

    refute match?({:proved, _, _}, Prover.prove_string(src, timeout_ms: 1_000))
  end

  test "trivial Boolean equivalences clausify instead of looping" do
    # `A <=> A` used to be rewritten into `$true <=> $true` and then into itself forever.
    assert {:proved, _, _} =
             Prover.prove_string("thf(p_t, type, p: $o).\nthf(c, conjecture, p <=> p).",
               timeout_ms: 1_000
             )

    assert {:proved, _, _} =
             Prover.prove_string(
               """
               thf(p_t, type, p: $i > $o).
               thf(q_t, type, q: $o).
               thf(c, conjecture, ! [X: $i]: (((p @ X) & q) <=> (q & (p @ X)))).
               """,
               timeout_ms: 1_000
             )

    refute match?(
             {:proved, _, _},
             Prover.prove_string(
               "thf(p_t, type, p: $o).\nthf(ax, axiom, p <=> p).\nthf(c, conjecture, p).",
               timeout_ms: 1_000
             )
           )
  end

  test "funcspec synthesizes choice terms for flexible function specifications" do
    {arena, s} = signature()
    {arena, fa} = Arena.mk_app(arena, s[:F], s.a)
    {arena, fb} = Arena.mk_app(arena, s[:F], s.b)
    {arena, eq1} = Arena.mk_eq(arena, fa, s.b)
    {arena, eq2} = Arena.mk_eq(arena, fb, s.a)

    clause = %{
      id: 1,
      lits: MapSet.new([{:neg, eq1}, {:neg, eq2}]),
      fvars: MapSet.new([{3, Arena.type_of(arena, s[:F])}]),
      depth: 0
    }

    assert {arena, [{3, synthesized}]} = FuncSpec.candidates(arena, clause)
    {arena, applied_a} = Arena.mk_app(arena, synthesized, s.a)
    {arena, norm_a} = Arena.beta_eta_norm(arena, applied_a)
    assert match?({4, _, _, _, _}, Arena.get_node(arena, norm_a))

    src = """
    thf(a_type, type, a: $i).
    thf(b_type, type, b: $i).
    thf(conj, conjecture, ? [F: $i > $i]: (((F @ a) = b) & ((F @ b) = a))).
    """

    assert {:proved, steps, _} = Prover.prove_string(src, funcspec: true, timeout_ms: 2_000)
    assert :subst in kinds(steps)
  end

  test "fluid superposition binds the applied variable so the instance contains the redex" do
    arena = Arena.new()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, f} = Arena.mk_const(arena, "f", ii)
    {arena, y} = Arena.mk_fvar(arena, 7, ii)
    {arena, fa} = Arena.mk_app(arena, f, a)
    {arena, ya} = Arena.mk_app(arena, y, a)

    assert Fluid.fluid?(arena, ya)
    refute Fluid.fluid?(arena, y)
    refute Fluid.fluid?(arena, fa)
    assert :error == Fluid.binding(arena, 100, fa, fa)

    # `Y` occurring in the rewritten side has no such binding.
    {arena, f_ya} = Arena.mk_app(arena, f, ya)
    assert :error == Fluid.binding(arena, 100, ya, f_ya)

    assert {:ok, arena, 101, %{7 => _} = subst} = Fluid.binding(arena, 100, ya, fa)
    {arena, inst} = Arena.subst_fvar(arena, ya, subst)
    {g, [^a, ^fa]} = Terms.spine(arena, inst)
    assert {3, _, _, 100, _} = Arena.get_node(arena, g)

    src = """
    thf(f_t, type, f: $i > $i). thf(p_t, type, p: $i > $o). thf(q_t, type, q: $o).
    thf(a_t, type, a: $i). thf(b_t, type, b: $i).
    thf(ax1, axiom, (f @ a) = b).
    thf(ax2, axiom, ! [Y: $i > $i]: (p @ (Y @ (f @ a)))).
    thf(c, conjecture, q).
    """

    assert {:saturated, %{fluid_inferences: n}} =
             Prover.prove_string(src, fluid_sup: true, timeout_ms: 1_000, max_iterations: 30)

    assert n > 0

    assert {:saturated, %{fluid_inferences: 0}} =
             Prover.prove_string(src, timeout_ms: 1_000, max_iterations: 30)
  end

  @induction_src """
  thf(nat_t, type, nat: $tType).
  thf(z_t, type, z: nat). thf(s_t, type, s: nat > nat).
  thf(p_t, type, p: nat > $o). thf(q_t, type, q: nat > $o).
  thf(bp, axiom, p @ z). thf(bq, axiom, q @ z).
  thf(sp, axiom, ! [N: nat]: (((p @ N) & (q @ N)) => (p @ (s @ N)))).
  thf(sq, axiom, ! [N: nat]: (((p @ N) & (q @ N)) => (q @ (s @ N)))).
  thf(c, conjecture, ! [N: nat]: ((p @ N) & (q @ N))).
  """

  test "induction instantiates a stated induction principle with the goal" do
    ind = """
    thf(ind, axiom, ! [P: nat > $o]: (((P @ z) & (! [N: nat]: ((P @ N) => (P @ (s @ N)))))
                                     => (! [N: nat]: (P @ N)))).
    """

    assert {:proved, steps, stats} =
             Prover.prove_string(@induction_src <> ind, induction: true, timeout_ms: 5_000)

    assert stats.induction_inferences > 0
    assert :ok == ProofChecker.verify_refutation(stats.arena, steps)

    # Without the stated principle the goal is not a theorem (non-standard models),
    # and the rule has nothing to instantiate.
    refute match?(
             {:proved, _, _},
             Prover.prove_string(@induction_src, induction: true, timeout_ms: 1_000)
           )
  end

  test "special instances instantiates higher-order variables with canonical terms" do
    arena = Arena.new()
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, Arena.ty_o()})
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, choice_ty} = Arena.intern_type(arena, {:arrow, io, :i})

    {arena, p_var} = Arena.mk_fvar(arena, 10, io)
    {arena, _id_var} = Arena.mk_fvar(arena, 11, ii)
    {arena, _ch_var} = Arena.mk_fvar(arena, 12, choice_ty)
    {arena, x} = Arena.mk_const(arena, "c", :i)
    {arena, px} = Arena.mk_app(arena, p_var, x)

    clause = %{
      id: 1,
      lits: MapSet.new([{:pos, px}]),
      fvars: MapSet.new([{10, io}, {11, ii}, {12, choice_ty}]),
      depth: 0
    }

    assert {arena, candidates} = SpecialInstances.candidates(arena, clause)
    cand_map = Map.new(candidates)

    assert length(cand_map[10]) == 2
    assert length(cand_map[11]) == 1

    # `$choice` and `^ [P]: $choice @ (^ [x]: ~ (P @ x))` (Leo-III)
    assert [eps, neg_eps] = cand_map[12]
    assert Arena.type_of(arena, eps) == choice_ty
    assert Arena.type_of(arena, neg_eps) == choice_ty
    assert {_lam, _, _, ^io, body} = Arena.get_node(arena, neg_eps)
    assert {_app, _, _, ^eps, _compl} = Arena.get_node(arena, body)
  end

  test "argument congruence detects functional equalities and kernel verifies :cong" do
    {arena, s} = signature()
    {arena, eq_fg} = Arena.mk_eq(arena, s.f, s[:F])

    clause = %{
      id: 1,
      lits: MapSet.new([{:pos, eq_fg}]),
      fvars: MapSet.new([{3, Arena.type_of(arena, s[:F])}]),
      depth: 0
    }

    candidates = ArgCong.candidates(arena, clause)
    assert [{^eq_fg, lhs, rhs, dom_ty}] = candidates
    assert lhs == s.f
    assert rhs == s[:F]
    assert dom_ty == Arena.ty_i()

    # Kernel check
    {arena, x_var} = Arena.mk_fvar(arena, 99, :i)
    {arena, fx} = Arena.mk_app(arena, s.f, x_var)
    {arena, f_cap_x} = Arena.mk_app(arena, s[:F], x_var)
    {arena, eq_fx_Fx} = Arena.mk_eq(arena, fx, f_cap_x)

    proof = [
      {:axiom, 1, MapSet.new([{:pos, eq_fg}])},
      {:axiom, 2, MapSet.new([{:neg, eq_fx_Fx}])},
      {:cong, 3, 1, eq_fg, x_var},
      {:resolve, 4, 3, 2, {:pos, eq_fx_Fx}}
    ]

    assert :ok == ProofChecker.verify_refutation(arena, proof)
  end

  test "equality factoring detects candidate pairs and derives negative equality" do
    {arena, s} = signature()
    # Clause: f(x) = a | f(x) = b
    {arena, fx} = Arena.mk_app(arena, s.f, s.x)
    {arena, eq1} = Arena.mk_eq(arena, fx, s.a)
    {arena, eq2} = Arena.mk_eq(arena, fx, s.b)
    {arena, eq_ab} = Arena.mk_eq(arena, s.a, s.b)

    clause = %{
      id: 1,
      lits: MapSet.new([{:pos, eq1}, {:pos, eq2}]),
      fvars: MapSet.new([{1, :i}]),
      depth: 0
    }

    pairs = EqFact.candidate_pairs(arena, clause)
    assert length(pairs) >= 1

    assert Enum.any?(pairs, fn {e1, e2, s1, s2, _r1, _r2} ->
             e1 == eq1 and e2 == eq2 and (s1 == fx and s2 == fx)
           end)

    # Kernel verification of sound refutation using :eq_fact
    proof = [
      {:axiom, 1, MapSet.new([{:pos, eq1}, {:pos, eq2}])},
      {:axiom, 2, MapSet.new([{:pos, eq_ab}])},
      {:axiom, 3, MapSet.new([{:neg, eq2}])},
      {:eq_fact, 4, 1, eq1, eq2},
      {:resolve, 5, 2, 4, {:pos, eq_ab}},
      {:resolve, 6, 5, 3, {:pos, eq2}}
    ]

    assert :ok == ProofChecker.verify_refutation(arena, proof)

    # Forgery rejection: non-matching sides rejected
    {arena, other_c} = Arena.mk_const(arena, "c", :i)
    {arena, eq3} = Arena.mk_eq(arena, other_c, s.b)

    forged_proof = [
      {:axiom, 1, MapSet.new([{:pos, eq1}, {:pos, eq3}])},
      {:eq_fact, 2, 1, eq1, eq3}
    ]

    assert {:error, {:invalid_eq_fact, 2, 1}} =
             ProofChecker.verify_refutation(arena, forged_proof)
  end

  test "equality factoring and argument congruence in end-to-end refutation" do
    arena = Arena.new()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, f} = Arena.mk_const(arena, "f", ii)
    {arena, g} = Arena.mk_const(arena, "g", ii)
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, fa} = Arena.mk_app(arena, f, a)
    {arena, ga} = Arena.mk_app(arena, g, a)
    {arena, eq_fg} = Arena.mk_eq(arena, f, g)
    {arena, eq_faga} = Arena.mk_eq(arena, fa, ga)

    clauses = [MapSet.new([{:pos, eq_fg}]), MapSet.new([{:neg, eq_faga}])]
    assert {:proved, steps, _} = Prover.prove_clauses(arena, clauses, timeout_ms: 2_000)
    assert length(steps) > 0
  end

  # ---------------------------------------------------------------------------
  # Differential soundness: FO fast path vs full Huet pre-unification
  # ---------------------------------------------------------------------------

  defp canonical_term(arena, id) do
    case Arena.get_node(arena, id) do
      {1, _, ty, sym, _} -> {:const, ty, sym}
      {2, _, ty, idx, _} -> {:bvar, ty, idx}
      {3, _, ty, var, _} -> {:fvar, ty, var}
      {4, _, ty, l, r} -> {:app, ty, canonical_term(arena, l), canonical_term(arena, r)}
      {5, _, ty, dom, body} -> {:lam, ty, dom, canonical_term(arena, body)}
      {6, _, ty, l, r} -> {:eq, ty, canonical_term(arena, l), canonical_term(arena, r)}
      {7, _, ty, l, _} -> {:not, ty, canonical_term(arena, l)}
      {8, _, ty, l, r} -> {:or, ty, canonical_term(arena, l), canonical_term(arena, r)}
      {9, _, ty, dom, body} -> {:forall, ty, dom, canonical_term(arena, body)}
      {10, _, ty, l, r} -> {:skolem, ty, l, r}
      {11, _, ty, l, r} -> {:comb, ty, l, r}
    end
  end

  defp canonical_unifiers(arena, unifiers) do
    Enum.map(unifiers, fn subst ->
      Map.new(subst, fn {k, v} -> {k, canonical_term(arena, v)} end)
    end)
  end

  defp assert_same_as_huet(arena, pairs, next_fvar \\ 100, opts \\ []) do
    {a1, nf1, u1, cut1} = Unify.unifiers(arena, pairs, next_fvar, opts)
    {a2, nf2, u2, cut2} = Unify.huet_unifiers(arena, pairs, next_fvar, opts)
    assert nf1 == nf2
    assert cut1 == cut2
    assert canonical_unifiers(a1, u1) == canonical_unifiers(a2, u2)
  end

  defp ho_signature do
    arena = Arena.new()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, iii} = Arena.intern_type(arena, {:arrow, :i, ii})
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, :o})
    {arena, io_io} = Arena.intern_type(arena, {:arrow, io, io})
    {arena, io_io_io} = Arena.intern_type(arena, {:arrow, io, io_io})
    {arena, i_io} = Arena.intern_type(arena, {:arrow, :i, io})
    {arena, io_i} = Arena.intern_type(arena, {:arrow, io, :i})
    {arena, io_o} = Arena.intern_type(arena, {:arrow, io, :o})
    {arena, io_io_o} = Arena.intern_type(arena, {:arrow, io, io_o})

    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, b} = Arena.mk_const(arena, "b", :i)
    {arena, f} = Arena.mk_const(arena, "f", ii)
    {arena, g} = Arena.mk_const(arena, "g", iii)
    {arena, s1} = Arena.mk_const(arena, "s1", io)
    {arena, s2} = Arena.mk_const(arena, "s2", io)
    {arena, union} = Arena.mk_const(arena, "union", io_io_io)
    {arena, sing} = Arena.mk_const(arena, "sing", i_io)
    {arena, sel} = Arena.mk_const(arena, "sel", io_i)
    {arena, prop} = Arena.mk_const(arena, "prop", io_o)
    {arena, subset} = Arena.mk_const(arena, "subset", io_io_o)
    {arena, q} = Arena.mk_const(arena, "q", :o)

    {arena, x} = Arena.mk_fvar(arena, 1, :i)
    {arena, y} = Arena.mk_fvar(arena, 2, :i)
    {arena, ff} = Arena.mk_fvar(arena, 3, ii)
    {arena, gg} = Arena.mk_fvar(arena, 4, ii)
    {arena, hh} = Arena.mk_fvar(arena, 5, iii)
    {arena, set_a} = Arena.mk_fvar(arena, 10, io)
    {arena, set_b} = Arena.mk_fvar(arena, 11, io)
    {arena, set_op} = Arena.mk_fvar(arena, 12, io_io)
    {arena, p_var} = Arena.mk_fvar(arena, 13, :o)

    {arena,
     %{
       a: a,
       b: b,
       f: f,
       g: g,
       s1: s1,
       s2: s2,
       union: union,
       sing: sing,
       sel: sel,
       prop: prop,
       subset: subset,
       q: q,
       x: x,
       y: y,
       F: ff,
       G: gg,
       H: hh,
       A: set_a,
       B: set_b,
       U: set_op,
       P: p_var,
       ii: ii,
       io: io
     }}
  end

  defp ho_i_spec(0), do: member_of([:a, :b, :x, :y])

  defp ho_i_spec(depth) do
    sub_i = ho_i_spec(depth - 1)
    sub_set = ho_set_spec(depth - 1)

    frequency([
      {3, member_of([:a, :b, :x, :y])},
      {2, tuple({constant(:f), sub_i})},
      {2, tuple({constant(:g), sub_i, sub_i})},
      {2, tuple({constant(:F), sub_i})},
      {1, tuple({constant(:G), sub_i})},
      {1, tuple({constant(:H), sub_i, sub_i})},
      {2, tuple({constant(:sel), sub_set})}
    ])
  end

  defp ho_set_spec(0), do: member_of([:s1, :s2, :A, :B])

  defp ho_set_spec(depth) do
    sub_i = ho_i_spec(depth - 1)
    sub_set = ho_set_spec(depth - 1)

    frequency([
      {3, member_of([:s1, :s2, :A, :B])},
      {3, tuple({constant(:union), sub_set, sub_set})},
      {2, tuple({constant(:sing), sub_i})},
      {2, tuple({constant(:U), sub_set})},
      {1, tuple({constant(:lam_eq), sub_i})}
    ])
  end

  defp ho_ii_spec(0), do: member_of([:f, :F, :G])

  defp ho_ii_spec(depth) do
    sub_i = ho_i_spec(depth - 1)

    frequency([
      {3, member_of([:f, :F, :G])},
      {2, tuple({constant(:g_part), sub_i})},
      {2, tuple({constant(:H_part), sub_i})},
      {1, tuple({constant(:lam_g), sub_i})},
      {1, tuple({constant(:lam_const_i), sub_i})}
    ])
  end

  defp ho_o_spec(0), do: member_of([:q, :P])

  defp ho_o_spec(depth) do
    sub_i = ho_i_spec(depth - 1)
    sub_set = ho_set_spec(depth - 1)
    sub_o = ho_o_spec(depth - 1)

    frequency([
      {2, member_of([:q, :P])},
      {3, tuple({constant(:prop), sub_set})},
      {3, tuple({constant(:subset), sub_set, sub_set})},
      {2, tuple({constant(:set_app), sub_set, sub_i})},
      {1, tuple({constant(:not_o), sub_o})}
    ])
  end

  defp ho_pair_spec do
    one_of([
      tuple({ho_i_spec(2), ho_i_spec(2)}),
      tuple({ho_set_spec(2), ho_set_spec(2)}),
      tuple({ho_ii_spec(2), ho_ii_spec(2)}),
      tuple({ho_o_spec(2), ho_o_spec(2)})
    ])
  end

  defp build_ho(arena, sig, leaf) when is_atom(leaf), do: {arena, Map.fetch!(sig, leaf)}

  defp build_ho(arena, sig, {:g, l, r}) do
    {arena, tl} = build_ho(arena, sig, l)
    {arena, tr} = build_ho(arena, sig, r)
    {arena, gl} = Arena.mk_app(arena, sig.g, tl)
    Arena.mk_app(arena, gl, tr)
  end

  defp build_ho(arena, sig, {:H, l, r}) do
    {arena, tl} = build_ho(arena, sig, l)
    {arena, tr} = build_ho(arena, sig, r)
    {arena, hl} = Arena.mk_app(arena, sig[:H], tl)
    Arena.mk_app(arena, hl, tr)
  end

  defp build_ho(arena, sig, {:union, l, r}) do
    {arena, tl} = build_ho(arena, sig, l)
    {arena, tr} = build_ho(arena, sig, r)
    {arena, ul} = Arena.mk_app(arena, sig.union, tl)
    Arena.mk_app(arena, ul, tr)
  end

  defp build_ho(arena, sig, {:subset, l, r}) do
    {arena, tl} = build_ho(arena, sig, l)
    {arena, tr} = build_ho(arena, sig, r)
    {arena, sl} = Arena.mk_app(arena, sig.subset, tl)
    Arena.mk_app(arena, sl, tr)
  end

  defp build_ho(arena, sig, {:set_app, s_spec, i_spec}) do
    {arena, s} = build_ho(arena, sig, s_spec)
    {arena, i} = build_ho(arena, sig, i_spec)
    {arena, app} = Arena.mk_app(arena, s, i)
    Arena.beta_eta_norm(arena, app)
  end

  defp build_ho(arena, sig, {:g_part, arg}) do
    {arena, t} = build_ho(arena, sig, arg)
    Arena.mk_app(arena, sig.g, t)
  end

  defp build_ho(arena, sig, {:H_part, arg}) do
    {arena, t} = build_ho(arena, sig, arg)
    Arena.mk_app(arena, sig[:H], t)
  end

  defp build_ho(arena, sig, {:lam_eq, arg}) do
    {arena, t} = build_ho(arena, sig, arg)
    {arena, b0} = Arena.mk_bvar(arena, 0, :i)
    {arena, eq} = Arena.mk_eq(arena, b0, t)
    Arena.mk_lam(arena, :i, eq)
  end

  defp build_ho(arena, sig, {:lam_g, arg}) do
    {arena, t} = build_ho(arena, sig, arg)
    {arena, b0} = Arena.mk_bvar(arena, 0, :i)
    {arena, gb0} = Arena.mk_app(arena, sig.g, b0)
    {arena, body} = Arena.mk_app(arena, gb0, t)
    Arena.mk_lam(arena, :i, body)
  end

  defp build_ho(arena, sig, {:lam_const_i, arg}) do
    {arena, t} = build_ho(arena, sig, arg)
    Arena.mk_lam(arena, :i, t)
  end

  defp build_ho(arena, sig, {:not_o, arg}) do
    {arena, t} = build_ho(arena, sig, arg)
    {arena, n} = Arena.mk_not(arena, t)
    Arena.beta_eta_norm(arena, n)
  end

  defp build_ho(arena, sig, {head, arg}) do
    {arena, t} = build_ho(arena, sig, arg)
    Arena.mk_app(arena, Map.fetch!(sig, head), t)
  end

  property "FO fast path produces exact same unifiers and cutoffs as full Huet" do
    check all(
            pair_specs <- list_of(ho_pair_spec(), min_length: 1, max_length: 3),
            max_runs: 500
          ) do
      {arena, sig} = ho_signature()

      {pairs, arena} =
        Enum.map_reduce(pair_specs, arena, fn {s_spec, t_spec}, ar ->
          {ar, s} = build_ho(ar, sig, s_spec)
          {ar, t} = build_ho(ar, sig, t_spec)
          {{s, t}, ar}
        end)

      assert_same_as_huet(arena, pairs, 100, max_depth: 3, max_unifiers: 4)
    end
  end

  test "FO fast path differential soundness across FO, occurs-check, connectives, and HO cases" do
    {arena, s} = signature()
    {arena, z} = Arena.mk_fvar(arena, 5, :i)
    {arena, fa} = Arena.mk_app(arena, s.f, s.a)
    {arena, fb} = Arena.mk_app(arena, s.f, s.b)
    {arena, fx} = Arena.mk_app(arena, s.f, s.x)
    {arena, fy} = Arena.mk_app(arena, s.f, s.y)
    {arena, ffx} = Arena.mk_app(arena, s.f, fx)
    {arena, ga} = Arena.mk_app(arena, s.g, s.a)
    {arena, gab} = Arena.mk_app(arena, ga, s.b)
    {arena, gx} = Arena.mk_app(arena, s.g, s.x)
    {arena, gxa} = Arena.mk_app(arena, gx, s.a)
    {arena, gy} = Arena.mk_app(arena, s.g, s.y)
    {arena, gyz} = Arena.mk_app(arena, gy, z)
    {arena, gxy} = Arena.mk_app(arena, gx, s.y)
    {arena, g_fx} = Arena.mk_app(arena, s.g, fx)
    {arena, g_fx_b} = Arena.mk_app(arena, g_fx, s.b)

    # Proposition / connective terms
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, :o})
    {arena, p} = Arena.mk_const(arena, "p", io)
    {arena, q_const} = Arena.mk_const(arena, "q", :o)
    {arena, px_o} = Arena.mk_fvar(arena, 6, :o)
    {arena, py_o} = Arena.mk_fvar(arena, 7, :o)
    {arena, pa} = Arena.mk_app(arena, p, s.a)
    {arena, pb} = Arena.mk_app(arena, p, s.b)
    {arena, not_pa} = Arena.mk_not(arena, pa)
    {arena, not_not_pa} = Arena.mk_not(arena, not_pa)
    {arena, not_px} = Arena.mk_not(arena, px_o)
    {arena, or_pa_pb} = Arena.mk_or(arena, pa, pb)
    {arena, or_px_q} = Arena.mk_or(arena, px_o, q_const)
    {arena, or_py_px} = Arena.mk_or(arena, py_o, px_o)
    {arena, truth} = Arena.mk_const(arena, "$true", :o)
    {arena, eq_ab} = Arena.mk_eq(arena, s.a, s.b)
    {arena, eq_xy} = Arena.mk_eq(arena, s.x, s.y)
    {arena, eq_oo} = Arena.mk_eq(arena, pa, pb)

    # Custom base type
    {arena, nat_ty} = Arena.intern_type(arena, {:base, "nat"})
    {arena, n0} = Arena.mk_const(arena, "zero", nat_ty)
    {arena, nx} = Arena.mk_fvar(arena, 8, nat_ty)

    # Higher-order terms (lambdas, quantifiers, flex heads)
    {arena, b0} = Arena.mk_bvar(arena, 0, :i)
    {arena, lam_id} = Arena.mk_lam(arena, :i, b0)
    {arena, lam_const_a} = Arena.mk_lam(arena, :i, s.a)
    {arena, f_b0} = Arena.mk_app(arena, s.f, b0)
    {arena, lam_fx} = Arena.mk_lam(arena, :i, f_b0)
    {arena, redex_a} = Arena.mk_app(arena, lam_id, s.a)
    {arena, redex_erase_x} = Arena.mk_app(arena, lam_const_a, s.x)
    {arena, p_b0} = Arena.mk_app(arena, p, b0)
    {arena, all_p} = Arena.mk_forall(arena, :i, p_b0)
    {arena, big_f_a} = Arena.mk_app(arena, s[:F], s.a)
    {arena, big_f_x} = Arena.mk_app(arena, s[:F], s.x)
    {arena, big_f_y} = Arena.mk_app(arena, s[:F], s.y)
    {arena, big_g_b} = Arena.mk_app(arena, s[:G], s.b)
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, iii} = Arena.intern_type(arena, {:arrow, :i, ii})
    {arena, ii_ii} = Arena.intern_type(arena, {:arrow, ii, ii})
    {arena, big_h} = Arena.mk_fvar(arena, 9, iii)
    {arena, big_k} = Arena.mk_fvar(arena, 10, ii_ii)
    {arena, big_ha} = Arena.mk_app(arena, big_h, s.a)
    {arena, big_hb} = Arena.mk_app(arena, big_h, s.b)
    {arena, big_kf} = Arena.mk_app(arena, big_k, s[:F])
    {arena, not_py} = Arena.mk_not(arena, py_o)
    {arena, gb} = Arena.mk_app(arena, s.g, s.b)
    {arena, io_io} = Arena.intern_type(arena, {:arrow, io, io})
    {arena, io_io_io} = Arena.intern_type(arena, {:arrow, io, io_io})
    {arena, io_io_o} = Arena.intern_type(arena, {:arrow, io, {:arrow, io, :o}})
    {arena, union_c} = Arena.mk_const(arena, "union", io_io_io)
    {arena, subset_c} = Arena.mk_const(arena, "subset", io_io_o)
    {arena, s1_c} = Arena.mk_const(arena, "s1", io)
    {arena, s2_c} = Arena.mk_const(arena, "s2", io)
    {arena, set_a} = Arena.mk_fvar(arena, 11, io)
    {arena, set_b} = Arena.mk_fvar(arena, 12, io)
    {arena, set_c} = Arena.mk_fvar(arena, 13, io)
    {arena, u_ab} = Arena.mk_app(arena, union_c, set_a)
    {arena, u_ab} = Arena.mk_app(arena, u_ab, set_b)
    {arena, u_12} = Arena.mk_app(arena, union_c, s1_c)
    {arena, u_12} = Arena.mk_app(arena, u_12, s2_c)
    {arena, sub_lhs} = Arena.mk_app(arena, subset_c, u_ab)
    {arena, sub_lhs} = Arena.mk_app(arena, sub_lhs, set_c)
    {arena, sub_rhs} = Arena.mk_app(arena, subset_c, u_12)
    {arena, sub_rhs} = Arena.mk_app(arena, sub_rhs, u_12)

    cases = [
      # Empty and trivial
      [],
      [{s.a, s.a}],
      [{s.x, s.x}],
      # First-order unifiable (single, chains, shared vars, multi-pair)
      [{s.x, s.a}],
      [{s.a, s.x}],
      [{s.x, s.y}],
      [{s.y, s.x}],
      [{s.x, s.y}, {s.y, s.x}],
      [{s.x, s.y}, {s.y, z}, {z, fa}],
      [{s.y, s.a}, {s.x, gyz}, {z, s.b}],
      [{gxy, gab}],
      [{g_fx_b, gxy}],
      [{nx, n0}],
      # Connectives and equations
      [{eq_xy, eq_ab}],
      [{eq_ab, eq_oo}],
      [{not_px, not_pa}],
      [{or_px_q, or_pa_pb}],
      [{not_pa, or_pa_pb}],
      [{px_o, not_not_pa}],
      [{py_o, truth}, {px_o, or_py_px}],
      # Rigid clashes and type mismatches
      [{s.a, s.b}],
      [{fa, fb}],
      [{fa, s.a}],
      [{s.a, fa}],
      [{fa, gab}],
      [{s.a, pa}],
      [{s[:F], s.a}],
      [{s.a, n0}],
      # Occurs-check failures (direct & indirect)
      [{s.x, fx}],
      [{fx, s.x}],
      [{s.x, ffx}],
      [{s.x, s.y}, {s.y, fx}],
      [{s.y, gxa}, {s.x, fy}],
      [{px_o, not_px}],
      [{px_o, or_px_q}],
      # Higher-order (arrow types, lambdas, quantifiers, flex heads, flex occurs)
      [{s.f, s[:F]}],
      [{s[:F], s[:G]}],
      [{lam_id, s[:F]}],
      [{lam_id, lam_fx}],
      [{s.x, redex_a}],
      [{s.x, redex_erase_x}],
      [{px_o, all_p}],
      [{all_p, all_p}],
      [{big_f_a, fa}],
      [{fa, big_f_a}],
      [{big_f_a, s.a}],
      [{big_f_a, big_g_b}],
      [{s.x, big_f_a}],
      [{big_f_a, s.x}],
      [{s.x, big_f_x}],
      [{s.x, big_f_y}, {s.y, s.x}],
      [{s.x, fy}, {s.y, big_f_x}],
      # Arrow-typed rigid terms, bare arrow variables, bound-head interactions, and SEU-style sets
      [{ga, gb}],
      [{ga, s.f}],
      [{s[:F], ga}, {s[:F], gb}],
      [{s[:F], gx}, {s[:F], ga}],
      [{s[:F], gx}, {s.x, big_f_a}],
      [{s.x, big_f_a}, {s[:F], gx}],
      [{s[:F], big_ha}],
      [{big_ha, s[:F]}],
      [{s[:F], big_ha}, {s[:F], big_hb}],
      [{s[:F], big_kf}],
      [{s[:F], s[:G]}, {s[:G], s[:F]}],
      [{s[:F], s[:G]}, {big_f_a, fb}],
      [{py_o, not_px}, {px_o, not_py}],
      [{sub_lhs, sub_rhs}],
      [{u_12, s1_c}],
      [{set_a, u_12}, {set_b, set_a}]
    ]

    for pairs <- cases do
      assert_same_as_huet(arena, pairs)
    end

    # Edge-case options (`max_unifiers: 0`, `max_steps: 0`, `max_depth: 0`)
    for opts <- [[max_unifiers: 0], [max_steps: 0], [max_depth: 0]] do
      assert_same_as_huet(arena, [], 100, opts)
      assert_same_as_huet(arena, [{s.x, s.a}], 100, opts)
      assert_same_as_huet(arena, [{s.a, s.b}], 100, opts)
      assert_same_as_huet(arena, [{big_f_a, fa}], 100, opts)
    end
  end

  # ---------------------------------------------------------------------------
  # Delayed unification (`Unify.unifiers_with_constraints/4`)
  # ---------------------------------------------------------------------------

  defp rewrite_once(arena, term_id, from_id, to_id) do
    if term_id == from_id do
      {arena, to_id}
    else
      case Arena.get_node(arena, term_id) do
        {4, _, _, l, r} ->
          {arena, l2} = rewrite_once(arena, l, from_id, to_id)
          {arena, r2} = rewrite_once(arena, r, from_id, to_id)
          if l2 == l and r2 == r, do: {arena, term_id}, else: Arena.mk_app(arena, l2, r2)

        {6, _, _, l, r} ->
          {arena, l2} = rewrite_once(arena, l, from_id, to_id)
          {arena, r2} = rewrite_once(arena, r, from_id, to_id)
          if l2 == l and r2 == r, do: {arena, term_id}, else: Arena.mk_eq(arena, l2, r2)

        {7, _, _, a, _} ->
          {arena, a2} = rewrite_once(arena, a, from_id, to_id)
          if a2 == a, do: {arena, term_id}, else: Arena.mk_not(arena, a2)

        {8, _, _, l, r} ->
          {arena, l2} = rewrite_once(arena, l, from_id, to_id)
          {arena, r2} = rewrite_once(arena, r, from_id, to_id)
          if l2 == l and r2 == r, do: {arena, term_id}, else: Arena.mk_or(arena, l2, r2)

        _ ->
          {arena, term_id}
      end
    end
  end

  defp rewrite_all(arena, term_id, cpairs), do: rewrite_all(arena, term_id, cpairs, 8)

  defp rewrite_all(arena, term_id, _cpairs, 0), do: {arena, term_id}

  defp rewrite_all(arena, term_id, cpairs, fuel) do
    {arena, next} =
      Enum.reduce(cpairs, {arena, term_id}, fn {from_id, to_id}, {ar, cur} ->
        {ar, cur2} = rewrite_once(ar, cur, from_id, to_id)
        if cur2 == cur, do: {ar, cur}, else: Arena.beta_eta_norm(ar, cur2)
      end)

    if next == term_id do
      {arena, term_id}
    else
      rewrite_all(arena, next, cpairs, fuel - 1)
    end
  end

  defp assert_sound_constraints(arena, orig_pairs, constraints, max_constraints) do
    for {partial_subst, cpairs} <- constraints do
      assert length(cpairs) >= 1 and length(cpairs) <= max_constraints

      for {c_l, c_r} <- cpairs do
        assert c_l != c_r
        assert Arena.type_of(arena, c_l) == Arena.type_of(arena, c_r)
        refute Arena.has_loose_bvar?(arena, c_l, 0)
        refute Arena.has_loose_bvar?(arena, c_r, 0)
        refute Terms.fvar?(arena, c_l)
        refute Terms.fvar?(arena, c_r)
      end

      for {orig_s, orig_t} <- orig_pairs do
        {arena, s1} = Arena.subst_fvar(arena, orig_s, partial_subst)
        {arena, t1} = Arena.subst_fvar(arena, orig_t, partial_subst)
        {arena, s_rw} = rewrite_all(arena, s1, cpairs)
        {_arena, t_rw} = rewrite_all(arena, t1, cpairs)
        assert s_rw == t_rw
      end
    end
  end

  test "unifiers_with_constraints returns no constraints on full success or definite clash" do
    {arena, s} = signature()
    {arena, fa} = Arena.mk_app(arena, s.f, s.a)
    {arena, fb} = Arena.mk_app(arena, s.f, s.b)
    {arena, big_f_a} = Arena.mk_app(arena, s[:F], s.a)

    # Empty pairs
    assert {_ar, 100, [%{}], [], 0} = Unify.unifiers_with_constraints(arena, [], 100)

    # First-order success
    assert {_ar, 100, [%{1 => a_id}], [], 0} =
             Unify.unifiers_with_constraints(arena, [{s.x, s.a}], 100)

    assert a_id == s.a

    # Higher-order success within depth bound -> no delayed constraints emitted
    {ar, _nf, unifiers, constraints, _cut} =
      Unify.unifiers_with_constraints(arena, [{big_f_a, fa}], 100, max_depth: 2)

    assert unifiers != []
    assert constraints == []

    for subst <- unifiers do
      {ar, l} = Arena.subst_fvar(ar, big_f_a, subst)
      {_ar, r} = Arena.subst_fvar(ar, fa, subst)
      assert l == r
    end

    # Definite rigid clashes -> no unifiers, no constraints
    assert {_ar, 100, [], [], 0} = Unify.unifiers_with_constraints(arena, [{s.a, s.b}], 100)
    assert {_ar, 100, [], [], 0} = Unify.unifiers_with_constraints(arena, [{fa, fb}], 100)
    assert {_ar, 100, [], [], 0} = Unify.unifiers_with_constraints(arena, [{fa, s.a}], 100)
  end

  test "unifiers_with_constraints returns sound constrained pairs at depth 0 and depth 1 cutoffs" do
    {arena, s} = signature()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, g_unary} = Arena.mk_const(arena, "g1", ii)
    {arena, h_unary} = Arena.mk_const(arena, "h1", ii)
    {arena, ha} = Arena.mk_app(arena, h_unary, s.a)
    {arena, g_ha} = Arena.mk_app(arena, g_unary, ha)
    {arena, big_f_a} = Arena.mk_app(arena, s[:F], s.a)
    orig = [{big_f_a, g_ha}]

    # Depth 0 cutoff: returns the exact unsolved flex-rigid pair with empty partial subst
    {ar0, nf0, unifiers0, constraints0, cut0} =
      Unify.unifiers_with_constraints(arena, orig, 100, max_depth: 0)

    assert nf0 == 100
    assert unifiers0 == []
    assert cut0 == 1
    assert constraints0 == [{%{}, [{big_f_a, g_ha}]}]
    assert_sound_constraints(ar0, orig, constraints0, 2)

    # Depth 1 cutoff: imitates `g1` (`F := ^[x]: g1 @ (H1 @ x)`) and leaves `H1 @ a = h1 @ a`
    {ar1, nf1, unifiers1, constraints1, cut1} =
      Unify.unifiers_with_constraints(arena, orig, 100, max_depth: 1)

    assert nf1 > 100
    assert unifiers1 == []
    assert cut1 >= 1
    assert [{partial_subst, [{c_l, c_r}]}] = constraints1
    assert Map.has_key?(partial_subst, 3)
    assert c_r == ha
    assert Terms.flex?(ar1, c_l)
    assert_sound_constraints(ar1, orig, constraints1, 2)

    # Respects `max_constraints` bound when too many disagreements remain
    {arena, big_f_b} = Arena.mk_app(arena, s[:F], s.b)
    {arena, hb} = Arena.mk_app(arena, h_unary, s.b)
    {arena, g_hb} = Arena.mk_app(arena, g_unary, hb)
    two_pairs = [{big_f_a, g_ha}, {big_f_b, g_hb}]

    {_ar2, _nf2, [], constraints_cap1, _cut2} =
      Unify.unifiers_with_constraints(arena, two_pairs, 100, max_depth: 0, max_constraints: 1)

    assert constraints_cap1 == []

    {ar2, _nf2, [], constraints_cap2, _cut2} =
      Unify.unifiers_with_constraints(arena, two_pairs, 100, max_depth: 0, max_constraints: 2)

    assert length(constraints_cap2) == 1
    assert_sound_constraints(ar2, two_pairs, constraints_cap2, 2)
  end

  test "unifiers_with_constraints emits flex-flex constraint alongside trivial unifier on non-decomposable flex-flex pairs" do
    {arena, s} = signature()
    {arena, big_f_a} = Arena.mk_app(arena, s[:F], s.a)
    {arena, big_g_b} = Arena.mk_app(arena, s[:G], s.b)
    orig = [{big_f_a, big_g_b}]

    # Rigid arg clash (`a` vs `b`) forces `non_pattern_flex_flex` into lossy `trivial_flex_flex`.
    # Must return BOTH the trivial constant-function unifier AND the exact flex-flex constraint.
    {ar, _nf, unifiers, constraints, cutoffs} =
      Unify.unifiers_with_constraints(arena, orig, 100)

    assert length(unifiers) == 1
    assert cutoffs >= 1
    assert constraints == [{%{}, [{big_f_a, big_g_b}]}]
    assert_sound_constraints(ar, orig, constraints, 2)

    for subst <- unifiers do
      {ar, l} = Arena.subst_fvar(ar, big_f_a, subst)
      {_ar, r} = Arena.subst_fvar(ar, big_g_b, subst)
      assert l == r
    end

    # Partial subst (`x := a`) turns `F @ x = G @ b` into a rigid-clash flex-flex pair `F @ a = G @ b`.
    {arena, big_f_x} = Arena.mk_app(arena, s[:F], s.x)
    orig_with_subst = [{s.x, s.a}, {big_f_x, big_g_b}]

    {ar_sub, _nf_sub, unifiers_sub, constraints_sub, cutoffs_sub} =
      Unify.unifiers_with_constraints(arena, orig_with_subst, 100)

    assert length(unifiers_sub) == 1
    assert cutoffs_sub >= 1
    assert constraints_sub == [{%{1 => s.a}, [{big_f_a, big_g_b}]}]
    assert_sound_constraints(ar_sub, orig_with_subst, constraints_sub, 2)

    # Arity/type mismatch (`F : i > i` vs `H : i > i > i`) is also non-decomposable.
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, iii} = Arena.intern_type(arena, {:arrow, :i, ii})
    {arena, big_h} = Arena.mk_fvar(arena, 5, iii)
    {arena, big_h_a} = Arena.mk_app(arena, big_h, s.a)
    {arena, big_h_ab} = Arena.mk_app(arena, big_h_a, s.b)
    orig_arity = [{big_f_a, big_h_ab}]

    {ar_arity, _nf_arity, unifiers_arity, constraints_arity, cutoffs_arity} =
      Unify.unifiers_with_constraints(arena, orig_arity, 100)

    assert length(unifiers_arity) == 1
    assert cutoffs_arity >= 1
    assert constraints_arity == [{%{}, [{big_f_a, big_h_ab}]}]
    assert_sound_constraints(ar_arity, orig_arity, constraints_arity, 2)
  end

  test "unifiers_with_constraints emits no constraints for pattern or decomposable flex-flex pairs" do
    {arena, s} = signature()
    {arena, b0} = Arena.mk_bvar(arena, 0, :i)
    {arena, b1} = Arena.mk_bvar(arena, 1, :i)

    # Pattern flex-flex: `^ [X]: F @ X = ^ [X]: G @ X`
    {arena, f_b0} = Arena.mk_app(arena, s[:F], b0)
    {arena, g_b0} = Arena.mk_app(arena, s[:G], b0)
    {arena, lam_fx} = Arena.mk_lam(arena, :i, f_b0)
    {arena, lam_gx} = Arena.mk_lam(arena, :i, g_b0)

    {ar_pat, _nf, unifiers_pat, constraints_pat, cut_pat} =
      Unify.unifiers_with_constraints(arena, [{lam_fx, lam_gx}], 100)

    assert unifiers_pat != []
    assert constraints_pat == []
    assert cut_pat == 0

    for subst <- unifiers_pat do
      {ar_pat, l} = Arena.subst_fvar(ar_pat, lam_fx, subst)
      {ar_pat, l} = Arena.beta_eta_norm(ar_pat, l)
      {ar_pat, r} = Arena.subst_fvar(ar_pat, lam_gx, subst)
      {_ar_pat, r} = Arena.beta_eta_norm(ar_pat, r)
      assert l == r
    end

    # Self-head pattern flex-flex (reaches `pattern_flex_flex`):
    # `^ [X, Y]: H @ X @ Y = ^ [X, Y]: H @ Y @ X`
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, iii} = Arena.intern_type(arena, {:arrow, :i, ii})
    {arena, big_h} = Arena.mk_fvar(arena, 5, iii)
    {arena, h_xy} = Arena.mk_app(arena, big_h, b1)
    {arena, h_xy} = Arena.mk_app(arena, h_xy, b0)
    {arena, h_yx} = Arena.mk_app(arena, big_h, b0)
    {arena, h_yx} = Arena.mk_app(arena, h_yx, b1)
    {arena, lam_h_xy} = Terms.mk_lams(arena, [:i, :i], h_xy)
    {arena, lam_h_yx} = Terms.mk_lams(arena, [:i, :i], h_yx)

    {ar_self, _nf, unifiers_self, constraints_self, cut_self} =
      Unify.unifiers_with_constraints(arena, [{lam_h_xy, lam_h_yx}], 100)

    assert unifiers_self != []
    assert constraints_self == []
    assert cut_self == 0

    for subst <- unifiers_self do
      {ar_self, l} = Arena.subst_fvar(ar_self, lam_h_xy, subst)
      {_ar_self, r} = Arena.subst_fvar(ar_self, lam_h_yx, subst)
      assert l == r
    end

    # Decomposable non-pattern flex-flex: `F @ X = G @ Y`
    {arena, big_f_x} = Arena.mk_app(arena, s[:F], s.x)
    {arena, big_g_y} = Arena.mk_app(arena, s[:G], s.y)

    {ar_dec, _nf, unifiers_dec, constraints_dec, _cut_dec} =
      Unify.unifiers_with_constraints(arena, [{big_f_x, big_g_y}], 100)

    assert unifiers_dec != []
    assert constraints_dec == []

    for subst <- unifiers_dec do
      {ar_dec, l} = Arena.subst_fvar(ar_dec, big_f_x, subst)
      {_ar_dec, r} = Arena.subst_fvar(ar_dec, big_g_y, subst)
      assert l == r
    end
  end
end
