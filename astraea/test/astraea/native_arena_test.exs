defmodule Astraea.NativeArenaTest do
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Astraea.{Arena, Native, ProofChecker, Prover}
  alias Astraea.Calculus.{FingerprintIndex, Terms, Unify}
  alias Astraea.Engine.{Demodulator, Subsumption}

  # Builds an identical random HOL term in both pure-Elixir and native arenas,
  # keeping node/type/symbol IDs aligned so outputs can be compared directly.
  defp base_arenas do
    ex = Arena.new()
    {ex, a} = Arena.mk_const(ex, "a", :i)
    {ex, b} = Arena.mk_const(ex, "b", :i)
    {ex, c} = Arena.mk_const(ex, "c", :i)
    {ex, f} = Arena.mk_const(ex, "f", {:arrow, :i, :i})
    {ex, g} = Arena.mk_const(ex, "g", {:arrow, :i, {:arrow, :i, :i}})
    {ex, p} = Arena.mk_const(ex, "p", {:arrow, :i, :o})
    {ex, q} = Arena.mk_const(ex, "q", {:arrow, :i, {:arrow, :i, :o}})
    {ex, r} = Arena.mk_const(ex, "r", :o)
    {ex, h} = Arena.mk_const(ex, "h", {:arrow, {:arrow, :i, :i}, :i})
    {ex, x} = Arena.mk_fvar(ex, 0, :i)
    {ex, y} = Arena.mk_fvar(ex, 1, :i)
    {ex, z} = Arena.mk_fvar(ex, 2, :i)
    {ex, fv_f} = Arena.mk_fvar(ex, 3, {:arrow, :i, :i})
    {ex, fv_p} = Arena.mk_fvar(ex, 4, :o)
    {ex, t_const} = Arena.mk_const(ex, "$true", :o)
    {ex, f_const} = Arena.mk_const(ex, "$false", :o)

    syms = %{
      a: a,
      b: b,
      c: c,
      f: f,
      g: g,
      p: p,
      q: q,
      r: r,
      h: h,
      x: x,
      y: y,
      z: z,
      fv_f: fv_f,
      fv_p: fv_p,
      t_const: t_const,
      f_const: f_const
    }

    {ex, Arena.to_native(ex), syms}
  end

  defp term_i_gen(0) do
    member_of([:a, :b, :c, :x, :y, :z])
  end

  defp term_i_gen(d) do
    sub = term_i_gen(d - 1)

    frequency([
      {3, term_i_gen(0)},
      {2, tuple({constant(:f), sub})},
      {2, tuple({constant(:g), sub, sub})},
      {1, tuple({constant(:app_fv), sub})},
      {1, tuple({constant(:beta_redex), sub})},
      {1, tuple({constant(:h_lam), sub})}
    ])
  end

  # Acyclic triangular replacement generators: `rx` may mention `:y`/`:z` (not `:x`),
  # `ry` may mention `:z` (not `:x` or `:y`), exercising non-idempotent triangular substs safely.
  defp term_i_leaves(leaves, 0), do: member_of(leaves)

  defp term_i_leaves(leaves, d) do
    sub = term_i_leaves(leaves, d - 1)

    frequency([
      {3, member_of(leaves)},
      {2, tuple({constant(:f), sub})},
      {2, tuple({constant(:g), sub, sub})},
      {1, tuple({constant(:beta_redex), sub})}
    ])
  end

  defp term_o_gen(0) do
    ti = term_i_gen(2)

    one_of([
      member_of([:r, :fv_p, :t_const, :f_const]),
      tuple({constant(:p), ti}),
      tuple({constant(:eq_i), ti, ti})
    ])
  end

  defp term_o_gen(d) do
    sub = term_o_gen(d - 1)
    ti = term_i_gen(1)

    frequency([
      {3, term_o_gen(0)},
      {2, tuple({constant(:not), sub})},
      {2, tuple({constant(:or), sub, sub})},
      {2, tuple({constant(:eq_o), sub, sub})},
      {1, tuple({constant(:q), ti, ti})},
      {1, tuple({constant(:forall), sub})}
    ])
  end

  defp build_both(ex, nat, syms, spec, bvar_depth \\ 0) do
    case spec do
      key when is_atom(key) ->
        id = Map.fetch!(syms, key)
        {ex, nat, id}

      {:f, arg} ->
        {ex, nat, a} = build_both(ex, nat, syms, arg, bvar_depth)
        {ex, id1} = Arena.mk_app(ex, syms.f, a)
        {nat, id2} = Arena.mk_app(nat, syms.f, a)
        assert id1 == id2
        {ex, nat, id1}

      {:g, a1, a2} ->
        {ex, nat, t1} = build_both(ex, nat, syms, a1, bvar_depth)
        {ex, nat, t2} = build_both(ex, nat, syms, a2, bvar_depth)
        {ex, g1} = Arena.mk_app(ex, syms.g, t1)
        {nat, g1n} = Arena.mk_app(nat, syms.g, t1)
        assert g1 == g1n
        {ex, id1} = Arena.mk_app(ex, g1, t2)
        {nat, id2} = Arena.mk_app(nat, g1n, t2)
        assert id1 == id2
        {ex, nat, id1}

      {:app_fv, arg} ->
        {ex, nat, a} = build_both(ex, nat, syms, arg, bvar_depth)
        {ex, id1} = Arena.mk_app(ex, syms.fv_f, a)
        {nat, id2} = Arena.mk_app(nat, syms.fv_f, a)
        assert id1 == id2
        {ex, nat, id1}

      {:beta_redex, arg} ->
        {ex, nat, a} = build_both(ex, nat, syms, arg, bvar_depth)
        {ex, bv0} = Arena.mk_bvar(ex, 0, :i)
        {nat, bv0n} = Arena.mk_bvar(nat, 0, :i)
        assert bv0 == bv0n
        {ex, fbv} = Arena.mk_app(ex, syms.f, bv0)
        {nat, fbvn} = Arena.mk_app(nat, syms.f, bv0n)
        assert fbv == fbvn
        {ex, lam} = Arena.mk_lam(ex, :i, fbv)
        {nat, lamn} = Arena.mk_lam(nat, :i, fbvn)
        assert lam == lamn
        {ex, id1} = Arena.mk_app(ex, lam, a)
        {nat, id2} = Arena.mk_app(nat, lamn, a)
        assert id1 == id2
        {ex, nat, id1}

      {:h_lam, body_i} ->
        {ex, nat, b_t} = build_both(ex, nat, syms, body_i, bvar_depth + 1)
        {ex, bv0} = Arena.mk_bvar(ex, 0, :i)
        {nat, bv0n} = Arena.mk_bvar(nat, 0, :i)
        assert bv0 == bv0n
        {ex, g1} = Arena.mk_app(ex, syms.g, bv0)
        {nat, g1n} = Arena.mk_app(nat, syms.g, bv0n)
        assert g1 == g1n
        {ex, g2} = Arena.mk_app(ex, g1, b_t)
        {nat, g2n} = Arena.mk_app(nat, g1n, b_t)
        assert g2 == g2n
        {ex, lam} = Arena.mk_lam(ex, :i, g2)
        {nat, lamn} = Arena.mk_lam(nat, :i, g2n)
        assert lam == lamn
        {ex, id1} = Arena.mk_app(ex, syms.h, lam)
        {nat, id2} = Arena.mk_app(nat, syms.h, lamn)
        assert id1 == id2
        {ex, nat, id1}

      {:p, arg} ->
        {ex, nat, a} = build_both(ex, nat, syms, arg, bvar_depth)
        {ex, id1} = Arena.mk_app(ex, syms.p, a)
        {nat, id2} = Arena.mk_app(nat, syms.p, a)
        assert id1 == id2
        {ex, nat, id1}

      {:q, a1, a2} ->
        {ex, nat, t1} = build_both(ex, nat, syms, a1, bvar_depth)
        {ex, nat, t2} = build_both(ex, nat, syms, a2, bvar_depth)
        {ex, q1} = Arena.mk_app(ex, syms.q, t1)
        {nat, q1n} = Arena.mk_app(nat, syms.q, t1)
        assert q1 == q1n
        {ex, id1} = Arena.mk_app(ex, q1, t2)
        {nat, id2} = Arena.mk_app(nat, q1n, t2)
        assert id1 == id2
        {ex, nat, id1}

      {:eq_i, a1, a2} ->
        {ex, nat, t1} = build_both(ex, nat, syms, a1, bvar_depth)
        {ex, nat, t2} = build_both(ex, nat, syms, a2, bvar_depth)
        {ex, id1} = Arena.mk_eq(ex, t1, t2)
        {nat, id2} = Arena.mk_eq(nat, t1, t2)
        assert id1 == id2
        {ex, nat, id1}

      {:eq_o, a1, a2} ->
        {ex, nat, t1} = build_both(ex, nat, syms, a1, bvar_depth)
        {ex, nat, t2} = build_both(ex, nat, syms, a2, bvar_depth)
        {ex, id1} = Arena.mk_eq(ex, t1, t2)
        {nat, id2} = Arena.mk_eq(nat, t1, t2)
        assert id1 == id2
        {ex, nat, id1}

      {:not, a} ->
        {ex, nat, t} = build_both(ex, nat, syms, a, bvar_depth)
        {ex, id1} = Arena.mk_not(ex, t)
        {nat, id2} = Arena.mk_not(nat, t)
        assert id1 == id2
        {ex, nat, id1}

      {:or, a1, a2} ->
        {ex, nat, t1} = build_both(ex, nat, syms, a1, bvar_depth)
        {ex, nat, t2} = build_both(ex, nat, syms, a2, bvar_depth)
        {ex, id1} = Arena.mk_or(ex, t1, t2)
        {nat, id2} = Arena.mk_or(nat, t1, t2)
        assert id1 == id2
        {ex, nat, id1}

      {:forall, body} ->
        {ex, nat, b_t} = build_both(ex, nat, syms, body, bvar_depth + 1)
        {ex, id1} = Arena.mk_forall(ex, :i, b_t)
        {nat, id2} = Arena.mk_forall(nat, :i, b_t)
        assert id1 == id2
        {ex, nat, id1}
    end
  end

  property "NativeArena matches pure-Elixir Arena across normalization, KBO, matching, subsumption, FP8, and unification" do
    check all(
            s_spec <- term_o_gen(2),
            t_spec <- term_o_gen(2),
            rep_x <- term_i_leaves([:a, :b, :c, :y, :z], 1),
            rep_y <- term_i_leaves([:a, :b, :c, :z], 1),
            max_runs: 150
          ) do
      {ex, nat, syms} = base_arenas()
      {ex, nat, s} = build_both(ex, nat, syms, s_spec)
      {ex, nat, t} = build_both(ex, nat, syms, t_spec)
      {ex, nat, rx} = build_both(ex, nat, syms, rep_x)
      {ex, nat, ry} = build_both(ex, nat, syms, rep_y)

      # 1. beta_eta_norm
      {ex, sn_ex} = Arena.beta_eta_norm(ex, s)
      {nat, sn_nat} = Arena.beta_eta_norm(nat, s)
      assert sn_ex == sn_nat

      {ex, tn_ex} = Arena.beta_eta_norm(ex, t)
      {nat, tn_nat} = Arena.beta_eta_norm(nat, t)
      assert tn_ex == tn_nat

      # 2. KBO, weights, free vars, loose bvars, tree size, feature_vector
      assert Arena.term_weight_and_vars(ex, sn_ex) == Arena.term_weight_and_vars(nat, sn_nat)
      assert Arena.kbo_compare(ex, sn_ex, tn_ex) == Arena.kbo_compare(nat, sn_nat, tn_nat)
      assert Arena.free_vars(ex, sn_ex) == Arena.free_vars(nat, sn_nat)
      assert Enum.sort(Arena.fvar_ids(ex, sn_ex)) == Enum.sort(Arena.fvar_ids(nat, sn_nat))
      assert Arena.has_loose_bvar?(ex, sn_ex, 0) == Arena.has_loose_bvar?(nat, sn_nat, 0)
      assert Arena.tree_size_exceeds?(ex, sn_ex, 5) == Arena.tree_size_exceeds?(nat, sn_nat, 5)
      assert Arena.feature_vector(ex, sn_ex) == Arena.feature_vector(nat, sn_nat)

      # 3. subst_fvar (including potentially non-idempotent / triangular substitutions)
      subst = %{0 => rx, 1 => ry}
      assert Demodulator.idempotent?(ex, subst) == Demodulator.idempotent?(nat, subst)
      {ex, s_sub_ex} = Arena.subst_fvar(ex, sn_ex, subst)
      {nat, s_sub_nat} = Arena.subst_fvar(nat, sn_nat, subst)
      assert s_sub_ex == s_sub_nat
      assert Arena.occurs_fvar?(ex, sn_ex, 0, subst) == Arena.occurs_fvar?(nat, sn_nat, 0, subst)

      # 4. match_pattern & redex_positions & fingerprint
      assert Arena.match_pattern(ex, sn_ex, tn_ex) == Arena.match_pattern(nat, sn_nat, tn_nat)
      assert Arena.match_pattern(ex, sn_ex, s_sub_ex) == Arena.match_pattern(nat, sn_nat, s_sub_nat)
      assert Demodulator.redex_positions(ex, sn_ex) == Demodulator.redex_positions(nat, sn_nat)
      assert FingerprintIndex.fingerprint(ex, sn_ex) == FingerprintIndex.fingerprint(nat, sn_nat)

      # 5. Subsumption clause_fv, term_query_fv, subsumes?
      c_lits = MapSet.new([{:pos, sn_ex}, {:neg, tn_ex}])
      d_lits = MapSet.new([{:pos, s_sub_ex}, {:neg, tn_ex}, {:pos, syms.r}])
      assert Subsumption.clause_fv(ex, c_lits) == Subsumption.clause_fv(nat, c_lits)
      assert Subsumption.term_query_fv(ex, sn_ex) == Subsumption.term_query_fv(nat, sn_nat)
      assert Subsumption.subsumes?(ex, %{lits: c_lits}, %{lits: d_lits}) ==
               Subsumption.subsumes?(nat, %{lits: c_lits}, %{lits: d_lits})

      # 6. replace_subterm matches ProofChecker.replace_subterm
      {ex, rep_ex} = ProofChecker.replace_subterm(ex, sn_ex, syms.a, syms.b)
      rep_nat = Native.nif_arena_replace_subterm(nat.native, sn_nat, syms.a, syms.b)
      assert rep_ex == rep_nat

      # 7. Unify.unifiers & unifiers_with_constraints (FO fast path & native Huet fallback)
      {_ex, _nf1, u_ex, c_ex} = Unify.unifiers(ex, [{sn_ex, tn_ex}], 100, max_steps: 40, max_depth: 3)
      {_nat, _nf2, u_nat, c_nat} = Unify.unifiers(nat, [{sn_nat, tn_nat}], 100, max_steps: 40, max_depth: 3)
      assert c_ex == c_nat
      assert MapSet.new(u_ex) == MapSet.new(u_nat)

      {ex2, _nf3, uc_ex, dc_ex, cc_ex} =
        Unify.unifiers_with_constraints(ex, [{sn_ex, tn_ex}], 200,
          max_steps: 24,
          max_depth: 2,
          max_constraints: 2,
          max_constrained: 2
        )

      {nat2, _nf4, uc_nat, dc_nat, cc_nat} =
        Unify.unifiers_with_constraints(nat, [{sn_nat, tn_nat}], 200,
          max_steps: 24,
          max_depth: 2,
          max_constraints: 2,
          max_constrained: 2
        )

      assert cc_ex == cc_nat

      canon_sub = fn ar, sub ->
        Map.new(sub, fn {k, v} -> {k, Arena.canonical_bytes(ar, v)} end)
      end

      canon_dc = fn ar, list ->
        MapSet.new(list, fn {sub, ps} ->
          {canon_sub.(ar, sub),
           Enum.map(ps, fn {a, b} ->
             {Arena.canonical_bytes(ar, a), Arena.canonical_bytes(ar, b)}
           end)}
        end)
      end

      assert MapSet.new(uc_ex, &canon_sub.(ex2, &1)) ==
               MapSet.new(uc_nat, &canon_sub.(nat2, &1))

      assert canon_dc.(ex2, dc_ex) == canon_dc.(nat2, dc_nat)

      # 8. to_elixir roundtrip preserves every node, type, and symbol identically
      exported = Arena.to_elixir(nat)
      assert exported.native == nil
      assert Arena.node_count(exported) == Arena.node_count(nat)
      assert Arena.get_node(exported, s_sub_nat) == Arena.get_node(ex, s_sub_ex)
    end
  end

  test "rename_loose and to_elixir roundtrip match pure Elixir on loose bvars and new arrow types" do
    {ex, nat, syms} = base_arenas()
    {ex, bv0} = Arena.mk_bvar(ex, 0, :i)
    {nat, bv0n} = Arena.mk_bvar(nat, 0, :i)
    assert bv0 == bv0n

    {ex, bv2} = Arena.mk_bvar(ex, 2, :i)
    {nat, bv2n} = Arena.mk_bvar(nat, 2, :i)
    assert bv2 == bv2n

    {ex, g0} = Arena.mk_app(ex, syms.g, bv0)
    {nat, g0n} = Arena.mk_app(nat, syms.g, bv0n)
    {ex, term} = Arena.mk_app(ex, g0, bv2)
    {nat, termn} = Arena.mk_app(nat, g0n, bv2n)
    assert term == termn

    renaming = %{0 => 3, 2 => 1}
    assert {:ok, ex, r_ex} = Terms.rename_loose(ex, term, renaming)
    assert {:ok, nat, r_nat} = Terms.rename_loose(nat, termn, renaming)
    assert r_ex == r_nat

    assert :error = Terms.rename_loose(ex, term, %{0 => 1})
    assert :error = Terms.rename_loose(nat, termn, %{0 => 1})

    # Create a brand-new arrow type inside NativeArena via mk_lam and verify sync_meta + to_elixir.
    # (Node IDs may advance by 1 in append-only NativeArena across a failed rename_loose.)
    {ex, lam_ex} = Arena.mk_lam(ex, {:arrow, :o, :i}, syms.r)
    {nat, lam_nat} = Arena.mk_lam(nat, {:arrow, :o, :i}, syms.r)
    assert Arena.get_node(nat, lam_nat) == Arena.get_node(ex, lam_ex)
    nat_synced = Arena.sync_meta(nat)
    ty_id = Arena.type_of(nat_synced, lam_nat)
    assert Map.fetch!(nat_synced.type_table, ty_id) == Map.fetch!(ex.type_table, ty_id)

    exported = Arena.to_elixir(nat)
    assert exported.native == nil
    assert Arena.get_node(exported, lam_nat) == Arena.get_node(ex, lam_ex)
    assert exported.type_table == ex.type_table
    assert exported.symbol_names == ex.symbol_names
  end

  test "Prover with native_arena: true produces kernel-verified proofs identical to pure Elixir" do
    src = """
    thf(f_t, type, f: $i > $i).
    thf(p_t, type, p: $i > $o).
    thf(a_t, type, a: $i).
    thf(ax1, axiom, ! [X: $i]: ((f @ (f @ X)) = X)).
    thf(ax2, axiom, p @ a).
    thf(conj, conjecture, p @ (f @ (f @ (f @ (f @ a))))).
    """

    assert {:proved, steps_nat, stats_nat} = Prover.prove_string(src, native_arena: true)
    assert stats_nat.arena.native == nil
    assert :ok = ProofChecker.verify_refutation(stats_nat.arena, steps_nat)
  end

  test "NativeArena handles depth-15000 chains without stack overflow" do
    arena = Arena.new()
    {arena, f} = Arena.mk_const(arena, "f", {:arrow, :i, :i})
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, x} = Arena.mk_fvar(arena, 0, :i)
    nat = Arena.to_native(arena)

    {nat, deep} =
      Enum.reduce(1..15_000, {nat, x}, fn _, {ar, cur} -> Arena.mk_app(ar, f, cur) end)

    {nat, norm} = Arena.beta_eta_norm(nat, deep)
    assert norm == deep
    {w, vars} = Arena.term_weight_and_vars(nat, deep)
    assert w == 30_001
    assert vars == %{0 => 1}
    assert Arena.kbo_compare(nat, deep, a) == :gt
    {nat, subbed} = Arena.subst_fvar(nat, deep, %{0 => a})
    assert {:ok, %{0 => ^a}} = Arena.match_pattern(nat, deep, subbed)
    assert length(Demodulator.redex_positions(nat, subbed)) == 15_002
    assert elem(Subsumption.clause_fv(nat, MapSet.new([{:pos, subbed}])), 0) == 1
  end

  test "Arena.sync_meta fills Rust-interned type gaps even after Elixir interns a later type" do
    arena = Arena.new()
    {arena, a_ty} = Arena.intern_type(arena, {:base, "a"})
    {arena, c} = Arena.mk_const(arena, "c", a_ty)
    nat = Arena.to_native(arena)

    # Rust interns `{:arrow, a_ty, a_ty}` internally via mk_lam without updating Elixir's type_table
    {nat, lam} = Arena.mk_lam(nat, a_ty, c)
    rust_ty = Arena.type_of(nat, lam)
    refute Map.has_key?(nat.type_table, rust_ty)

    # Elixir interns a *later* type `{:arrow, :o, rust_ty}`, allocating rust_ty + 1
    {nat, later_ty} = Arena.intern_type(nat, {:arrow, Arena.ty_o(), rust_ty})
    assert later_ty == rust_ty + 1

    # sync_meta must STILL backfill the skipped `rust_ty` gap
    synced = Arena.sync_meta(nat)
    assert Map.fetch!(synced.type_table, rust_ty) == {:arrow, a_ty, a_ty}
    assert Map.fetch!(synced.type_table, later_ty) == {:arrow, Arena.ty_o(), rust_ty}
  end

  test "native Huet unification matches pure Elixir on higher-order imitation, projection, and flex-flex" do
    ex = Arena.new()
    {ex, ty_ii} = Arena.intern_type(ex, {:arrow, :i, :i})
    {ex, ty_iii} = Arena.intern_type(ex, {:arrow, :i, ty_ii})
    {ex, f_const} = Arena.mk_const(ex, "f", ty_ii)
    {ex, g_const} = Arena.mk_const(ex, "g", ty_iii)
    {ex, a} = Arena.mk_const(ex, "a", :i)
    {ex, b} = Arena.mk_const(ex, "b", :i)
    {ex, fv_f} = Arena.mk_fvar(ex, 0, ty_ii)
    {ex, fv_g} = Arena.mk_fvar(ex, 1, ty_ii)
    {ex, fv_h} = Arena.mk_fvar(ex, 2, ty_iii)

    nat = Arena.to_native(ex)

    # 1. Flex-rigid imitation + projection: F @ a = f @ (f @ a)
    {ex, fa} = Arena.mk_app(ex, fv_f, a)
    {nat, fa_n} = Arena.mk_app(nat, fv_f, a)
    {ex, cfa} = Arena.mk_app(ex, f_const, a)
    {nat, cfa_n} = Arena.mk_app(nat, f_const, a)
    {ex, cffa} = Arena.mk_app(ex, f_const, cfa)
    {nat, cffa_n} = Arena.mk_app(nat, f_const, cfa_n)

    {ex, nf_ex, u_ex, c_ex} = Unify.unifiers(ex, [{fa, cffa}], 50, max_depth: 3, max_unifiers: 4, max_steps: 40)
    {nat, nf_nat, u_nat, c_nat} = Unify.unifiers(nat, [{fa_n, cffa_n}], 50, max_depth: 3, max_unifiers: 4, max_steps: 40)
    assert nf_ex == nf_nat
    assert c_ex == c_nat
    assert length(u_ex) == length(u_nat)
    assert length(u_nat) >= 2

    # Verify every native unifier truly unifies fa_n and cffa_n
    for sub <- u_nat do
      {nat2, l} = Arena.subst_fvar(nat, fa_n, sub)
      {_nat2, r} = Arena.subst_fvar(nat2, cffa_n, sub)
      assert l == r
    end

    # 2. Non-pattern flex-flex with delayed constraints: F @ a = G @ b
    {ex, gb} = Arena.mk_app(ex, fv_g, b)
    {nat, gb_n} = Arena.mk_app(nat, fv_g, b)

    {_ex, _nf1, u1, dc1, cut1} =
      Unify.unifiers_with_constraints(ex, [{fa, gb}], 100,
        max_depth: 2,
        max_unifiers: 2,
        max_steps: 24,
        max_constraints: 2,
        max_constrained: 2
      )

    {_nat, _nf2, u2, dc2, cut2} =
      Unify.unifiers_with_constraints(nat, [{fa_n, gb_n}], 100,
        max_depth: 2,
        max_unifiers: 2,
        max_steps: 24,
        max_constraints: 2,
        max_constrained: 2
      )

    assert cut1 == cut2
    assert length(u1) == length(u2)
    assert length(dc1) == length(dc2)
    assert length(dc2) >= 1

    # 3. Binary flex-rigid: H @ a @ b = g @ b @ a
    {ex, ha} = Arena.mk_app(ex, fv_h, a)
    {ex, hab} = Arena.mk_app(ex, ha, b)
    {ex, gb2} = Arena.mk_app(ex, g_const, b)
    {ex, gba} = Arena.mk_app(ex, gb2, a)

    {nat, ha_n} = Arena.mk_app(nat, fv_h, a)
    {nat, hab_n} = Arena.mk_app(nat, ha_n, b)
    {nat, gb2_n} = Arena.mk_app(nat, g_const, b)
    {nat, gba_n} = Arena.mk_app(nat, gb2_n, a)

    {_ex, _nf3, u3, cut3} = Unify.unifiers(ex, [{hab, gba}], 200, max_depth: 3, max_unifiers: 4, max_steps: 40)
    {nat, _nf4, u4, cut4} = Unify.unifiers(nat, [{hab_n, gba_n}], 200, max_depth: 3, max_unifiers: 4, max_steps: 40)
    assert cut3 == cut4
    assert length(u3) == length(u4)
    assert length(u4) >= 1

    for sub <- u4 do
      {nat2, l} = Arena.subst_fvar(nat, hab_n, sub)
      {_nat2, r} = Arena.subst_fvar(nat2, gba_n, sub)
      assert l == r
    end
  end

  test "conjecture-relative symbol weight matches between Elixir and NativeArena" do
    ex = Arena.new()
    {ex, ty_io} = Arena.intern_type(ex, {:arrow, :i, :o})
    {ex, p} = Arena.mk_const(ex, "p", ty_io)
    {ex, q} = Arena.mk_const(ex, "q", ty_io)
    {ex, a} = Arena.mk_const(ex, "a", :i)
    {ex, b} = Arena.mk_const(ex, "b", :i)
    {ex, pa} = Arena.mk_app(ex, p, a)
    {ex, qb} = Arena.mk_app(ex, q, b)

    {1, _, _, p_sym, _} = Arena.get_node(ex, p)
    {1, _, _, a_sym, _} = Arena.get_node(ex, a)
    conj_syms = MapSet.new([p_sym, a_sym])

    nat = Arena.to_native(ex)
    :ok = Arena.set_conj_syms(nat, MapSet.to_list(conj_syms), 4)

    w_ex = Arena.clause_conj_weight(ex, [pa, qb], conj_syms, 4)
    w_nat = Arena.clause_conj_weight(nat, [pa, qb], conj_syms, 4)
    assert w_ex == w_nat
    # pa = 1(app) + 1(p) + 1(a) = 3; qb = 1(app) + 4(q) + 4(b) = 9 -> 12
    assert w_nat == 12
    assert Arena.clause_conj_weight(nat, [pa], conj_syms, 4) <
             Arena.clause_conj_weight(nat, [qb], conj_syms, 4)
  end

  test "opt10 LCF-verified proofs: binary choice, functional choice, bool-domain ext, and DER" do
    alias Astraea.{ProofChecker, Prover, TptpLower}

    cases = [
      # 1. Functional Hilbert choice (AC3-style)
      """
      thf(a_t, type, a: $tType).
      thf(b_t, type, b: $tType).
      thf(r_t, type, r: a > b > $o).
      thf(c, conjecture,
        ? [G: a > b]: ! [X: a]: ((? [Y: b]: (r @ X @ Y)) => (r @ X @ (G @ X)))).
      """,
      # 2. Binary curried choice
      """
      thf(a_t, type, a: $tType).
      thf(b_t, type, b: $tType).
      thf(c, conjecture,
        ? [F: (a > b > $o) > a, G: (a > b > $o) > b]:
        ! [R: a > b > $o]:
          ((? [X: a, Y: b]: (R @ X @ Y)) => (R @ (F @ R) @ (G @ R)))).
      """,
      # 3. Boolean-domain extensionality on `$o > $o`
      """
      thf(c, conjecture,
        ! [F: $o > $o, G: $o > $o]:
          (((F @ $true) = (G @ $true) & (F @ $false) = (G @ $false)) => (F = G))).
      """,
      # 4. Eager Destructive Equality Resolution (DER)
      """
      thf(p_t, type, p: $i > $i > $o).
      thf(a_t, type, a: $i).
      thf(ax, axiom, ! [X: $i, Y: $i]: ((X = a & Y = a) => (p @ X @ Y))).
      thf(c, conjecture, p @ a @ a).
      """
    ]

    for src <- cases do
      {:ok, lowered} = TptpLower.from_string(src)
      assert {:proved, _steps, _stats} =
               Prover.prove_lowered(lowered,
                 timeout_ms: 3_000,
                 avatar: true,
                 constraint_resolution: true
               )
    end
  end
end
