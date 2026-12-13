defmodule Astraea.Engine.DemodulatorTest do
  use ExUnit.Case, async: true

  alias Astraea.Arena
  alias Astraea.Engine.Demodulator

  @tag_bvar 2
  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8
  @tag_forall 9

  # Unmemoized reference implementations used as oracles on small/medium terms.
  defp ref_has_loose_bvar?(arena, term_id, depth) do
    case Arena.get_node(arena, term_id) do
      {@tag_bvar, _, _, idx, _} -> idx >= depth
      {@tag_not, _, _, l, _} -> ref_has_loose_bvar?(arena, l, depth)
      {t, _, _, _, r} when t in [@tag_lam, @tag_forall] -> ref_has_loose_bvar?(arena, r, depth + 1)
      {t, _, _, l, r} when t in [@tag_app, @tag_eq, @tag_or] ->
        ref_has_loose_bvar?(arena, l, depth) or ref_has_loose_bvar?(arena, r, depth)
      _ -> false
    end
  end

  defp ref_redex_positions(arena, term) do
    check_loose? = ref_has_loose_bvar?(arena, term, 0)
    {acc, _seen} = ref_positions(arena, term, check_loose?, [], MapSet.new())
    Enum.reverse(acc)
  end

  defp ref_positions(arena, term, check_loose?, acc, seen) do
    if MapSet.member?(seen, term) do
      {acc, seen}
    else
      seen = MapSet.put(seen, term)
      {tag, _flags, _ty, left, right} = Arena.get_node(arena, term)

      if tag == @tag_fvar do
        {acc, seen}
      else
        loose? = check_loose? and ref_has_loose_bvar?(arena, term, 0)
        acc = if loose?, do: acc, else: [term | acc]

        case tag do
          t when t in [@tag_app, @tag_eq, @tag_or] ->
            {acc, seen} = ref_positions(arena, left, loose?, acc, seen)
            ref_positions(arena, right, loose?, acc, seen)

          @tag_not ->
            ref_positions(arena, left, loose?, acc, seen)

          @tag_lam ->
            ref_positions(arena, right, true, acc, seen)

          _ ->
            {acc, seen}
        end
      end
    end
  end

  defp assert_equiv(arena, term) do
    for depth <- 0..4 do
      assert Arena.has_loose_bvar?(arena, term, depth) == ref_has_loose_bvar?(arena, term, depth),
             "has_loose_bvar? mismatch for term #{term} at depth #{depth}"
    end

    assert Demodulator.redex_positions(arena, term) == ref_redex_positions(arena, term),
           "redex_positions mismatch for term #{term}"
  end

  test "exact equivalence on ordinary, higher-order, nested lambda, Church numeral, and forall terms" do
    arena = Arena.new()
    {arena, ty_ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, ty_iii} = Arena.intern_type(arena, {:arrow, :i, ty_ii})
    {arena, ty_io} = Arena.intern_type(arena, {:arrow, :i, :o})
    {arena, ty_iio} = Arena.intern_type(arena, {:arrow, :i, ty_io})
    {arena, ty_church} = Arena.intern_type(arena, {:arrow, ty_ii, ty_ii})

    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, b} = Arena.mk_const(arena, "b", :i)
    {arena, f} = Arena.mk_const(arena, "f", ty_ii)
    {arena, g} = Arena.mk_const(arena, "g", ty_iii)
    {arena, p} = Arena.mk_const(arena, "p", ty_io)
    {arena, q} = Arena.mk_const(arena, "q", ty_iio)
    {arena, x} = Arena.mk_fvar(arena, 1, :i)
    {arena, bv0} = Arena.mk_bvar(arena, 0, :i)
    {arena, bv1} = Arena.mk_bvar(arena, 1, :i)
    {arena, bv0_f} = Arena.mk_bvar(arena, 0, ty_ii)
    {arena, bv1_f} = Arena.mk_bvar(arena, 1, ty_ii)

    # 1. Ordinary FO terms: app, eq, not, or, fvar
    {arena, fa} = Arena.mk_app(arena, f, a)
    {arena, fx} = Arena.mk_app(arena, f, x)
    {arena, eq_fa_fx} = Arena.mk_eq(arena, fa, fx)
    {arena, not_eq} = Arena.mk_not(arena, eq_fa_fx)
    {arena, pa} = Arena.mk_app(arena, p, a)
    {arena, disj} = Arena.mk_or(arena, not_eq, pa)

    # 2. Church numerals: 0 = ^F.^X. X, 2 = ^F.^X. F @ (F @ X)
    {arena, c0_inner} = Arena.mk_lam(arena, :i, bv0)
    {arena, c0} = Arena.mk_lam(arena, ty_ii, c0_inner)

    {arena, f_x} = Arena.mk_app(arena, bv1_f, bv0)
    {arena, f_f_x} = Arena.mk_app(arena, bv1_f, f_x)
    {arena, c2_inner} = Arena.mk_lam(arena, :i, f_f_x)
    {arena, c2} = Arena.mk_lam(arena, ty_ii, c2_inner)
    {arena, c2_f} = Arena.mk_app(arena, c2, f)
    {arena, c2_f_a} = Arena.mk_app(arena, c2_f, a)

    # 3. Constant lambda (no bvars in body) and nested lambdas
    {arena, const_lam} = Arena.mk_lam(arena, :i, fa)
    {arena, g_bv1} = Arena.mk_app(arena, g, bv1)
    {arena, g_bv1_bv0} = Arena.mk_app(arena, g_bv1, bv0)
    {arena, open_inner_lam} = Arena.mk_lam(arena, :i, g_bv1_bv0)
    {arena, nested_lam} = Arena.mk_lam(arena, :i, open_inner_lam)

    # Closed inner lambda inside outer lambda, with shared subterm outside lambda
    {arena, f_bv0} = Arena.mk_app(arena, f, bv0)
    {arena, closed_lam} = Arena.mk_lam(arena, :i, f_bv0)
    {arena, apply_closed} = Arena.mk_app(arena, closed_lam, bv0)
    {arena, outer_with_closed} = Arena.mk_lam(arena, :i, apply_closed)
    {arena, shared_both} = Arena.mk_eq(arena, outer_with_closed, closed_lam)
    {arena, shared_both_rev} = Arena.mk_eq(arena, closed_lam, outer_with_closed)

    # 4. Forall inside lam: closed forall vs capturing forall
    {arena, p_bv0} = Arena.mk_app(arena, p, bv0)
    {arena, closed_forall} = Arena.mk_forall(arena, :i, p_bv0)
    {arena, lam_closed_forall} = Arena.mk_lam(arena, :i, closed_forall)

    {arena, q_bv1} = Arena.mk_app(arena, q, bv1)
    {arena, q_bv1_bv0} = Arena.mk_app(arena, q_bv1, bv0)
    {arena, open_forall} = Arena.mk_forall(arena, :i, q_bv1_bv0)
    {arena, lam_open_forall} = Arena.mk_lam(arena, :i, open_forall)

    # Verify forall doesn't descend into body, and open_forall is excluded while closed_forall is kept
    assert closed_forall in Demodulator.redex_positions(arena, lam_closed_forall)
    refute p in Demodulator.redex_positions(arena, lam_closed_forall)
    refute open_forall in Demodulator.redex_positions(arena, lam_open_forall)
    refute q in Demodulator.redex_positions(arena, lam_open_forall)

    # 5. Lam inside app with eq/not/or
    {arena, h_ty} = Arena.intern_type(arena, {:arrow, ty_church, :o})
    {arena, h} = Arena.mk_const(arena, "h", h_ty)
    {arena, h_c2} = Arena.mk_app(arena, h, c2)
    {arena, h_c0} = Arena.mk_app(arena, h, c0)
    {arena, complex} = Arena.mk_or(arena, h_c2, h_c0)

    # 6. Terms with loose bvars at the root
    {arena, loose_app} = Arena.mk_app(arena, f, bv1)
    {arena, loose_eq} = Arena.mk_eq(arena, fa, bv0)
    {arena, loose_not} = Arena.mk_not(arena, loose_eq)
    {arena, loose_or} = Arena.mk_or(arena, loose_not, pa)
    {arena, loose_lam} = Arena.mk_lam(arena, :i, bv1)
    {arena, loose_lam_app} = Arena.mk_app(arena, g, bv0)
    {arena, loose_lam2} = Arena.mk_lam(arena, :i, loose_lam_app)
    {arena, b_app} = Arena.mk_app(arena, f, b)
    {arena, loose_shared} = Arena.mk_eq(arena, loose_app, b_app)

    terms = [
      a,
      x,
      bv0,
      bv1,
      bv0_f,
      fa,
      fx,
      eq_fa_fx,
      not_eq,
      disj,
      c0_inner,
      c0,
      c2_inner,
      c2,
      c2_f,
      c2_f_a,
      const_lam,
      open_inner_lam,
      nested_lam,
      closed_lam,
      outer_with_closed,
      shared_both,
      shared_both_rev,
      closed_forall,
      lam_closed_forall,
      open_forall,
      lam_open_forall,
      h_c2,
      complex,
      loose_app,
      loose_eq,
      loose_not,
      loose_or,
      loose_lam,
      loose_lam2,
      loose_shared
    ]

    for t <- terms do
      assert_equiv(arena, t)
    end
  end

  test "O(|DAG|) performance and correctness on exponentially shared lambda DAGs" do
    arena = Arena.new()
    {arena, ty_ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, ty_iii} = Arena.intern_type(arena, {:arrow, :i, ty_ii})

    {arena, combine} = Arena.mk_const(arena, "combine", ty_iii)
    {arena, f} = Arena.mk_const(arena, "f", ty_ii)
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, bv0} = Arena.mk_bvar(arena, 0, :i)

    # Closed leaf containing a bvar so @flag_has_bvar is set throughout the DAG:
    # d_0 = (^ [X:i]: f @ X) @ a
    {arena, f_bv0} = Arena.mk_app(arena, f, bv0)
    {arena, id_f} = Arena.mk_lam(arena, :i, f_bv0)
    {arena, d0} = Arena.mk_app(arena, id_f, a)

    # Build a 40-level diamond DAG: d_{k+1} = combine @ d_k @ d_k (2^40 tree paths!)
    {arena, dag_closed} =
      Enum.reduce(1..40, {arena, d0}, fn _, {ar, cur} ->
        {ar, c1} = Arena.mk_app(ar, combine, cur)
        Arena.mk_app(ar, c1, cur)
      end)

    refute Arena.has_loose_bvar?(arena, dag_closed, 0)
    positions = Demodulator.redex_positions(arena, dag_closed)
    assert dag_closed in positions
    assert id_f in positions
    assert f in positions
    assert a in positions
    refute f_bv0 in positions
    refute bv0 in positions
    assert length(positions) == length(Enum.uniq(positions))

    # Build a 40-level diamond DAG with alternating lambdas to test depth-varying sharing:
    # e_0 = (^ [X:i]: f @ X)
    # e_{k+1} = app(combine_lam, (^ [Y:i]: e_k), e_k)
    {arena, ty_e} = Arena.intern_type(arena, {:arrow, :i, ty_ii})
    {arena, wrap} = Arena.mk_const(arena, "wrap", {:arrow, ty_e, {:arrow, ty_ii, ty_ii}})

    {arena, dag_nested} =
      Enum.reduce(1..40, {arena, id_f}, fn _, {ar, cur} ->
        {ar, lam_cur} = Arena.mk_lam(ar, :i, cur)
        {ar, w1} = Arena.mk_app(ar, wrap, lam_cur)
        Arena.mk_app(ar, w1, cur)
      end)

    refute Arena.has_loose_bvar?(arena, dag_nested, 0)
    nested_positions = Demodulator.redex_positions(arena, dag_nested)
    assert dag_nested in nested_positions
    assert id_f in nested_positions
    assert f in nested_positions
    refute f_bv0 in nested_positions
    refute bv0 in nested_positions

    # Build a 40-level diamond DAG under a lambda where the leaf has a loose bvar (BVar(0)):
    # Every binary node has loose bvar 0, so only the enclosing lambda and constants are redexes.
    {arena, f_bv0_root} = Arena.mk_app(arena, f, bv0)

    {arena, dag_loose_body} =
      Enum.reduce(1..40, {arena, f_bv0_root}, fn _, {ar, cur} ->
        {ar, c1} = Arena.mk_app(ar, combine, cur)
        Arena.mk_app(ar, c1, cur)
      end)

    assert Arena.has_loose_bvar?(arena, dag_loose_body, 0)
    refute Arena.has_loose_bvar?(arena, dag_loose_body, 1)

    {arena, dag_loose_lam} = Arena.mk_lam(arena, :i, dag_loose_body)
    refute Arena.has_loose_bvar?(arena, dag_loose_lam, 0)

    lam_positions = Demodulator.redex_positions(arena, dag_loose_lam)
    assert lam_positions == [dag_loose_lam, combine, f]
  end

  test "5-bit loose_depth flags handle boundary and saturated de Bruijn indices (>= 30)" do
    arena = Arena.new()
    {arena, f} = Arena.mk_const(arena, "f", {:arrow, :i, :i})
    {arena, bv29} = Arena.mk_bvar(arena, 29, :i)
    {arena, bv30} = Arena.mk_bvar(arena, 30, :i)
    {arena, bv35} = Arena.mk_bvar(arena, 35, :i)

    # Exact boundary (index 29 -> loose_depth = 30)
    assert Arena.has_loose_bvar?(arena, bv29, 29)
    refute Arena.has_loose_bvar?(arena, bv29, 30)
    assert Arena.occurs_bvar?(arena, bv29, 29)
    refute Arena.occurs_bvar?(arena, bv29, 30)

    # Saturated indices (>= 30 -> loose_depth = 31 -> exact DAG fallback)
    for {bv, idx} <- [{bv30, 30}, {bv35, 35}] do
      {ar, app} = Arena.mk_app(arena, f, bv)
      {ar, lam} = Arena.mk_lam(ar, :i, app)

      assert Arena.has_loose_bvar?(ar, app, idx)
      refute Arena.has_loose_bvar?(ar, app, idx + 1)
      assert Arena.has_loose_bvar?(ar, lam, idx - 1)
      refute Arena.has_loose_bvar?(ar, lam, idx)

      assert Arena.occurs_bvar?(ar, lam, idx - 1)
      refute Arena.occurs_bvar?(ar, lam, idx)

      # Wrap in `idx + 1` lambdas -> completely closed even though saturated flag sticks.
      {ar, closed} = Enum.reduce(0..idx, {ar, app}, fn _, {a, cur} -> Arena.mk_lam(a, :i, cur) end)
      refute Arena.has_loose_bvar?(ar, closed, 0)
      assert closed in Demodulator.redex_positions(ar, closed)
      assert {_, ^closed} = Arena.shift(ar, closed, 1, 0)
    end
  end
end
