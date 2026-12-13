defmodule Astraea.SubsumptionTest do
  use ExUnit.Case, async: true

  alias Astraea.Arena
  alias Astraea.Engine.Subsumption

  @tag_const 1
  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8
  @tag_forall 9
  @tag_skolem 10
  @tag_comb 11

  @buckets 6
  @pos_base 4
  @neg_base 10
  @max_lane 0xFFFF
  @zero_fv {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

  # Naive unfolded tree-walk reference (the original implementation)
  defp ref_clause_fv(arena, lits) do
    Enum.reduce(lits, @zero_fv, fn {pol, atom}, acc ->
      acc = ref_bump(acc, 0)
      acc = if pol == :neg, do: ref_bump(acc, 1), else: acc
      ref_walk(arena, atom, if(pol == :pos, do: @pos_base, else: @neg_base), acc)
    end)
  end

  defp ref_term_query_fv(arena, term) do
    symbols = min(ref_count_symbols(arena, term, 0), @max_lane)
    {1, 0, symbols, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  end

  defp ref_walk(arena, term, base, acc) do
    {tag, _flags, _ty, left, right} = Arena.get_node(arena, term)
    acc = if tag == @tag_fvar, do: acc, else: ref_bump(acc, 2)

    case tag do
      t when t in [@tag_const, @tag_skolem, @tag_comb] ->
        ref_bump(acc, base + rem(left, @buckets))

      t when t in [@tag_app, @tag_eq, @tag_or] ->
        ref_walk(arena, right, base, ref_walk(arena, left, base, acc))

      @tag_not ->
        ref_walk(arena, left, base, acc)

      t when t in [@tag_lam, @tag_forall] ->
        ref_walk(arena, right, base, acc)

      _ ->
        acc
    end
  end

  defp ref_count_symbols(arena, term, acc) do
    {tag, _flags, _ty, left, right} = Arena.get_node(arena, term)
    acc = if tag == @tag_fvar, do: acc, else: acc + 1

    case tag do
      t when t in [@tag_app, @tag_eq, @tag_or] ->
        ref_count_symbols(arena, right, ref_count_symbols(arena, left, acc))

      @tag_not ->
        ref_count_symbols(arena, left, acc)

      t when t in [@tag_lam, @tag_forall] ->
        ref_count_symbols(arena, right, acc)

      _ ->
        acc
    end
  end

  defp ref_bump(counts, lane) do
    val = elem(counts, lane)
    if val < @max_lane, do: put_elem(counts, lane, val + 1), else: counts
  end

  defp build_all_tags_fixture do
    arena = Arena.new()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, iii} = Arena.intern_type(arena, {:arrow, :i, ii})
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, :o})

    # Constants across all 6 hash buckets
    {arena, c0} = Arena.mk_const(arena, "c0", :i)
    {arena, c1} = Arena.mk_const(arena, "c1", :i)
    {arena, c2} = Arena.mk_const(arena, "c2", :i)
    {arena, c3} = Arena.mk_const(arena, "c3", :i)
    {arena, c4} = Arena.mk_const(arena, "c4", :i)
    {arena, c5} = Arena.mk_const(arena, "c5", :i)
    {arena, f} = Arena.mk_const(arena, "f", ii)
    {arena, g} = Arena.mk_const(arena, "g", iii)
    {arena, p} = Arena.mk_const(arena, "p", io)
    {arena, q} = Arena.mk_const(arena, "q", :o)

    # Free variables & bound variables
    {arena, x} = Arena.mk_fvar(arena, 1, :i)
    {arena, y} = Arena.mk_fvar(arena, 2, :o)
    {arena, b0} = Arena.mk_bvar(arena, 0, :i)

    # Combinators (all 5)
    {arena, comb_i} = Arena.mk_comb(arena, :i, ii)
    {arena, comb_k} = Arena.mk_comb(arena, :k, iii)
    {arena, comb_s} = Arena.mk_comb(arena, :s, ii)
    {arena, comb_b} = Arena.mk_comb(arena, :b, ii)
    {arena, comb_c} = Arena.mk_comb(arena, :c, ii)

    # Shared compound terms
    {arena, fa} = Arena.mk_app(arena, f, c0)
    {arena, g_shared} = Arena.mk_app(arena, g, fa)
    {arena, g_shared} = Arena.mk_app(arena, g_shared, fa)

    # Lambda & Forall with bvar
    {arena, p_b0} = Arena.mk_app(arena, p, b0)
    {arena, lam_term} = Arena.mk_lam(arena, :i, p_b0)
    {arena, all_term} = Arena.mk_forall(arena, :i, p_b0)

    # Skolem derived from quantified predicate
    {arena, sk} = Arena.mk_skolem(arena, lam_term, :i)

    # Combinator applications
    {arena, ic1} = Arena.mk_app(arena, comb_i, c1)
    {arena, kc2} = Arena.mk_app(arena, comb_k, c2)
    {arena, kc2_sk} = Arena.mk_app(arena, kc2, sk)
    {arena, sc3} = Arena.mk_app(arena, comb_s, c3)
    {arena, bc4} = Arena.mk_app(arena, comb_b, c4)
    {arena, cc5} = Arena.mk_app(arena, comb_c, c5)

    # Equations, Not, Or, including self-equal and shared subterms
    {arena, eq1} = Arena.mk_eq(arena, g_shared, kc2_sk)
    {arena, eq_same} = Arena.mk_eq(arena, ic1, ic1)
    {arena, eq_comb} = Arena.mk_eq(arena, sc3, bc4)
    {arena, eq_var} = Arena.mk_eq(arena, cc5, x)
    {arena, not_all} = Arena.mk_not(arena, all_term)
    {arena, or_term} = Arena.mk_or(arena, eq1, not_all)
    {arena, or_same} = Arena.mk_or(arena, or_term, or_term)
    {arena, p_x} = Arena.mk_app(arena, p, x)
    {arena, or_fvar} = Arena.mk_or(arena, y, q)
    {arena, lam_eq} = Arena.mk_eq(arena, lam_term, lam_term)

    atoms = [
      q,
      y,
      p_x,
      eq1,
      eq_same,
      eq_comb,
      eq_var,
      not_all,
      all_term,
      or_term,
      or_same,
      or_fvar,
      lam_eq
    ]

    {arena, atoms}
  end

  test "clause_fv and term_query_fv match naive tree-walk bit-for-bit across all node tags" do
    {arena, atoms} = build_all_tags_fixture()

    # Empty clause (list, MapSet, Stream)
    assert Subsumption.clause_fv(arena, []) == @zero_fv
    assert Subsumption.clause_fv(arena, MapSet.new()) == @zero_fv
    assert Subsumption.clause_fv(arena, Stream.map([], & &1)) == @zero_fv

    # Unit clauses (both polarities) and term_query_fv for every atom
    for atom <- atoms do
      assert Subsumption.term_query_fv(arena, atom) == ref_term_query_fv(arena, atom)

      for pol <- [:pos, :neg] do
        lits = [{pol, atom}]
        expected = ref_clause_fv(arena, lits)
        assert Subsumption.clause_fv(arena, lits) == expected
        assert Subsumption.clause_fv(arena, MapSet.new(lits)) == expected
        assert Subsumption.clause_fv(arena, Stream.map(lits, & &1)) == expected
      end
    end

    # Mixed multi-literal clause sharing identical compound subterms across
    # both positive and negative literals (exercises shared memo map across polarities)
    mixed =
      Enum.with_index(atoms)
      |> Enum.flat_map(fn {atom, idx} ->
        pol = if rem(idx, 2) == 0, do: :pos, else: :neg
        # Include the same atom under opposite polarity too to test cross-polarity sharing
        [{pol, atom}, {if(pol == :pos, do: :neg, else: :pos), atom}]
      end)

    expected_mixed = ref_clause_fv(arena, mixed)
    assert Subsumption.clause_fv(arena, mixed) == expected_mixed
    assert Subsumption.clause_fv(arena, MapSet.new(mixed)) == ref_clause_fv(arena, MapSet.new(mixed))
    assert Subsumption.clause_fv(arena, Stream.map(mixed, & &1)) == expected_mixed
  end

  test "exact boundary behavior around @max_lane (0xFFFF) on shared DAGs" do
    arena = Arena.new()
    {arena, c} = Arena.mk_const(arena, "c", :o)
    {_tag, _flags, _ty, sym_id, _r} = Arena.get_node(arena, c)
    bucket = rem(sym_id, @buckets)

    # Build t_k = or(t_{k-1}, t_{k-1}) for k = 0..17:
    # unfolded symbols = 2^(k+1) - 1, unfolded rigid `c` count = 2^k.
    {arena, levels} =
      Enum.reduce(1..17, {arena, %{0 => c}}, fn k, {ar, acc} ->
        prev = Map.fetch!(acc, k - 1)
        {ar, next} = Arena.mk_or(ar, prev, prev)
        {ar, Map.put(acc, k, next)}
      end)

    # k = 14: symbols = 32767, c_count = 16384 (neither saturated)
    fv14 = Subsumption.clause_fv(arena, [{:pos, levels[14]}])
    assert elem(fv14, 0) == 1
    assert elem(fv14, 1) == 0
    assert elem(fv14, 2) == 32_767
    assert elem(fv14, @pos_base + bucket) == 16_384
    assert Subsumption.term_query_fv(arena, levels[14]) == put_elem(@zero_fv, 0, 1) |> put_elem(2, 32_767)

    # k = 15: symbols = 65535 (exact @max_lane), c_count = 32768 (not saturated)
    fv15 = Subsumption.clause_fv(arena, [{:neg, levels[15]}])
    assert elem(fv15, 0) == 1
    assert elem(fv15, 1) == 1
    assert elem(fv15, 2) == @max_lane
    assert elem(fv15, @neg_base + bucket) == 32_768
    assert elem(Subsumption.term_query_fv(arena, levels[15]), 2) == @max_lane

    # k = 16: symbols = 131071 -> @max_lane, c_count = 65536 -> @max_lane
    fv16 = Subsumption.clause_fv(arena, [{:pos, levels[16]}])
    assert elem(fv16, 2) == @max_lane
    assert elem(fv16, @pos_base + bucket) == @max_lane
    assert elem(Subsumption.term_query_fv(arena, levels[16]), 2) == @max_lane
  end

  test "deeply shared 25-level DAG completes in <5ms with exact saturation" do
    arena = Arena.new()
    {arena, ii} = Arena.intern_type(arena, {:arrow, :i, :i})
    {arena, iii} = Arena.intern_type(arena, {:arrow, :i, ii})
    {arena, io} = Arena.intern_type(arena, {:arrow, :i, :o})
    {arena, f} = Arena.mk_const(arena, "f", iii)
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, p} = Arena.mk_const(arena, "p", io)
    {arena, x_o} = Arena.mk_fvar(arena, 99, :o)

    {_, _, _, f_sym, _} = Arena.get_node(arena, f)
    {_, _, _, a_sym, _} = Arena.get_node(arena, a)
    {_, _, _, p_sym, _} = Arena.get_node(arena, p)

    # 25 levels of app(app(f, t), t) => >2^25 unfolded nodes, ~50 DAG nodes (left != right!)
    {arena, deep_app} =
      Enum.reduce(1..25, {arena, a}, fn _, {ar, t} ->
        {ar, ft} = Arena.mk_app(ar, f, t)
        Arena.mk_app(ar, ft, t)
      end)

    {arena, deep_atom} = Arena.mk_app(arena, p, deep_app)

    # Also 25 levels of or(t, t) starting from an fvar (left == right, 0 rigid symbols!)
    {arena, deep_fvar_or} =
      Enum.reduce(1..25, {arena, x_o}, fn _, {ar, t} ->
        Arena.mk_or(ar, t, t)
      end)

    lits = MapSet.new([{:pos, deep_atom}, {:neg, deep_atom}, {:pos, deep_fvar_or}])

    {us_clause, fv} = :timer.tc(fn -> Subsumption.clause_fv(arena, lits) end)
    {us_query, qfv} = :timer.tc(fn -> Subsumption.term_query_fv(arena, deep_atom) end)
    {us_query_fv, qfv_fvar} = :timer.tc(fn -> Subsumption.term_query_fv(arena, deep_fvar_or) end)

    assert us_clause < 5_000, "clause_fv took #{us_clause}us (expected <5000us)"
    assert us_query < 5_000, "term_query_fv took #{us_query}us (expected <5000us)"
    assert us_query_fv < 5_000, "term_query_fv (fvar) took #{us_query_fv}us (expected <5000us)"

    assert elem(fv, 0) == 3
    assert elem(fv, 1) == 1
    assert elem(fv, 2) == @max_lane
    assert elem(fv, 3) == 0
    assert elem(fv, @pos_base + rem(a_sym, @buckets)) == @max_lane
    assert elem(fv, @pos_base + rem(f_sym, @buckets)) == @max_lane
    assert elem(fv, @neg_base + rem(a_sym, @buckets)) == @max_lane
    assert elem(fv, @neg_base + rem(f_sym, @buckets)) == @max_lane

    # p occurs once in deep_atom; if p hashes to a distinct bucket from f and a, it is 1,
    # otherwise saturated to @max_lane.
    expected_p =
      if rem(p_sym, @buckets) in [rem(a_sym, @buckets), rem(f_sym, @buckets)],
        do: @max_lane,
        else: 1

    assert elem(fv, @pos_base + rem(p_sym, @buckets)) == expected_p
    assert elem(fv, @neg_base + rem(p_sym, @buckets)) == expected_p

    # term_query_fv saturates lane 2 cleanly at @max_lane
    assert qfv == {1, 0, @max_lane, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    assert qfv_fvar == {1, 0, @max_lane, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

    # fvar-only DAG has 0 in all rigid symbol buckets
    fvar_only_fv = Subsumption.clause_fv(arena, [{:pos, deep_fvar_or}])
    assert fvar_only_fv == {1, 0, @max_lane, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  end
end
