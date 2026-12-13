defmodule Astraea.Engine.Subsumption do
  @moduledoc """
  Clause subsumption (Leo-III `Subsumption.subsumes`): `c` subsumes `d` when one
  substitution `σ`, binding only variables of `c`, maps the literals of `c`
  injectively onto literals of `d` of the same polarity (multiset subsumption, so a
  clause never subsumes one with fewer literals). Matching is syntactic via
  `Astraea.Arena.match_pattern/4`, with both orientations of equations.

  `clause_fv/2` is the feature vector that prefilters candidates in
  `Astraea.Engine.FVIndex` (Schulz, "Simple and Efficient Clause Subsumption with
  Feature Vector Indexing"): literal counts, the symbol count, and rigid-symbol
  occurrences hashed into buckets per polarity. Every lane is monotone under
  instantiation and polarity-preserving literal inclusion, so `c` can only subsume
  `d` if `clause_fv(c) <= clause_fv(d)` lane-wise.
  """

  alias Astraea.Arena
  alias Astraea.Engine.FVIndex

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

  # Lanes: 0 literals, 1 negative literals, 2 symbols (non-variable nodes),
  # 4..9 positive and 10..15 negative rigid-symbol buckets.
  @buckets 6
  @max_lane 0xFFFF
  @zero_fv {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

  # Polarity-independent per-term feature vectors: {symbols, b0, b1, b2, b3, b4, b5}.
  # Precomputed leaf vectors avoid per-node tuple allocation.
  @vec_zero {0, 0, 0, 0, 0, 0, 0}
  @vec_sym_only {1, 0, 0, 0, 0, 0, 0}
  @rigid_vecs {
    {1, 1, 0, 0, 0, 0, 0},
    {1, 0, 1, 0, 0, 0, 0},
    {1, 0, 0, 1, 0, 0, 0},
    {1, 0, 0, 0, 1, 0, 0},
    {1, 0, 0, 0, 0, 1, 0},
    {1, 0, 0, 0, 0, 0, 1}
  }

  @compile {:inline, sat: 1, inc_sym: 1, double_vec_plus_one: 1, add_vecs_plus_one: 2}

  @doc "The subsumption feature vector of the clause `lits`."
  @spec clause_fv(Arena.t(), Enumerable.t()) :: FVIndex.fv()
  def clause_fv(%Arena{}, %MapSet{map: map}) when map_size(map) == 0, do: @zero_fv

  def clause_fv(%Arena{native: ref}, %MapSet{map: map}) when not is_nil(ref) do
    Astraea.Native.nif_arena_clause_fv(ref, :maps.keys(map))
  end

  def clause_fv(%Arena{} = arena, %MapSet{map: map}) do
    do_clause_fv_list(arena, :maps.keys(map))
  end

  def clause_fv(%Arena{native: ref}, lits) when is_list(lits) and not is_nil(ref) do
    if lits == [], do: @zero_fv, else: Astraea.Native.nif_arena_clause_fv(ref, lits)
  end

  def clause_fv(%Arena{} = arena, lits) when is_list(lits) do
    do_clause_fv_list(arena, lits)
  end

  def clause_fv(%Arena{native: ref}, lits) when not is_nil(ref) do
    case Enum.to_list(lits) do
      [] -> @zero_fv
      list -> Astraea.Native.nif_arena_clause_fv(ref, list)
    end
  end

  def clause_fv(%Arena{} = arena, lits) do
    do_clause_fv_list(arena, Enum.to_list(lits))
  end

  @doc """
  Query vector bounding every clause that contains an instance of `term`
  (for backward demodulation candidates): one literal, at least its symbols.
  """
  @spec term_query_fv(Arena.t(), Arena.term_id()) :: FVIndex.fv()
  def term_query_fv(%Arena{native: ref}, term) when not is_nil(ref) do
    symbols = Astraea.Native.nif_arena_count_symbols(ref, term)
    {1, 0, symbols, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  end

  def term_query_fv(%Arena{} = arena, term) do
    {symbols, _memo} = count_symbols(arena, term, %{})
    {1, 0, symbols, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  end

  @doc "The cached subsumption feature vector of a clause item."
  @spec subsumption_fv(map()) :: FVIndex.fv()
  def subsumption_fv(%{sfv: sfv}), do: sfv

  defp do_clause_fv_list(_arena, []), do: @zero_fv

  defp do_clause_fv_list(arena, [{:pos, atom}]) do
    {{s, b0, b1, b2, b3, b4, b5}, _memo} = term_fv(arena, atom, %{})
    {1, 0, s, 0, b0, b1, b2, b3, b4, b5, 0, 0, 0, 0, 0, 0}
  end

  defp do_clause_fv_list(arena, [{:neg, atom}]) do
    {{s, b0, b1, b2, b3, b4, b5}, _memo} = term_fv(arena, atom, %{})
    {1, 1, s, 0, 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5}
  end

  defp do_clause_fv_list(arena, lits) do
    do_clause_fv_acc(arena, lits, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, %{})
  end

  defp do_clause_fv_acc(
         _arena,
         [],
         lits,
         neg_lits,
         syms,
         p0,
         p1,
         p2,
         p3,
         p4,
         p5,
         n0,
         n1,
         n2,
         n3,
         n4,
         n5,
         _memo
       ) do
    {lits, neg_lits, syms, 0, p0, p1, p2, p3, p4, p5, n0, n1, n2, n3, n4, n5}
  end

  defp do_clause_fv_acc(
         arena,
         [{:pos, atom} | rest],
         lits,
         neg_lits,
         syms,
         p0,
         p1,
         p2,
         p3,
         p4,
         p5,
         n0,
         n1,
         n2,
         n3,
         n4,
         n5,
         memo
       ) do
    {{s, b0, b1, b2, b3, b4, b5}, memo} = term_fv(arena, atom, memo)

    do_clause_fv_acc(
      arena,
      rest,
      sat(lits + 1),
      neg_lits,
      sat(syms + s),
      sat(p0 + b0),
      sat(p1 + b1),
      sat(p2 + b2),
      sat(p3 + b3),
      sat(p4 + b4),
      sat(p5 + b5),
      n0,
      n1,
      n2,
      n3,
      n4,
      n5,
      memo
    )
  end

  defp do_clause_fv_acc(
         arena,
         [{pol, atom} | rest],
         lits,
         neg_lits,
         syms,
         p0,
         p1,
         p2,
         p3,
         p4,
         p5,
         n0,
         n1,
         n2,
         n3,
         n4,
         n5,
         memo
       ) do
    {{s, b0, b1, b2, b3, b4, b5}, memo} = term_fv(arena, atom, memo)
    neg_lits = if pol == :neg, do: sat(neg_lits + 1), else: neg_lits

    do_clause_fv_acc(
      arena,
      rest,
      sat(lits + 1),
      neg_lits,
      sat(syms + s),
      p0,
      p1,
      p2,
      p3,
      p4,
      p5,
      sat(n0 + b0),
      sat(n1 + b1),
      sat(n2 + b2),
      sat(n3 + b3),
      sat(n4 + b4),
      sat(n5 + b5),
      memo
    )
  end

  # O(|DAG|) per-term feature vector memoized across the whole clause.
  # Leaf nodes return precomputed tuples without polluting `memo`.
  defp term_fv(arena, term, memo) do
    case memo do
      %{^term => vec} ->
        {vec, memo}

      _ ->
        case Arena.get_node(arena, term) do
          {@tag_fvar, _, _, _, _} ->
            {@vec_zero, memo}

          {tag, _, _, left, _} when tag in [@tag_const, @tag_skolem, @tag_comb] ->
            {elem(@rigid_vecs, rem(left, @buckets)), memo}

          {tag, _, _, same, same} when tag in [@tag_app, @tag_eq, @tag_or] ->
            {vec, memo} = term_fv(arena, same, memo)
            vec = double_vec_plus_one(vec)
            {vec, Map.put(memo, term, vec)}

          {tag, _, _, left, right} when tag in [@tag_app, @tag_eq, @tag_or] ->
            {lvec, memo} = term_fv(arena, left, memo)
            {rvec, memo} = term_fv(arena, right, memo)
            vec = add_vecs_plus_one(lvec, rvec)
            {vec, Map.put(memo, term, vec)}

          {@tag_not, _, _, left, _} ->
            {vec, memo} = term_fv(arena, left, memo)
            vec = inc_sym(vec)
            {vec, Map.put(memo, term, vec)}

          {tag, _, _, _, right} when tag in [@tag_lam, @tag_forall] ->
            {vec, memo} = term_fv(arena, right, memo)
            vec = inc_sym(vec)
            {vec, Map.put(memo, term, vec)}

          _ ->
            {@vec_sym_only, memo}
        end
    end
  end

  defp count_symbols(arena, term, memo) do
    case memo do
      %{^term => n} ->
        {n, memo}

      _ ->
        case Arena.get_node(arena, term) do
          {@tag_fvar, _, _, _, _} ->
            {0, memo}

          {tag, _, _, same, same} when tag in [@tag_app, @tag_eq, @tag_or] ->
            {n, memo} = count_symbols(arena, same, memo)
            res = sat(n + n + 1)
            {res, Map.put(memo, term, res)}

          {tag, _, _, left, right} when tag in [@tag_app, @tag_eq, @tag_or] ->
            {ln, memo} = count_symbols(arena, left, memo)
            {rn, memo} = count_symbols(arena, right, memo)
            res = sat(ln + rn + 1)
            {res, Map.put(memo, term, res)}

          {@tag_not, _, _, left, _} ->
            {n, memo} = count_symbols(arena, left, memo)
            res = sat(n + 1)
            {res, Map.put(memo, term, res)}

          {tag, _, _, _, right} when tag in [@tag_lam, @tag_forall] ->
            {n, memo} = count_symbols(arena, right, memo)
            res = sat(n + 1)
            {res, Map.put(memo, term, res)}

          _ ->
            {1, memo}
        end
    end
  end

  defp sat(x) when x > @max_lane, do: @max_lane
  defp sat(x), do: x

  defp inc_sym({s, b0, b1, b2, b3, b4, b5}) do
    {sat(s + 1), b0, b1, b2, b3, b4, b5}
  end

  defp double_vec_plus_one({s, b0, b1, b2, b3, b4, b5}) do
    {
      sat(s + s + 1),
      sat(b0 + b0),
      sat(b1 + b1),
      sat(b2 + b2),
      sat(b3 + b3),
      sat(b4 + b4),
      sat(b5 + b5)
    }
  end

  defp add_vecs_plus_one(
         {ls, lb0, lb1, lb2, lb3, lb4, lb5},
         {rs, rb0, rb1, rb2, rb3, rb4, rb5}
       ) do
    {
      sat(ls + rs + 1),
      sat(lb0 + rb0),
      sat(lb1 + rb1),
      sat(lb2 + rb2),
      sat(lb3 + rb3),
      sat(lb4 + rb4),
      sat(lb5 + rb5)
    }
  end

  @doc """
  Whether clause item `c` subsumes clause item `d` (items carry `:lits`, optionally
  the cached `:lits_by_weight` of `Astraea.Prover`). `method` follows Leo-III's
  `--subsumption`: `:matching` (default, `ho-pattern`) matches the literals of `c`
  onto those of `d`, `:trivial` only accepts `c` whose literals all occur in `d`.
  """
  @spec subsumes?(Arena.t(), map(), map(), :matching | :trivial) :: boolean()
  def subsumes?(arena, c, d, method \\ :matching)

  def subsumes?(%Arena{}, c, d, :trivial),
    do: MapSet.size(c.lits) <= MapSet.size(d.lits) and MapSet.subset?(c.lits, d.lits)

  def subsumes?(%Arena{native: ref}, c, d, :matching) when not is_nil(ref) do
    c_size = MapSet.size(c.lits)

    c_size <= MapSet.size(d.lits) and
      (MapSet.subset?(c.lits, d.lits) or
         case c_size do
           0 ->
             true

           _ ->
             c_list =
               case c do
                 %{lits_by_weight: lits} -> lits
                 _ -> :maps.keys(c.lits.map)
               end

             Astraea.Native.nif_arena_subsumes(ref, c_list, :maps.keys(d.lits.map))
         end)
  end

  def subsumes?(%Arena{} = arena, c, d, :matching) do
    c_size = MapSet.size(c.lits)

    c_size <= MapSet.size(d.lits) and
      (MapSet.subset?(c.lits, d.lits) or
         case c_size do
           0 ->
             true

           1 ->
             [{pol, pat}] = MapSet.to_list(c.lits)

             Enum.any?(d.lits, fn {t_pol, t_atom} ->
               t_pol == pol and match_atom_any?(arena, pat, t_atom, %{})
             end)

           _ ->
             match_lits(arena, heaviest_first(arena, c), MapSet.to_list(d.lits), %{})
         end)
  end

  # Heavy literals first: they have the fewest matches. Clause items cache this order.
  defp heaviest_first(_arena, %{lits_by_weight: lits}), do: lits

  defp heaviest_first(arena, %{lits: lits}) do
    Enum.sort_by(lits, fn {_pol, atom} -> -elem(Arena.term_weight_and_vars(arena, atom), 0) end)
  end

  defp match_lits(_arena, [], _targets, _subst), do: true

  defp match_lits(arena, [{pol, atom}], targets, subst) do
    Enum.any?(targets, fn {t_pol, t_atom} ->
      t_pol == pol and match_atom_any?(arena, atom, t_atom, subst)
    end)
  end

  defp match_lits(arena, [{pol, atom} | rest], targets, subst) do
    Enum.any?(targets, fn {t_pol, t_atom} = target ->
      t_pol == pol and
        arena
        |> match_atom(atom, t_atom, subst)
        |> Enum.any?(&match_lits(arena, rest, List.delete(targets, target), &1))
    end)
  end

  defp match_atom_any?(arena, pat, target, subst) do
    case {Arena.get_node(arena, pat), Arena.get_node(arena, target)} do
      {{@tag_eq, _, _, l, r}, {@tag_eq, _, _, s, t}} ->
        match_pair?(arena, l, r, s, t, subst) or match_pair?(arena, l, r, t, s, subst)

      _ ->
        match?({:ok, _}, Arena.match_pattern(arena, pat, target, subst))
    end
  end

  defp match_pair?(arena, l, r, a, b, subst) do
    case Arena.match_pattern(arena, l, a, subst) do
      {:ok, s1} -> match?({:ok, _}, Arena.match_pattern(arena, r, b, s1))
      :error -> false
    end
  end

  @doc """
  All matchers of `pat` onto `target` extending `subst`; for two equations both
  orientations are tried, since either may be needed for the remaining literals.
  """
  @spec match_atom(Arena.t(), Arena.term_id(), Arena.term_id(), Arena.subst()) :: [Arena.subst()]
  def match_atom(%Arena{} = arena, pat, target, subst) do
    case {Arena.get_node(arena, pat), Arena.get_node(arena, target)} do
      {{@tag_eq, _, _, l, r}, {@tag_eq, _, _, s, t}} ->
        for {a, b} <- [{s, t}, {t, s}],
            {:ok, s1} <- [Arena.match_pattern(arena, l, a, subst)],
            {:ok, s2} <- [Arena.match_pattern(arena, r, b, s1)],
            uniq: true,
            do: s2

      _ ->
        case Arena.match_pattern(arena, pat, target, subst) do
          {:ok, s} -> [s]
          :error -> []
        end
    end
  end
end
