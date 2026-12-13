defmodule Astraea.Engine.Demodulator do
  @moduledoc """
  Demodulation (Leo-III `SimplificationControl.rewriteSimp` / `rewritable`): rewriting
  with positive unit equations `l = r` as rules `lσ -> rσ` wherever the instance is
  decreasing (`lσ > rσ`) in the term ordering, KBO unless `rules/3` gets
  `term_ordering: :cpo` (each rule keeps the ordering it was oriented with). Orientable equations give one rule; incomparable ones
  give both directions and act as ordered rewriting (this covers commutativity, the
  part of Leo-III's `acSimp` that is expressible without a new kernel rule).

  This module only finds redexes; the prover turns each one into the existing
  kernel steps (`:subst` on the unit, then `:paramod` on the target literal). As in
  `Astraea.ProofChecker.replace_subterm/4`, a step rewrites every occurrence of
  the redex in one literal, and never looks below a `forall`.

  Completeness side condition (Bachmair-Ganzinger, as in E): a whole side `s` of a
  positive equation `s = t` is only rewritten if the rule is strictly more general
  than `s` (the matcher is not a renaming) or `rσ < t`.
  """

  import Bitwise

  alias Astraea.Arena
  alias Astraea.Calculus.Ordering
  alias Astraea.Engine.DiscriminationTree

  @tag_bvar 2
  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8
  @tag_forall 9

  @flag_has_bvar 0x01
  # Must agree with `Astraea.Arena` (5-bit saturating loose_depth in flags bits 3..7).
  @loose_depth_cap 31

  @doc """
  The rules of a positive unit equation clause item: maps with the clause `:id`,
  the clause `:item`, its equation `:eq` and the directed `:lhs`/`:rhs`.
  """
  @spec rules(Arena.t(), map()) :: [map()]
  def rules(%Arena{} = arena, item, opts \\ []) do
    bool_rules? = Keyword.get(opts, :bool_rules, true)
    ord = Keyword.get(opts, :term_ordering, :kbo)

    case MapSet.to_list(item.lits) do
      [{:pos, eq}] ->
        case Arena.get_node(arena, eq) do
          {@tag_eq, _, _, l, r} ->
            directions =
              case Ordering.compare_terms(arena, l, r, ord) do
                :gt -> [{l, r}]
                :lt -> [{r, l}]
                :inc -> [{l, r}, {r, l}]
                :eq -> []
              end

            for {lhs, rhs} <- directions, not var?(arena, lhs) do
              %{id: item.id, item: item, eq: eq, lhs: lhs, rhs: rhs, kind: :eq, ordering: ord}
            end

          _ ->
            if bool_rules? and Arena.type_of(arena, eq) == Arena.ty_o() and not var?(arena, eq) and
                 not Arena.truth_const?(arena, eq, "$true") and
                 not Arena.truth_const?(arena, eq, "$false") do
              case Arena.lookup_const(arena, "$true", :o) do
                nil ->
                  []

                true_const ->
                  [%{id: item.id, item: item, eq: nil, lhs: eq, rhs: true_const, kind: :pos_bool}]
              end
            else
              []
            end
        end

      [{:neg, p}] ->
        case Arena.get_node(arena, p) do
          {@tag_eq, _, _, _, _} ->
            []

          _ ->
            if Arena.type_of(arena, p) == Arena.ty_o() and not var?(arena, p) and
                 not Arena.truth_const?(arena, p, "$true") and
                 not Arena.truth_const?(arena, p, "$false") do
              case Arena.lookup_const(arena, "$false", :o) do
                nil ->
                  []

                false_const ->
                  [%{id: item.id, item: item, eq: nil, lhs: p, rhs: false_const, kind: :neg_bool}]
              end
            else
              []
            end
        end

      _ ->
        []
    end
  end

  @spec add_rules(DiscriminationTree.t(), Arena.t(), [map()]) :: DiscriminationTree.t()
  def add_rules(index, %Arena{} = arena, rules) do
    Enum.reduce(rules, index, &DiscriminationTree.put(&2, arena, :rule, &1.lhs, &1))
  end

  @doc """
  The first redex of `item` for the rules in `index`:
  `{:ok, arena, %{rule:, subst:, lit:, from:, to:}}`, or `{:none, arena}`.
  """
  @spec find_redex(Arena.t(), DiscriminationTree.t(), map()) ::
          {:ok, Arena.t(), map()} | {:none, Arena.t()}
  def find_redex(%Arena{} = arena, index, item) do
    case find_redex(arena, index, item, MapSet.new()) do
      {:ok, arena, redex, _dead} -> {:ok, arena, redex}
      {:none, arena, _dead} -> {:none, arena}
    end
  end

  @doc """
  `find_redex/3` that skips the subterms in `dead` and returns `dead` extended by
  the subterms no rule of `index` rewrites, whatever clause they occur in (no
  match, or the instance is not smaller). Valid as long as no rule is added.
  """
  @spec find_redex(Arena.t(), DiscriminationTree.t(), map(), MapSet.t(), boolean()) ::
          {:ok, Arena.t(), map(), MapSet.t()} | {:none, Arena.t(), MapSet.t()}
  def find_redex(%Arena{} = arena, index, item, dead, allow_cross_guards? \\ false) do
    Enum.reduce_while(item.lits, {:none, arena, dead}, fn {_pol, atom} = lit, {:none, ar, dead} ->
      ar
      |> redex_positions(atom)
      |> Enum.reduce_while({:none, ar, dead}, fn sub, {:none, ar, dead} = acc ->
        if MapSet.member?(dead, sub) do
          {:cont, acc}
        else
          case rewrite_at(ar, index, item, lit, sub, allow_cross_guards?) do
            {:ok, ar, redex} -> {:halt, {:ok, ar, redex, dead}}
            {:none, ar, :dead} -> {:cont, {:none, ar, MapSet.put(dead, sub)}}
            {:none, ar, :live} -> {:cont, {:none, ar, dead}}
          end
        end
      end)
      |> case do
        {:ok, _, _, _} = found -> {:halt, found}
        none -> {:cont, none}
      end
    end)
  end

  # `{:none, arena, :dead}` when every candidate rule fails for a reason that does
  # not depend on the clause or literal (`find_redex/4`), else `:live`.
  defp rewrite_at(arena, index, item, lit, sub, allow_cross_guards?) do
    index
    |> DiscriminationTree.lookup(arena, :rule, sub)
    |> Enum.reduce_while({:none, arena, :dead}, fn rule, {:none, ar, status} ->
      is_bool_rule = Map.get(rule, :kind) in [:pos_bool, :neg_bool]
      ord = Map.get(rule, :ordering, :kbo)

      with {:clause, true} <- {:clause, rule.id != item.id},
           {:clause, true} <- {:clause, allow_cross_guards? or guards_within?(rule.item, item)},
           {:clause, true} <- {:clause, not is_bool_rule or sub != elem(lit, 1)},
           {:ok, subst} <- Arena.match_pattern(ar, rule.lhs, sub),
           true <- idempotent?(ar, subst),
           {ar, to} = Arena.subst_fvar(ar, rule.rhs, subst),
           true <- is_bool_rule or Ordering.compare_terms(ar, sub, to, ord) == :gt,
           {:clause, true} <-
             {:clause, is_bool_rule or side_condition?(ar, lit, sub, to, subst, ord)} do
        {:halt, {:ok, ar, %{rule: rule, subst: subst, lit: lit, from: sub, to: to}}}
      else
        {:clause, false} -> {:cont, {:none, ar, :live}}
        _ -> {:cont, {:none, ar, status}}
      end
    end)
  end

  # A rule may only rewrite a clause that holds under at least its AVATAR guards:
  # once the rule's guards are refuted, the rewritten clause would be lost.
  defp guards_within?(rule_item, item),
    do:
      MapSet.subset?(
        Map.get(rule_item, :guards, MapSet.new()),
        Map.get(item, :guards, MapSet.new())
      )

  defp side_condition?(arena, {:pos, atom}, sub, to, subst, ord) do
    case Arena.get_node(arena, atom) do
      {@tag_eq, _, _, s, t} when sub in [s, t] ->
        other = if sub == s, do: t, else: s
        not renaming?(arena, subst) or Ordering.compare_terms(arena, other, to, ord) == :gt

      _ ->
        true
    end
  end

  defp side_condition?(_arena, {:neg, _}, _sub, _to, _subst, _ord), do: true

  defp renaming?(arena, subst) do
    targets = Map.values(subst)
    Enum.all?(targets, &var?(arena, &1)) and length(Enum.uniq(targets)) == length(targets)
  end

  @doc """
  Subterms of `term` a rewrite step can replace: no variables, no loose bound
  variables, not below `forall` (outermost first).
  """
  @spec redex_positions(Arena.t(), Arena.term_id()) :: [Arena.term_id()]
  def redex_positions(%Arena{native: ref}, term) when not is_nil(ref) do
    Astraea.Native.nif_arena_redex_positions(ref, term)
  end

  def redex_positions(%Arena{nodes: nodes}, term) do
    {acc, _seen, _memo} = positions(nodes, term, true, [], %{}, %{})
    Enum.reverse(acc)
  end

  defp positions(nodes, term, check_loose?, acc, seen, memo) do
    if is_map_key(seen, term) do
      {acc, seen, memo}
    else
      seen = Map.put(seen, term, true)
      {tag, flags, _ty, left, right} = Map.fetch!(nodes, term)

      if tag == @tag_fvar do
        {acc, seen, memo}
      else
        has_bvar? = band(flags, @flag_has_bvar) != 0

        {loose?, memo} =
          if check_loose? and has_bvar? do
            ld = bsr(flags, 3)

            cond do
              ld == 0 ->
                {false, memo}

              ld < @loose_depth_cap ->
                {true, memo}

              true ->
                {max_idx, memo} = max_loose_bvar(nodes, term, memo)
                {max_idx >= 0, memo}
            end
          else
            {false, memo}
          end

        acc = if loose?, do: acc, else: [term | acc]

        case tag do
          t when t in [@tag_app, @tag_eq, @tag_or] ->
            {acc, seen, memo} = positions(nodes, left, loose?, acc, seen, memo)
            positions(nodes, right, loose?, acc, seen, memo)

          @tag_not ->
            positions(nodes, left, loose?, acc, seen, memo)

          @tag_lam ->
            positions(nodes, right, has_bvar?, acc, seen, memo)

          _ ->
            {acc, seen, memo}
        end
      end
    end
  end

  # Computes the maximum escaping de Bruijn index of `term_id` (`-1` if closed)
  # with a shared memo across the DAG so every node is visited at most once.
  defp max_loose_bvar(nodes, term_id, memo) do
    case memo do
      %{^term_id => m} ->
        {m, memo}

      _ ->
        {tag, flags, _ty, left, right} = Map.fetch!(nodes, term_id)

        if band(flags, @flag_has_bvar) == 0 do
          {-1, memo}
        else
          case tag do
            @tag_bvar ->
              {left, memo}

            @tag_not ->
              {m, memo} = max_loose_bvar(nodes, left, memo)
              {m, Map.put(memo, term_id, m)}

            t when t in [@tag_lam, @tag_forall] ->
              {r_max, memo} = max_loose_bvar(nodes, right, memo)
              m = if r_max > 0, do: r_max - 1, else: -1
              {m, Map.put(memo, term_id, m)}

            t when t in [@tag_app, @tag_eq, @tag_or] ->
              {l_max, memo} = max_loose_bvar(nodes, left, memo)

              {m, memo} =
                if left == right do
                  {l_max, memo}
                else
                  {r_max, memo} = max_loose_bvar(nodes, right, memo)
                  {if(l_max >= r_max, do: l_max, else: r_max), memo}
                end

              {m, Map.put(memo, term_id, m)}

            _ ->
              {-1, memo}
          end
        end
    end
  end

  @doc """
  Whether no variable bound by `subst` occurs in its range. `Arena.subst_fvar/3`
  (and so the kernel's `:subst`) applies a substitution triangularly, which agrees
  with the simultaneous substitution a matcher computes exactly in this case.
  """
  @spec idempotent?(Arena.t(), Arena.subst()) :: boolean()
  def idempotent?(%Arena{}, subst) when map_size(subst) == 0, do: true

  def idempotent?(%Arena{native: ref}, subst) when not is_nil(ref) do
    Astraea.Native.nif_arena_subst_idempotent(ref, subst)
  end

  def idempotent?(%Arena{} = arena, subst) do
    subst_size = map_size(subst)

    Enum.all?(subst, fn {_var, term} ->
      {_w, vars} = Arena.term_weight_and_vars(arena, term)
      disjoint_keys?(vars, subst, subst_size)
    end)
  end

  defp disjoint_keys?(vars, _subst, _subst_size) when map_size(vars) == 0, do: true

  defp disjoint_keys?(vars, subst, subst_size) do
    if map_size(vars) <= subst_size do
      not Enum.any?(vars, fn {id, _cnt} -> is_map_key(subst, id) end)
    else
      not Enum.any?(subst, fn {id, _term} -> is_map_key(vars, id) end)
    end
  end

  defp var?(arena, term), do: match?({@tag_fvar, _, _, _, _}, Arena.get_node(arena, term))
end
