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

  alias Astraea.Arena
  alias Astraea.Calculus.Ordering
  alias Astraea.Engine.DiscriminationTree

  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8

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
  @spec find_redex(Arena.t(), DiscriminationTree.t(), map(), MapSet.t()) ::
          {:ok, Arena.t(), map(), MapSet.t()} | {:none, Arena.t(), MapSet.t()}
  def find_redex(%Arena{} = arena, index, item, dead) do
    Enum.reduce_while(item.lits, {:none, arena, dead}, fn {_pol, atom} = lit, {:none, ar, dead} ->
      ar
      |> redex_positions(atom)
      |> Enum.reduce_while({:none, ar, dead}, fn sub, {:none, ar, dead} = acc ->
        if MapSet.member?(dead, sub) do
          {:cont, acc}
        else
          case rewrite_at(ar, index, item, lit, sub) do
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
  defp rewrite_at(arena, index, item, lit, sub) do
    index
    |> DiscriminationTree.lookup(arena, :rule, sub)
    |> Enum.reduce_while({:none, arena, :dead}, fn rule, {:none, ar, status} ->
      is_bool_rule = Map.get(rule, :kind) in [:pos_bool, :neg_bool]
      ord = Map.get(rule, :ordering, :kbo)

      with {:clause, true} <- {:clause, rule.id != item.id},
           {:clause, true} <- {:clause, guards_within?(rule.item, item)},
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
  def redex_positions(%Arena{} = arena, term) do
    arena |> positions(term, []) |> Enum.reverse() |> Enum.uniq()
  end

  defp positions(arena, term, acc) do
    {tag, _flags, _ty, left, right} = Arena.get_node(arena, term)

    acc =
      if tag != @tag_fvar and not Arena.has_loose_bvar?(arena, term, 0),
        do: [term | acc],
        else: acc

    case tag do
      t when t in [@tag_app, @tag_eq, @tag_or] ->
        positions(arena, right, positions(arena, left, acc))

      @tag_not ->
        positions(arena, left, acc)

      @tag_lam ->
        positions(arena, right, acc)

      _ ->
        acc
    end
  end

  @doc """
  Whether no variable bound by `subst` occurs in its range. `Arena.subst_fvar/3`
  (and so the kernel's `:subst`) applies a substitution triangularly, which agrees
  with the simultaneous substitution a matcher computes exactly in this case.
  """
  @spec idempotent?(Arena.t(), Arena.subst()) :: boolean()
  def idempotent?(%Arena{} = arena, subst) do
    Enum.all?(subst, fn {_var, term} ->
      arena |> Arena.free_vars(term) |> Enum.all?(fn {id, _ty} -> not is_map_key(subst, id) end)
    end)
  end

  defp var?(arena, term), do: match?({@tag_fvar, _, _, _, _}, Arena.get_node(arena, term))
end
