defmodule Astraea.Relevance.Features do
  @moduledoc """
  Sparse formula features for the neural relevance prototype
  (`Notes/neural_relevance_design.md`). Offline only: nothing in the prover
  calls this module.

  A formula is read as the set of distinct nodes of `Astraea.Arena`'s
  hash-consed DAG that it reaches, so the cost is linear in the DAG size and
  shared subterms count once (Church numerals with tree size 10^7 stay small).
  Every node yields two kinds of hashed features:

    * **anonymous** (`:anon`): the node's label with every symbol replaced by
      the shape of its type (arity, result `$o` or not, higher-order argument
      or not), together with each child's label and each grandchild's label.
      These are the ENIGMA Anonymous style vertical walks of length 2 and 3 and
      do not change when a library renames its constants.
    * **named** (`:name`): constant and base type names, and pairs of
      function head and argument names for applications. TPTP names carry
      little meaning, Lean and Isabelle names carry a lot; the encoder can use
      or ignore them.

  `features/3` returns `{anon, name}`, each a map from bucket to count.
  """

  # The training script loads this file without the rest of Astraea.
  @compile {:no_warn_undefined, Astraea.Arena}

  alias Astraea.Arena

  @tag_const 1
  @tag_bvar 2
  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8
  @tag_forall 9
  @tag_skolem 10
  @tag_comb 11

  @anon_buckets 512
  @name_buckets 512

  def anon_buckets, do: @anon_buckets
  def name_buckets, do: @name_buckets

  @type sparse :: %{non_neg_integer() => pos_integer()}

  @doc "Features of the formulas `term_ids` taken together (one bag)."
  @spec features(Arena.t(), [Arena.term_id()], map()) :: {sparse(), sparse()}
  def features(arena, term_ids, type_memo \\ %{}) do
    {nodes, _} = reach(arena, term_ids, MapSet.new(), [])

    Enum.reduce(nodes, {%{}, %{}}, fn id, {anon, name} ->
      node = Arena.get_node(arena, id)
      me = label(arena, node, type_memo)
      kids = children(node)

      anon = bump(anon, {:u, me}, @anon_buckets)

      anon =
        kids
        |> Enum.with_index()
        |> Enum.reduce(anon, fn {k, pos}, acc ->
          knode = Arena.get_node(arena, k)
          kl = label(arena, knode, type_memo)
          acc = bump(acc, {:p, me, pos, kl}, @anon_buckets)

          Enum.reduce(children(knode), acc, fn g, acc2 ->
            bump(
              acc2,
              {:t, me, pos, kl, label(arena, Arena.get_node(arena, g), type_memo)},
              @anon_buckets
            )
          end)
        end)

      {anon, named(arena, node, name)}
    end)
  end

  @doc "Constant symbol names of the formulas (for SInE / MePo replays)."
  @spec symbols(Arena.t(), [Arena.term_id()]) :: MapSet.t()
  def symbols(arena, term_ids) do
    {nodes, _} = reach(arena, term_ids, MapSet.new(), [])

    names =
      for id <- nodes,
          {@tag_const, _, _, sym, _} <- [Arena.get_node(arena, id)],
          into: MapSet.new(),
          do: Map.get(arena.symbol_names, sym, "")

    MapSet.difference(names, MapSet.new(["$true", "$false", ""]))
  end

  # Distinct reachable nodes, iterative.
  defp reach(_arena, [], seen, acc), do: {acc, seen}

  defp reach(arena, [id | rest], seen, acc) do
    if MapSet.member?(seen, id) do
      reach(arena, rest, seen, acc)
    else
      node = Arena.get_node(arena, id)
      reach(arena, children(node) ++ rest, MapSet.put(seen, id), [id | acc])
    end
  end

  defp children({tag, _f, _ty, l, r}) when tag in [@tag_app, @tag_eq, @tag_or], do: [l, r]
  defp children({@tag_not, _f, _ty, l, _r}), do: [l]
  defp children({tag, _f, _ty, _dom, body}) when tag in [@tag_lam, @tag_forall], do: [body]
  defp children(_), do: []

  defp label(arena, {tag, _f, ty, l, _r}, memo) do
    case tag do
      @tag_const -> {:c, shape(arena, ty, memo)}
      @tag_skolem -> {:k, shape(arena, ty, memo)}
      @tag_bvar -> {:v, shape(arena, ty, memo)}
      @tag_fvar -> {:v, shape(arena, ty, memo)}
      @tag_app -> {:a, shape(arena, ty, memo)}
      @tag_lam -> {:l, shape(arena, l, memo)}
      @tag_forall -> {:f, shape(arena, l, memo)}
      @tag_eq -> :eq
      @tag_not -> :not
      @tag_or -> :or
      @tag_comb -> {:comb, l}
      other -> {:x, other}
    end
  end

  # Type shape: arity, result is `$o`, some argument is functional.
  defp shape(arena, ty, memo) do
    case Map.fetch(memo, ty) do
      {:ok, s} -> s
      :error -> do_shape(arena, ty, 0, false)
    end
  end

  defp do_shape(arena, ty, arity, ho?) do
    case Arena.type_def(arena, ty) do
      {:arrow, dom, cod} ->
        dom_ho? = match?({:arrow, _, _}, Arena.type_def(arena, dom))
        do_shape(arena, cod, arity + 1, ho? or dom_ho?)

      :o ->
        {min(arity, 4), true, ho?}

      _ ->
        {min(arity, 4), false, ho?}
    end
  end

  defp named(arena, {@tag_const, _f, _ty, sym, _r}, acc),
    do: bump(acc, {:n, Map.get(arena.symbol_names, sym, "")}, @name_buckets)

  defp named(arena, {@tag_app, _f, _ty, l, r}, acc) do
    with {@tag_const, _, _, f, _} <- Arena.get_node(arena, l),
         {@tag_const, _, _, a, _} <- Arena.get_node(arena, r) do
      bump(
        acc,
        {:na, Map.get(arena.symbol_names, f), Map.get(arena.symbol_names, a)},
        @name_buckets
      )
    else
      _ -> acc
    end
  end

  defp named(_arena, _node, acc), do: acc

  defp bump(acc, key, buckets), do: Map.update(acc, :erlang.phash2(key, buckets), 1, &(&1 + 1))
end
