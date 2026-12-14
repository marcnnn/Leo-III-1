defmodule Astraea.Calculus.Disagreement do
  @moduledoc """
  Resolution up to extensionality (E `ext_sup`, Leo-III's unification constraints).

          C | p(s)     D | ~p(t)
    ─────────────────────────────────   s, t of function or Boolean type
            C | D | s != t

  `pairs/4` decomposes two atoms with the same rigid head, or two equations side by
  side (`f(a) = g(b)` against `f(b) = g(a)`), into the disagreement pairs
  `{s, t}`. It fails if a pair has base type (a real clash), contains a bare free
  variable (pre-unification covers it) or a loose bound variable, or if there are
  more than `max` pairs. With `flex: true` a pair with an applied variable on one side
  is kept as a constraint at any type (delayed unification, Bhayat et al. 2023): the
  conclusion `C | D | F a != g b` leaves the higher-order unification to later
  equality resolution instead of the bounded pre-unification at this step. The prover derives the conclusion from existing kernel
  steps: `{:refl}` and `{:cnf, {:bool_eq, :left}}` give `~(s = t) | s = t`,
  `:paramod` turns `p(s)` into `p(t)`, and `:resolve` removes it.
  """

  alias Astraea.Arena
  alias Astraea.Calculus.Terms

  # Local, inlined node access: one remote call less per node on the hottest
  # traversals (Erlang inlines only within a module).
  @compile {:inline, node: 2}
  defp node(%Arena{native: nil, nodes: nodes}, id), do: Map.fetch!(nodes, id)
  defp node(%Arena{native: ref}, id), do: Astraea.Native.nif_arena_get_node(ref, id)

  @tag_eq 6

  @spec pairs(Arena.t(), Arena.term_id(), Arena.term_id(), pos_integer(), keyword()) ::
          {:ok, [{Arena.term_id(), Arena.term_id()}]} | :error
  def pairs(%Arena{} = arena, a1, a2, max, opts \\ []) do
    # Flex pairs only when no decomposition without them exists, so that the
    # extensional constraints keep the orientation they get without `:flex`.
    with :error <- decompose_atoms(arena, a1, a2, max, false),
         true <- Keyword.get(opts, :flex, false) do
      decompose_atoms(arena, a1, a2, max, true)
    else
      false -> :error
      ok -> ok
    end
  end

  defp decompose_atoms(arena, a1, a2, max, flex?) do
    case {node(arena, a1), node(arena, a2)} do
      _ when a1 == a2 ->
        :error

      {{@tag_eq, _, ty, l1, r1}, {@tag_eq, _, ty, l2, r2}} ->
        # Equations decompose side by side, in either orientation.
        [[{l1, l2}, {r1, r2}], [{l1, r2}, {r1, l2}]]
        |> Enum.map(fn sides ->
          decompose(arena, Enum.map(sides, fn {s, t} -> {{s, 0}, {t, 0}} end), [], flex?)
        end)
        |> Enum.find_value(:error, fn
          {:ok, pairs} when pairs != [] and length(pairs) <= max -> {:ok, Enum.reverse(pairs)}
          _ -> nil
        end)

      _ ->
        app_pairs(arena, a1, a2, max, flex?)
    end
  end

  defp app_pairs(arena, a1, a2, max, flex?) do
    with false <- eq?(arena, a1) or eq?(arena, a2),
         {:rigid, {:sym, h}, args1} <- Terms.view(arena, a1),
         {:rigid, {:sym, ^h}, args2} <- Terms.view(arena, a2),
         true <- length(args1) == length(args2),
         {:ok, pairs} <- decompose(arena, Enum.zip(args1, args2), [], flex?),
         true <- pairs != [] and length(pairs) <= max do
      {:ok, Enum.reverse(pairs)}
    else
      _ -> :error
    end
  end

  defp decompose(_arena, [], acc, _flex?), do: {:ok, acc}

  defp decompose(arena, [{{s, 0}, {t, 0}} | rest], acc, flex?) when s == t,
    do: decompose(arena, rest, acc, flex?)

  defp decompose(arena, [{{s, 0}, {t, 0}} | rest], acc, flex?) do
    case {Terms.view(arena, s), Terms.view(arena, t)} do
      {{:rigid, {:sym, h}, sargs}, {:rigid, {:sym, h}, targs}}
      when length(sargs) == length(targs) ->
        decompose(arena, Enum.zip(sargs, targs) ++ rest, acc, flex?)

      _ ->
        if (constraint?(arena, s) and constraint?(arena, t)) or
             (flex? and flex_constraint?(arena, s, t)),
           do: decompose(arena, rest, [{s, t} | acc], flex?),
           else: :error
    end
  end

  defp constraint?(arena, term_id) do
    ty = Arena.type_of(arena, term_id)

    (ty == Arena.ty_o() or match?({:arrow, _, _}, Arena.type_def(arena, ty))) and
      not Terms.fvar?(arena, term_id) and
      not Arena.has_loose_bvar?(arena, term_id, 0)
  end

  # An applied variable against a closed-off term; bare variables stay with
  # pre-unification.
  defp flex_constraint?(arena, s, t) do
    (applied_var?(arena, s) or applied_var?(arena, t)) and
      not Terms.fvar?(arena, s) and not Terms.fvar?(arena, t) and
      not Arena.has_loose_bvar?(arena, s, 0) and not Arena.has_loose_bvar?(arena, t, 0)
  end

  defp applied_var?(arena, term_id),
    do: Terms.flex?(arena, term_id) and not Terms.fvar?(arena, term_id)

  defp eq?(arena, term_id), do: match?({@tag_eq, _, _, _, _}, node(arena, term_id))
end
