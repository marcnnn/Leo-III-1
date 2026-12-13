defmodule Astraea.Relevance.Baselines do
  @moduledoc """
  Non-learned premise rankings for the relevance experiments, replayed from the
  per-axiom data of `scripts/astraea_relevance_data.exs` and
  `scripts/astraea_bootstrap_prepare.exs`. Offline only.

  An axiom is a map with `:premise` (the `Astraea.Engine.PremiseModel`
  features) and `:syms` (its constant names). Rankings are lists of indices
  into the axiom list, best first.
  """

  @doc """
  SInE layer of an axiom from its PremiseModel features: 1-3 when the default
  SInE filter triggers it at that depth, 4 when it never does.
  """
  @spec sine_layer(map()) :: 1..4
  def sine_layer(%{premise: f}) do
    cond do
      Enum.at(f, 9) == 1.0 -> 1
      Enum.at(f, 10) == 1.0 -> 2
      Enum.at(f, 11) == 1.0 -> 3
      true -> 4
    end
  end

  @doc "SInE replay: by trigger layer, then lightest first (feature 0 is the log size)."
  @spec sine_rank([map()]) :: [non_neg_integer()]
  def sine_rank(axioms) do
    axioms
    |> Enum.with_index()
    |> Enum.sort_by(fn {a, _} -> {sine_layer(a), hd(a.premise)} end)
    |> Enum.map(&elem(&1, 1))
  end

  @doc """
  MePo (Meng and Paulson, J. Applied Logic 7(1), 2009) replayed on symbol sets:
  pass mark 0.6, decay 2.4, symbol weight 1 + 2 / log(freq + 1). Axioms that
  never pass come last, by their final relevance.
  """
  @spec mepo_rank([map()], MapSet.t()) :: [non_neg_integer()]
  def mepo_rank(axioms, conj_syms) do
    axs = Enum.with_index(axioms)

    df =
      Enum.reduce(axs, %{}, fn {a, _}, acc ->
        Enum.reduce(a.syms, acc, &Map.update(&2, &1, 1, fn c -> c + 1 end))
      end)

    mepo_loop(axs, conj_syms, 0.6, df, [])
  end

  defp mepo_loop(rest, rel, pass, df, acc) do
    scored = Enum.map(rest, fn {a, i} -> {relevance(a, rel, df), a, i} end)
    {hit, miss} = Enum.split_with(scored, fn {s, _, _} -> s >= pass end)

    if hit == [] do
      acc ++ (miss |> Enum.sort_by(fn {s, _, _} -> -s end) |> Enum.map(&elem(&1, 2)))
    else
      hit = Enum.sort_by(hit, fn {s, _, _} -> -s end)
      rel = Enum.reduce(hit, rel, fn {_, a, _}, rel -> MapSet.union(rel, a.syms) end)

      mepo_loop(
        Enum.map(miss, fn {_, a, i} -> {a, i} end),
        rel,
        pass + (1.0 - pass) / 2.4,
        df,
        acc ++ Enum.map(hit, &elem(&1, 2))
      )
    end
  end

  defp relevance(a, rel, df) do
    {m, n} =
      Enum.reduce(a.syms, {0.0, 0}, fn s, {m, n} ->
        if MapSet.member?(rel, s),
          do: {m + 1.0 + 2.0 / :math.log(Map.get(df, s, 1) + 1.0), n},
          else: {m, n + 1}
      end)

    if m == 0.0, do: 0.0, else: m / (m + n)
  end
end
