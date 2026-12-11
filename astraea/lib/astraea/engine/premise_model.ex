defmodule Astraea.Engine.PremiseModel do
  @moduledoc """
  Learned premise selection, the Meso-tier `Score` head of
  `Notes/nx_proof_guidance_plan.md`: which axioms of a large problem to keep.

  Every axiom gets a feature vector (`features/4`): its size, how many of its
  symbols occur in the conjecture, how rare its rarest symbol is in the problem,
  the SInE layer that triggers it (`Astraea.Clausifier`'s filter, depth 1-3 or
  never), its role and position, and hashed counts of its symbol names and of
  the names it shares with the conjecture. The model itself is the MLP of
  `Astraea.Engine.ClauseModel` (same `logit/2`, `train/2`, file format), trained
  on the unsat cores of E and Vampire proofs: label 1 when the external proof
  used the axiom.
  """

  # The training script loads this file without the rest of Astraea.
  @compile {:no_warn_undefined, Astraea.Arena}

  alias Astraea.Arena
  alias Astraea.Engine.ClauseModel

  @dense 16
  @buckets 64
  @num_features @dense + 2 * @buckets

  @doc "Number of features per axiom."
  def num_features, do: @num_features

  @doc "Indices of the hashed (unstandardized) features, for `ClauseModel.train/2`."
  def raw_range, do: @dense..(@num_features - 1)

  @doc """
  Problem-level context of `features/4`: the conjecture symbols `conj_syms`, the
  number of axioms containing each symbol `df`, the SInE trigger `depths` by axiom
  name, and the number of axioms `n`.
  """
  @type context :: %{
          conj_syms: MapSet.t(),
          df: %{non_neg_integer() => pos_integer()},
          depths: %{String.t() => 1..3},
          n: non_neg_integer()
        }

  @spec features(Arena.t(), {String.t(), String.t(), non_neg_integer()}, MapSet.t(), context()) ::
          [float()]
  def features(arena, {name, role, term_id}, syms, ctx) do
    {size, _vars} = Arena.term_weight_and_vars(arena, term_id)
    shared = MapSet.intersection(syms, ctx.conj_syms)
    n_syms = MapSet.size(syms)
    n_shared = MapSet.size(shared)
    freqs = Enum.map(syms, &Map.get(ctx.df, &1, 1))
    depth = Map.get(ctx.depths, name)

    dense = [
      ln(size),
      ln(n_syms),
      if(n_syms == 0, do: 0.0, else: n_shared / n_syms),
      if(MapSet.size(ctx.conj_syms) == 0, do: 0.0, else: n_shared / MapSet.size(ctx.conj_syms)),
      ln(n_syms - n_shared),
      ln(n_shared),
      ln(Enum.min(freqs, fn -> 0 end)),
      ln(if(freqs == [], do: 0, else: Enum.sum(freqs) / length(freqs))),
      ln(ctx.n),
      flag(depth == 1),
      flag(depth == 2),
      flag(depth == 3),
      flag(depth == nil),
      flag(role == "definition"),
      flag(role in ["hypothesis", "assumption"]),
      flag(n_syms <= 3)
    ]

    dense ++ hashed(arena, syms) ++ hashed(arena, shared)
  end

  defp hashed(arena, syms) do
    counts =
      Enum.reduce(syms, %{}, fn s, acc ->
        name = Map.get(arena.symbol_names, s, "")
        Map.update(acc, :erlang.phash2(name, @buckets), 1, &(&1 + 1))
      end)

    for i <- 0..(@buckets - 1), do: ln(Map.get(counts, i, 0))
  end

  @doc "The model named by `ASTRAEA_PREMISE_MODEL`, loaded once per VM, or `nil`."
  @spec from_env() :: ClauseModel.t() | nil
  def from_env do
    case System.get_env("ASTRAEA_PREMISE_MODEL") do
      path when path in [nil, ""] -> nil
      path -> ClauseModel.cached(path)
    end
  end

  @doc "The axioms of `scored` (`{axiom, features}` pairs) by decreasing logit."
  @spec rank(ClauseModel.t(), [{term, [float()]}]) :: [term]
  def rank(model, scored) do
    scored
    |> Enum.sort_by(fn {_ax, feats} -> -ClauseModel.logit(model, feats) end)
    |> Enum.map(&elem(&1, 0))
  end

  defp flag(true), do: 1.0
  defp flag(false), do: 0.0

  defp ln(n), do: :math.log(1.0 + n)
end
