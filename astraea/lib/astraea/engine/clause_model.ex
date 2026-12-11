defmodule Astraea.Engine.ClauseModel do
  @moduledoc """
  Learned given-clause evaluation, the "System One" score head of
  `Notes/nx_proof_guidance_plan.md` (Micro tier) in the style of ENIGMA.

  Every passive clause gets a feature vector (`features/4`): size, depth, literal
  and variable counts, how many of its symbols occur in the conjecture, whether
  it descends from the negated conjecture, which guessing rules (primitive
  substitution, choice, special instances, function synthesis, domain and inverse
  instances) it descends from, the 16 lanes of the clause feature vector, and ENIGMA-style hashed counts of its constant names and of
  parent-child head pairs (`hashed/2`). Names recur across a TPTP domain (shared
  axiom files), which is what lets those transfer between problems. A
  one-hidden-layer MLP turns it into a logit for
  "this clause ends up in the proof"; `Astraea.Engine.PassiveQueue` orders its
  `:learned` priority by the negated logit.

  Scoring runs per clause in plain Elixir over tuples (a few microseconds; an Nx
  call per clause would cost more than the arithmetic). Training (`train/2`) is a
  `Nx.Defn` gradient loop on samples recorded by `Astraea.Prover` with
  `trace_given: true`: the given clauses of a proof, labelled by membership in the
  refutation DAG.
  """

  import Nx.Defn

  # The training script loads this file without the rest of Astraea.
  @compile {:no_warn_undefined, Astraea.Arena}

  alias Astraea.Arena

  @tag_const 1
  @tag_eq 6

  # 36 dense features, 2 * @buckets hashed counts, the goal flag.
  @dense 36
  # Bits of the prover's `:guess` (see `Astraea.Prover.inherit_guess/3`).
  @guess_bits 6
  @buckets 64
  @num_features @dense + 2 * @buckets + 1
  # Nodes visited for the hashed counts of one clause.
  @walk_budget 2_000

  @type t :: %{
          version: 3,
          mean: tuple(),
          std: tuple(),
          w1: tuple(),
          b1: tuple(),
          w2: tuple(),
          b2: float()
        }

  @doc "Number of features per clause."
  def num_features, do: @num_features

  @doc """
  Features of a clause that do not depend on its derivation; `with_goal/2` adds
  the goal flag once the prover knows it.
  """
  @spec features(Arena.t(), Enumerable.t(), map(), MapSet.t()) :: [float()]
  def features(%Arena{} = arena, lits, info, conj_syms) do
    {pos, eqs} =
      Enum.reduce(lits, {0, 0}, fn {pol, atom_id}, {p, e} ->
        eq = if elem(Arena.get_node(arena, atom_id), 0) == @tag_eq, do: 1, else: 0
        {if(pol == :pos, do: p + 1, else: p), e + eq}
      end)

    syms = Enum.reduce(lits, MapSet.new(), fn {_pol, id}, acc -> symbols(arena, id, acc) end)
    shared = syms |> MapSet.intersection(conj_syms) |> MapSet.size()
    total = MapSet.size(syms)
    n = max(info.num_lits, 1)

    [
      ln(info.num_lits),
      ln(info.weight),
      ln(info.depth),
      ln(info.num_fvars),
      pos / n,
      ln(eqs),
      if(info.num_lits == 1, do: 1.0, else: 0.0),
      if(info.num_fvars == 0, do: 1.0, else: 0.0),
      if(total == 0, do: 1.0, else: shared / total),
      ln(total - shared),
      ln(shared),
      if(MapSet.size(conj_syms) == 0, do: 0.0, else: shared / MapSet.size(conj_syms)),
      ln(info.max_lit_weight),
      ln(info.iteration)
    ] ++
      guess_bits(Map.get(info, :guess, 0)) ++ Enum.map(info.fv, &ln/1) ++ hashed(arena, lits)
  end

  defp guess_bits(bits) do
    for i <- 0..(@guess_bits - 1),
        do: if(Bitwise.band(bits, Bitwise.bsl(1, i)) != 0, do: 1.0, else: 0.0)
  end

  @doc """
  `2 * @buckets` log counts: constant names hashed into the first `@buckets`, and
  pairs of a head with the head of each of its arguments into the second
  (literal polarity is the parent of an atom's head; variables, bound variables,
  Skolem constants and binders are anonymous tokens).
  """
  @spec hashed(Arena.t(), Enumerable.t()) :: [float()]
  def hashed(%Arena{} = arena, lits) do
    {counts, _budget} =
      Enum.reduce(lits, {%{}, @walk_budget}, fn {pol, atom_id}, acc ->
        walk(arena, atom_id, pol, acc)
      end)

    for i <- 0..(2 * @buckets - 1), do: ln(Map.get(counts, i, 0))
  end

  defp walk(_arena, _id, _parent, {_counts, budget} = acc) when budget <= 0, do: acc

  defp walk(arena, id, parent, {counts, budget}) do
    {head, args} = spine(arena, id, [])
    counts = if is_binary(head), do: bump(counts, :erlang.phash2(head, @buckets)), else: counts
    counts = bump(counts, @buckets + :erlang.phash2({parent, head}, @buckets))
    Enum.reduce(args, {counts, budget - 1}, &walk(arena, &1, head, &2))
  end

  defp bump(counts, key), do: Map.update(counts, key, 1, &(&1 + 1))

  # The head token of a term and its arguments (application spines are flattened).
  defp spine(arena, id, args) do
    {tag, _flags, _ty, left, right} = Arena.get_node(arena, id)

    case tag do
      1 -> {Map.get(arena.symbol_names, left, :const), args}
      4 -> spine(arena, left, [right | args])
      6 -> {:eq, [left, right | args]}
      7 -> {:not, [left | args]}
      8 -> {:or, [left, right | args]}
      5 -> {:lam, [right | args]}
      9 -> {:forall, [right | args]}
      3 -> {:var, args}
      2 -> {:bvar, args}
      10 -> {:skolem, args}
      _ -> {:other, args}
    end
  end

  @doc "Appends the goal flag (derived from the negated conjecture)."
  @spec with_goal([float()], boolean()) :: [float()]
  def with_goal(feats, goal?), do: feats ++ [if(goal?, do: 1.0, else: 0.0)]

  @doc "The constant symbols occurring in `term_id`, added to `acc`."
  @spec symbols(Arena.t(), non_neg_integer(), MapSet.t()) :: MapSet.t()
  def symbols(%Arena{} = arena, term_id, acc) do
    {tag, _flags, _ty, left, right} = Arena.get_node(arena, term_id)

    case tag do
      @tag_const -> MapSet.put(acc, left)
      t when t in [4, 6, 8] -> symbols(arena, right, symbols(arena, left, acc))
      7 -> symbols(arena, left, acc)
      t when t in [5, 9] -> symbols(arena, right, acc)
      _ -> acc
    end
  end

  @doc "The logit of `feats` (higher: more likely part of a proof)."
  @spec logit(t(), [float()]) :: float()
  def logit(%{mean: mean, std: std, w1: w1, b1: b1, w2: w2, b2: b2}, feats) do
    # Hashed counts are not standardized (mean 0, std 1), so most inputs stay 0
    # and are skipped.
    x =
      feats
      |> Enum.with_index()
      |> Enum.flat_map(fn {v, i} ->
        z = (v - elem(mean, i)) / elem(std, i)
        if z == 0.0, do: [], else: [{i, z}]
      end)

    w1
    |> Tuple.to_list()
    |> Enum.with_index()
    |> Enum.reduce(b2, fn {row, j}, acc ->
      h = Enum.reduce(x, elem(b1, j), fn {i, z}, h -> h + elem(row, i) * z end)
      if h > 0.0, do: acc + h * elem(w2, j), else: acc
    end)
  end

  @doc """
  The model named by `ASTRAEA_CLAUSE_MODEL`, loaded once per VM, or `nil`.
  """
  @spec from_env() :: t() | nil
  def from_env do
    case System.get_env("ASTRAEA_CLAUSE_MODEL") do
      path when path in [nil, ""] -> nil
      path -> path |> cached() |> check!()
    end
  end

  @doc "Loads (and caches in `:persistent_term`) the model stored at `path`."
  @spec cached(Path.t()) :: t()
  def cached(path) do
    key = {__MODULE__, path}

    case :persistent_term.get(key, nil) do
      nil ->
        model = load(path)
        :persistent_term.put(key, model)
        model

      model ->
        model
    end
  end

  @spec load(Path.t()) :: t()
  def load(path), do: path |> File.read!() |> :erlang.binary_to_term()

  @doc """
  `model` if it was trained on the current clause features, else an error naming
  the mismatch (models of older feature layouts have to be retrained).
  """
  @spec check!(t()) :: t()
  def check!(%{mean: mean} = model) do
    if tuple_size(mean) == @num_features,
      do: model,
      else:
        raise(
          ArgumentError,
          "clause model has #{tuple_size(mean)} features, expected #{@num_features}; retrain it"
        )
  end

  @spec save(t(), Path.t()) :: :ok
  def save(model, path), do: File.write!(path, :erlang.term_to_binary(model))

  # ---------------------------------------------------------------------------
  # Training
  # ---------------------------------------------------------------------------

  @doc """
  Trains a model on `samples`, a list of `{features, label, weight}` with label
  0 or 1. Options: `:hidden` (16), `:epochs` (400), `:lr` (0.01), `:l2` (1.0e-4),
  and `:raw`, the feature indices left unstandardized (default: the hashed
  counts of the clause layout; `Astraea.Engine.PremiseModel` passes its own).
  Full-batch Adam on the weighted logistic loss.
  """
  @spec train([{[float()], 0 | 1, float()}], keyword()) :: t()
  def train(samples, opts \\ []) do
    hidden = Keyword.get(opts, :hidden, 16)
    epochs = Keyword.get(opts, :epochs, 400)
    lr = Keyword.get(opts, :lr, 0.01)
    l2 = Keyword.get(opts, :l2, 1.0e-4)

    x = samples |> Enum.map(&elem(&1, 0)) |> Nx.tensor(type: :f32)
    y = samples |> Enum.map(&elem(&1, 1)) |> Nx.tensor(type: :f32)
    w = samples |> Enum.map(&elem(&1, 2)) |> Nx.tensor(type: :f32)
    {_, f} = Nx.shape(x)

    # Dense features and the goal flag are standardized, hashed counts are not.
    first..last//_ = Keyword.get(opts, :raw, @dense..(f - 2))

    raw =
      Nx.iota({f}) |> then(&Nx.logical_and(Nx.greater_equal(&1, first), Nx.less_equal(&1, last)))

    mean = Nx.select(raw, 0.0, Nx.mean(x, axes: [0]))
    std = Nx.select(raw, 1.0, x |> Nx.standard_deviation(axes: [0]) |> Nx.max(1.0e-3))
    xn = Nx.divide(Nx.subtract(x, mean), std)

    key = Nx.Random.key(Keyword.get(opts, :seed, 42))
    {w1, key} = Nx.Random.normal(key, 0.0, :math.sqrt(2.0 / f), shape: {f, hidden}, type: :f32)
    {w2, _key} = Nx.Random.normal(key, 0.0, :math.sqrt(1.0 / hidden), shape: {hidden}, type: :f32)

    params =
      {w1, Nx.broadcast(Nx.tensor(0.0, type: :f32), {hidden}), w2, Nx.tensor(0.0, type: :f32)}

    zeros = params |> Tuple.to_list() |> Enum.map(&Nx.multiply(&1, 0.0)) |> List.to_tuple()

    {params, _, _} =
      Enum.reduce(1..epochs, {params, zeros, zeros}, fn t, {p, m, v} ->
        adam_step(p, m, v, xn, y, w, lr, l2, t)
      end)

    {w1, b1, w2, b2} = params

    %{
      version: 3,
      mean: mean |> Nx.to_flat_list() |> List.to_tuple(),
      std: std |> Nx.to_flat_list() |> List.to_tuple(),
      # Rows per hidden unit, so `logit/2` walks one row per unit.
      w1: w1 |> Nx.transpose() |> Nx.to_list() |> Enum.map(&List.to_tuple/1) |> List.to_tuple(),
      b1: b1 |> Nx.to_flat_list() |> List.to_tuple(),
      w2: w2 |> Nx.to_flat_list() |> List.to_tuple(),
      b2: Nx.to_number(b2)
    }
  end

  @doc "Weighted logistic loss of `model` on `samples` (for evaluation)."
  @spec loss(t(), [{[float()], 0 | 1, float()}]) :: float()
  def loss(model, samples) do
    {sum, wsum} =
      Enum.reduce(samples, {0.0, 0.0}, fn {feats, label, weight}, {s, ws} ->
        z = logit(model, feats)
        {s + weight * (softplus(z) - label * z), ws + weight}
      end)

    sum / max(wsum, 1.0e-9)
  end

  defp softplus(z) when z > 30, do: z
  defp softplus(z), do: :math.log(1.0 + :math.exp(z))

  defp adam_step(params, m, v, xn, y, w, lr, l2, t) do
    grads = grad_params(params, xn, y, w, l2)
    {b1c, b2c} = {1.0 - :math.pow(0.9, t), 1.0 - :math.pow(0.999, t)}

    triples =
      [Tuple.to_list(params), Tuple.to_list(m), Tuple.to_list(v), Tuple.to_list(grads)]
      |> Enum.zip()
      |> Enum.map(fn {p, mi, vi, g} -> adam_update(p, mi, vi, g, lr, b1c, b2c) end)

    {triples |> Enum.map(&elem(&1, 0)) |> List.to_tuple(),
     triples |> Enum.map(&elem(&1, 1)) |> List.to_tuple(),
     triples |> Enum.map(&elem(&1, 2)) |> List.to_tuple()}
  end

  defnp adam_update(p, m, v, g, lr, b1c, b2c) do
    m = 0.9 * m + 0.1 * g
    v = 0.999 * v + 0.001 * g * g
    p = p - lr * (m / b1c) / (Nx.sqrt(v / b2c) + 1.0e-8)
    {p, m, v}
  end

  defnp grad_params(params, xn, y, w, l2) do
    grad(params, fn p -> objective(p, xn, y, w, l2) end)
  end

  defnp objective({w1, b1, w2, b2}, xn, y, w, l2) do
    h = Nx.max(Nx.dot(xn, w1) + b1, 0.0)
    z = Nx.dot(h, w2) + b2
    # log(1 + e^z) - y z, written stably.
    nll = Nx.max(z, 0.0) + Nx.log(1.0 + Nx.exp(-Nx.abs(z))) - y * z
    Nx.sum(nll * w) / Nx.sum(w) + l2 * (Nx.sum(w1 * w1) + Nx.sum(w2 * w2))
  end

  defp ln(n), do: :math.log(1.0 + n)
end
