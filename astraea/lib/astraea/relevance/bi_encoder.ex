defmodule Astraea.Relevance.BiEncoder do
  @moduledoc """
  Bi-encoder for axiom relevance, prototype B0 of
  `Notes/neural_relevance_design.md`. Offline only: the prover does not call it.

  One shared trunk `h(x) = relu(x W1 + b1)` over the sparse features of
  `Astraea.Relevance.Features` (512 anonymous buckets, then 512 name buckets),
  a key head for axioms and a query head over `[h(goal), h(mean of the axioms
  used so far)]`. Scores are dot products of unit vectors. Training minimises
  InfoNCE per positive against sampled negatives of the same problem, half of
  them hard (SInE layer 1-2). Parameters are `{w1, b1, wk, wq}`.

  A problem record has `:conj` (`%{anon, name}`), `:axioms` (a tuple of maps
  with `:anon`, `:name_f`, `:premise`), `:core` (a `MapSet` of positive axiom
  indices) and `:steps` (groups of core indices in proof order, may be `[]`).

  Training needs a compiled `Nx.Defn` backend (the scripts set EXLA as default).
  """

  import Nx.Defn

  alias Astraea.Relevance.{Baselines, Features}

  @anon Features.anon_buckets()
  @feat Features.anon_buckets() + Features.name_buckets()
  @score_chunk 2048
  @pos_slots 8

  # ---------------------------------------------------------------------------
  # Sparse rows
  # ---------------------------------------------------------------------------

  @doc "Sparse input row `[{column, value}]` of an axiom; `names?` false drops name buckets."
  def row(%{anon: a} = f, names?) do
    anon = Enum.map(a, fn {i, c} -> {i, :math.log(1.0 + c)} end)
    nm = Map.get(f, :name_f, Map.get(f, :name, %{}))

    if names?,
      do: anon ++ Enum.map(nm, fn {i, c} -> {@anon + i, :math.log(1.0 + c)} end),
      else: anon
  end

  @doc "Elementwise mean of sparse rows (the empty list for no rows)."
  def mean_rows([]), do: []

  def mean_rows(rows) do
    k = length(rows)

    rows
    |> Enum.concat()
    |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))
    |> Enum.map(fn {i, vs} -> {i, Enum.sum(vs) / k} end)
  end

  @doc "Dense `{max(n, 1), 1024}` f32 tensor of `n` sparse rows."
  def dense(rows) do
    n = length(rows)

    {idx, vals} =
      rows
      |> Enum.with_index()
      |> Enum.flat_map(fn {r, i} -> Enum.map(r, fn {c, v} -> {[i, c], v} end) end)
      |> Enum.unzip()

    zeros = Nx.broadcast(Nx.tensor(0.0, type: :f32), {max(n, 1), @feat})

    if idx == [],
      do: zeros,
      else: Nx.indexed_put(zeros, Nx.tensor(idx, type: :s32), Nx.tensor(vals, type: :f32))
  end

  # ---------------------------------------------------------------------------
  # Model
  # ---------------------------------------------------------------------------

  defn(trunk({w1, b1, _wk, _wq}, x), do: Nx.max(Nx.dot(x, w1) + b1, 0.0))

  defn(normalize(z), do: z / Nx.sqrt(Nx.sum(z * z, axes: [-1], keep_axes: true) + 1.0e-6))

  defn(keys({_w1, _b1, wk, _wq} = p, x), do: normalize(Nx.dot(trunk(p, x), wk)))

  defn query({_w1, _b1, _wk, wq} = p, goal, used) do
    normalize(Nx.dot(Nx.concatenate([trunk(p, goal), trunk(p, used)], axis: -1), wq))
  end

  defn(scores(p, goal, used, x),
    do: Nx.dot(keys(p, x), Nx.squeeze(query(p, goal, used), axes: [0]))
  )

  # goal/used {B, F}, cands {B, C, F}, pos_mask/neg_mask {B, C}
  defn loss(p, goal, used, cands, pos_mask, neg_mask, opts \\ []) do
    {w1, _b1, wk, wq} = p
    {b, c, f} = Nx.shape(cands)
    q = query(p, goal, used)
    k = keys(p, Nx.reshape(cands, {b * c, f})) |> Nx.reshape({b, c, :auto})
    s = Nx.sum(k * Nx.new_axis(q, 1), axes: [2]) / opts[:tau]
    neg = Nx.select(neg_mask, s, -1.0e9)
    mx = Nx.reduce_max(neg, axes: [1], keep_axes: true)
    lse = Nx.log(Nx.sum(Nx.exp(neg - mx), axes: [1], keep_axes: true)) + mx
    # -log(e^s_p / (e^s_p + sum_neg e^s_n)) = softplus(lse_neg - s_p)
    z = lse - s
    sp = Nx.max(z, 0.0) + Nx.log(1.0 + Nx.exp(-Nx.abs(z)))
    per_state = Nx.sum(sp * pos_mask, axes: [1]) / Nx.max(Nx.sum(pos_mask, axes: [1]), 1.0)
    Nx.mean(per_state) + 1.0e-5 * (Nx.sum(w1 * w1) + Nx.sum(wk * wk) + Nx.sum(wq * wq))
  end

  defn grads(p, goal, used, cands, pos_mask, neg_mask, opts \\ []) do
    value_and_grad(p, fn p -> loss(p, goal, used, cands, pos_mask, neg_mask, opts) end)
  end

  defn adam(p, m, v, g, lr, b1c, b2c) do
    m = 0.9 * m + 0.1 * g
    v = 0.999 * v + 0.001 * g * g
    {p - lr * (m / b1c) / (Nx.sqrt(v / b2c) + 1.0e-8), m, v}
  end

  # ---------------------------------------------------------------------------
  # Training
  # ---------------------------------------------------------------------------

  @doc """
  Training states of a record: `{goal_row, used_row, positives, used}`. The goal
  alone with every core axiom positive, then one state per proof-order step
  group with the axioms used so far as context and the rest of the core positive.
  """
  def states(r, names?) do
    g = row(r.conj, names?)
    core = r.core |> MapSet.to_list() |> Enum.sort()

    {acc, _used} =
      Enum.reduce(r.steps, {[{g, [], core, []}], []}, fn grp, {acc, used} ->
        used = used ++ grp
        remaining = core -- used

        if remaining == [],
          do: {acc, used},
          else:
            {[
               {g, mean_rows(Enum.map(used, &row(elem(r.axioms, &1), names?))), remaining, used}
               | acc
             ], used}
      end)

    Enum.reverse(acc)
  end

  @doc """
  Trains on `records`. Options: `:names` (true), `:hidden` (256), `:dim` (64),
  `:epochs` (12), `:negs` (120), `:batch` (32), `:tau` (0.07), `:lr` (2.0e-3),
  `:seed` (1), `:log` (a 1-arity function for progress lines).
  """
  def train(records, opts \\ []) do
    names? = Keyword.get(opts, :names, true)
    hidden = Keyword.get(opts, :hidden, 256)
    dim = Keyword.get(opts, :dim, 64)
    epochs = Keyword.get(opts, :epochs, 12)
    negs = Keyword.get(opts, :negs, 120)
    batch = Keyword.get(opts, :batch, 32)
    tau = Keyword.get(opts, :tau, 0.07)
    lr = Keyword.get(opts, :lr, 2.0e-3)
    seed = Keyword.get(opts, :seed, 1)
    log = Keyword.get(opts, :log, fn _ -> :ok end)
    :rand.seed(:exsss, {seed, 2, 3})

    records =
      Enum.map(records, fn r ->
        hard =
          for {a, i} <- Enum.with_index(Tuple.to_list(r.axioms)),
              Baselines.sine_layer(a) <= 2,
              not MapSet.member?(r.core, i),
              do: i

        Map.put(r, :hard, hard)
      end)

    items = Enum.flat_map(records, fn r -> Enum.map(states(r, names?), &{r, &1}) end)
    log.("bi-encoder names=#{names?}: #{length(records)} problems, #{length(items)} states")

    p = init(seed, hidden, dim)
    z = p |> Tuple.to_list() |> Enum.map(&Nx.multiply(&1, 0.0)) |> List.to_tuple()
    grads = Nx.Defn.jit(&grads/7)
    adam = Nx.Defn.jit(&adam/7)

    {p, _, _, _} =
      Enum.reduce(1..epochs, {p, z, z, 0}, fn ep, acc ->
        {acc, losses} =
          items
          |> Enum.shuffle()
          |> Enum.chunk_every(batch)
          |> Enum.reduce({acc, []}, fn chunk, {{p, m, v, t}, ls} ->
            t = t + 1
            {g, u, c, pm, nm} = sample_batch(chunk, names?, negs)
            {l, gr} = grads.(p, g, u, c, pm, nm, tau: tau)
            b1c = 1.0 - :math.pow(0.9, t)
            b2c = 1.0 - :math.pow(0.999, t)

            upd =
              [Tuple.to_list(p), Tuple.to_list(m), Tuple.to_list(v), Tuple.to_list(gr)]
              |> Enum.zip()
              |> Enum.map(fn {pi, mi, vi, gi} -> adam.(pi, mi, vi, gi, lr, b1c, b2c) end)

            {{upd |> Enum.map(&elem(&1, 0)) |> List.to_tuple(),
              upd |> Enum.map(&elem(&1, 1)) |> List.to_tuple(),
              upd |> Enum.map(&elem(&1, 2)) |> List.to_tuple(), t}, [Nx.to_number(l) | ls]}
          end)

        log.("  epoch #{ep}: loss #{Float.round(Enum.sum(losses) / max(length(losses), 1), 4)}")
        acc
      end)

    p
  end

  defp init(seed, hidden, dim) do
    key = Nx.Random.key(seed)

    {w1, key} =
      Nx.Random.normal(key, 0.0, :math.sqrt(2.0 / @feat), shape: {@feat, hidden}, type: :f32)

    {wk, key} =
      Nx.Random.normal(key, 0.0, :math.sqrt(1.0 / hidden), shape: {hidden, dim}, type: :f32)

    {wq, _} =
      Nx.Random.normal(key, 0.0, :math.sqrt(1.0 / (2 * hidden)),
        shape: {2 * hidden, dim},
        type: :f32
      )

    {w1, Nx.broadcast(Nx.tensor(0.0, type: :f32), {hidden}), wk, wq}
  end

  defp sample_batch(items, names?, negs) do
    cand = @pos_slots + negs

    {goals, useds, cands, pmask, nmask} =
      items
      |> Enum.map(fn {r, {g, u, pos, used}} ->
        n = tuple_size(r.axioms)
        pos = pos |> Enum.shuffle() |> Enum.take(@pos_slots)
        excl = r.core |> MapSet.union(MapSet.new(used))
        hard = r.hard |> Enum.reject(&MapSet.member?(excl, &1)) |> Enum.take_random(div(negs, 2))
        hard_set = MapSet.new(hard)
        room = max(n - MapSet.size(excl) - length(hard), 0)

        rand =
          Stream.repeatedly(fn -> :rand.uniform(n) - 1 end)
          |> Stream.reject(&(MapSet.member?(excl, &1) or MapSet.member?(hard_set, &1)))
          |> Enum.take(min(negs - length(hard), room))
          |> Enum.uniq()

        prow = Enum.map(pos, &row(elem(r.axioms, &1), names?))
        nrow = Enum.map(hard ++ rand, &row(elem(r.axioms, &1), names?))
        pad = fn l, k -> l ++ List.duplicate([], k - length(l)) end

        {g, u, pad.(prow, @pos_slots) ++ pad.(nrow, negs),
         List.duplicate(1.0, length(prow)) ++ List.duplicate(0.0, cand - length(prow)),
         List.duplicate(0, @pos_slots) ++
           List.duplicate(1, length(nrow)) ++ List.duplicate(0, negs - length(nrow))}
      end)
      |> Enum.reduce({[], [], [], [], []}, fn {g, u, c, pm, nm}, {gs, us, cs, ps, ns} ->
        {[g | gs], [u | us], [c | cs], [pm | ps], [nm | ns]}
      end)

    b = length(goals)

    {dense(goals), dense(useds),
     cands |> Enum.concat() |> dense() |> Nx.reshape({b, cand, @feat}),
     Nx.tensor(pmask, type: :f32), Nx.tensor(nmask, type: :u8)}
  end

  # ---------------------------------------------------------------------------
  # Scoring
  # ---------------------------------------------------------------------------

  @doc """
  A function `fn record, used_indices -> [score]` scoring every axiom of the
  record for the state (goal, axioms used so far), in axiom order.
  """
  def score_fun(params, names?) do
    sc = Nx.Defn.jit(&scores/4)

    # Device buffers (EXLA) are freed only when their small references are
    # garbage collected, which in a long loop over large problems happens too
    # late (the login node killed a ranking run at 8.9 GB). So each chunk's
    # buffers are released explicitly and each problem is scored in its own
    # short-lived process.
    fn r, used_idx ->
      Task.async(fn ->
        g = dense([row(r.conj, names?)])
        u = dense([mean_rows(Enum.map(used_idx, &row(elem(r.axioms, &1), names?)))])

        # Every chunk is padded to the same shape: one compiled program for all
        # problems instead of one per distinct last-chunk size.
        r.axioms
        |> Tuple.to_list()
        |> Enum.chunk_every(@score_chunk)
        |> Enum.flat_map(fn chunk ->
          n = length(chunk)
          x = dense(Enum.map(chunk, &row(&1, names?)) ++ List.duplicate([], @score_chunk - n))
          s = sc.(params, g, u, x)
          out = s |> Nx.to_flat_list() |> Enum.take(n)
          Nx.backend_deallocate(x)
          Nx.backend_deallocate(s)
          out
        end)
      end)
      |> Task.await(:infinity)
    end
  end
end
