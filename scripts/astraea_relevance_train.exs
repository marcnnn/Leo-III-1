# Baseline bi-encoder for neural axiom relevance and the full-coverage@k report
# (Notes/neural_relevance_design.md, prototype B0). Offline only.
#
#   elixir scripts/astraea_relevance_train.exs DIR [--epochs 12] [--hidden 256] [--dim 64]
#     [--report report.md] [--seed 1]
#
# DIR holds the `<problem>.etf` files of scripts/astraea_relevance_data.exs.
# 10% of the problems are held out (same rule as astraea_train_premise_model.exs:
# `phash2(name, 10) == 0`).
#
# Model: one shared trunk h(x) = relu(x W1 + b1) over the sparse formula
# features (anonymous walks, optionally name hashes), a key head for axioms and
# a query head over [h(goal), h(mean of the axioms already used)]. Score
# q . k / tau on unit vectors. Loss: InfoNCE per positive against sampled
# negatives of the same problem (half hard: same SInE layer or better, half
# random). Training states: t = 0 (goal only, all core axioms positive) and one
# state per step group of the external proof (axioms used so far are context,
# the remaining core axioms are positive).
#
# Report: full coverage@k (every core axiom in the top k) on held-out problems
# for SInE replay, MePo replay, the PremiseModel MLP retrained on the same split,
# and the bi-encoders; then coverage of the *remaining* core at later states,
# static query vs state query.

Mix.install([{:nx, "~> 1.0"}, {:exla, "~> 1.0"}])

for f <- ~w(clause_model premise_model),
    do: Code.require_file(Path.expand("../astraea/lib/astraea/engine/#{f}.ex", __DIR__))

alias Astraea.Engine.{ClauseModel, PremiseModel}

{args, dirs, _} =
  OptionParser.parse(System.argv(),
    strict: [
      epochs: :integer,
      hidden: :integer,
      dim: :integer,
      report: :string,
      seed: :integer,
      max_problems: :integer,
      negs: :integer
    ]
  )

Nx.global_default_backend(EXLA.Backend)
Nx.Defn.global_default_options(compiler: EXLA)
seed = Keyword.get(args, :seed, 1)
:rand.seed(:exsss, {seed, 2, 3})

anon_b = 512
name_b = 512
feat = anon_b + name_b
pos_slots = 8
neg_slots = Keyword.get(args, :negs, 120)
cand = pos_slots + neg_slots
batch = 32
tau = 0.07

problems =
  dirs
  |> Enum.flat_map(&Path.wildcard(Path.join(Path.expand(&1), "*.etf")))
  |> Enum.sort()
  |> then(fn l -> if m = args[:max_problems], do: Enum.take(l, m), else: l end)
  |> Enum.map(&(&1 |> File.read!() |> :erlang.binary_to_term()))
  |> Enum.filter(fn r ->
    Enum.any?(r.axioms, &(&1.label == 1)) and Enum.any?(r.axioms, &(&1.label == 0))
  end)
  |> Enum.map(fn r -> %{r | axioms: List.to_tuple(r.axioms)} end)

{valid, train} = Enum.split_with(problems, fn r -> :erlang.phash2(r.name, 10) == 0 end)

IO.puts(
  "problems #{length(train)} train / #{length(valid)} valid, " <>
    "candidates #{Enum.sum(Enum.map(problems, &tuple_size(&1.axioms)))}"
)

# ---------------------------------------------------------------------------
# Sparse -> dense
# ---------------------------------------------------------------------------

# A row is a list of {column, value}; `names?` false drops the name hashes.
row = fn %{} = f, names? ->
  a = Enum.map(f.anon, fn {i, c} -> {i, :math.log(1.0 + c)} end)

  n =
    if names?, do: Enum.map(f.name_f, fn {i, c} -> {anon_b + i, :math.log(1.0 + c)} end), else: []

  a ++ n
end

mean_rows = fn rows ->
  case rows do
    [] ->
      []

    _ ->
      k = length(rows)

      rows
      |> Enum.concat()
      |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))
      |> Enum.map(fn {i, vs} -> {i, Enum.sum(vs) / k} end)
  end
end

dense = fn rows ->
  n = length(rows)

  {idx, vals} =
    rows
    |> Enum.with_index()
    |> Enum.flat_map(fn {r, i} -> Enum.map(r, fn {c, v} -> {[i, c], v} end) end)
    |> Enum.unzip()

  zeros = Nx.broadcast(Nx.tensor(0.0, type: :f32), {max(n, 1), feat})

  if idx == [],
    do: zeros,
    else: Nx.indexed_put(zeros, Nx.tensor(idx, type: :s32), Nx.tensor(vals, type: :f32))
end

conj_row = fn r, names? -> row.(%{anon: r.conj.anon, name_f: r.conj.name}, names?) end

# ---------------------------------------------------------------------------
# Model
# ---------------------------------------------------------------------------

defmodule BiEnc do
  import Nx.Defn

  # params: {w1, b1, wk, wq}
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
end

# Training states of a problem: {goal_row, used_row, positives, excluded}.
states = fn r, names? ->
  g = conj_row.(r, names?)
  ax = r.axioms
  core = for {a, i} <- Enum.with_index(Tuple.to_list(ax)), a.label == 1, do: i
  groups = r.steps

  {acc, _used} =
    Enum.reduce(groups, {[{g, [], core, []}], []}, fn grp, {acc, used} ->
      used = used ++ grp
      remaining = core -- used

      if remaining == [],
        do: {acc, used},
        else:
          {[{g, mean_rows.(Enum.map(used, &row.(elem(ax, &1), names?))), remaining, used} | acc],
           used}
    end)

  # The last group's state has nothing left; drop the duplicate goal-only state.
  Enum.reverse(acc)
end

# Hard negatives: same or better SInE layer than the best-ranked positive.
sine_layer = fn a ->
  f = a.premise

  cond do
    Enum.at(f, 9) == 1.0 -> 1
    Enum.at(f, 10) == 1.0 -> 2
    Enum.at(f, 11) == 1.0 -> 3
    true -> 4
  end
end

sample_batch = fn items, names? ->
  {goals, useds, cands, pmask, nmask} =
    items
    |> Enum.map(fn {r, {g, u, pos, used}} ->
      n = tuple_size(r.axioms)
      pos = pos |> Enum.shuffle() |> Enum.take(pos_slots)
      excl = MapSet.new(used ++ pos)

      core =
        MapSet.new(for {a, i} <- Enum.with_index(Tuple.to_list(r.axioms)), a.label == 1, do: i)

      excl = MapSet.union(excl, core)

      hard =
        r.hard
        |> Enum.reject(&MapSet.member?(excl, &1))
        |> Enum.take_random(div(neg_slots, 2))

      rand =
        Stream.repeatedly(fn -> :rand.uniform(n) - 1 end)
        |> Stream.reject(&(MapSet.member?(excl, &1) or &1 in hard))
        |> Enum.take(min(neg_slots - length(hard), max(n - MapSet.size(excl) - length(hard), 0)))
        |> Enum.uniq()

      negs = hard ++ rand
      prow = Enum.map(pos, &row.(elem(r.axioms, &1), names?))
      nrow = Enum.map(negs, &row.(elem(r.axioms, &1), names?))
      pad = fn l, k -> l ++ List.duplicate([], k - length(l)) end

      {g, u, pad.(prow, pos_slots) ++ pad.(nrow, neg_slots),
       List.duplicate(1.0, length(prow)) ++ List.duplicate(0.0, cand - length(prow)),
       List.duplicate(0, pos_slots) ++
         List.duplicate(1, length(nrow)) ++ List.duplicate(0, neg_slots - length(nrow))}
    end)
    |> Enum.reduce({[], [], [], [], []}, fn {g, u, c, pm, nm}, {gs, us, cs, ps, ns} ->
      {[g | gs], [u | us], [c | cs], [pm | ps], [nm | ns]}
    end)

  b = length(goals)

  {dense.(goals), dense.(useds), dense.(Enum.concat(cands)) |> Nx.reshape({b, cand, feat}),
   Nx.tensor(pmask, type: :f32), Nx.tensor(nmask, type: :u8)}
end

train_model = fn names? ->
  hidden = Keyword.get(args, :hidden, 256)
  dim = Keyword.get(args, :dim, 64)
  epochs = Keyword.get(args, :epochs, 12)

  train_r =
    Enum.map(train, fn r ->
      hard =
        for {a, i} <- Enum.with_index(Tuple.to_list(r.axioms)),
            sine_layer.(a) <= 2,
            a.label == 0,
            do: i

      Map.put(r, :hard, hard)
    end)

  items = Enum.flat_map(train_r, fn r -> Enum.map(states.(r, names?), &{r, &1}) end)
  IO.puts("bi-encoder names=#{names?}: #{length(items)} training states")

  key = Nx.Random.key(seed)

  {w1, key} =
    Nx.Random.normal(key, 0.0, :math.sqrt(2.0 / feat), shape: {feat, hidden}, type: :f32)

  {wk, key} =
    Nx.Random.normal(key, 0.0, :math.sqrt(1.0 / hidden), shape: {hidden, dim}, type: :f32)

  {wq, _} =
    Nx.Random.normal(key, 0.0, :math.sqrt(1.0 / (2 * hidden)),
      shape: {2 * hidden, dim},
      type: :f32
    )

  p = {w1, Nx.broadcast(Nx.tensor(0.0, type: :f32), {hidden}), wk, wq}
  z = p |> Tuple.to_list() |> Enum.map(&Nx.multiply(&1, 0.0)) |> List.to_tuple()
  grads = Nx.Defn.jit(&BiEnc.grads/7)
  adam = Nx.Defn.jit(&BiEnc.adam/7)

  {p, _, _, _} =
    Enum.reduce(1..epochs, {p, z, z, 0}, fn ep, acc ->
      {acc, losses} =
        items
        |> Enum.shuffle()
        |> Enum.chunk_every(batch)
        |> Enum.reduce({acc, []}, fn chunk, {{p, m, v, t}, ls} ->
          t = t + 1
          {g, u, c, pm, nm} = sample_batch.(chunk, names?)
          {l, gr} = grads.(p, g, u, c, pm, nm, tau: tau)
          b1c = 1.0 - :math.pow(0.9, t)
          b2c = 1.0 - :math.pow(0.999, t)

          upd =
            [Tuple.to_list(p), Tuple.to_list(m), Tuple.to_list(v), Tuple.to_list(gr)]
            |> Enum.zip()
            |> Enum.map(fn {pi, mi, vi, gi} -> adam.(pi, mi, vi, gi, 2.0e-3, b1c, b2c) end)

          {{upd |> Enum.map(&elem(&1, 0)) |> List.to_tuple(),
            upd |> Enum.map(&elem(&1, 1)) |> List.to_tuple(),
            upd |> Enum.map(&elem(&1, 2)) |> List.to_tuple(), t}, [Nx.to_number(l) | ls]}
        end)

      IO.puts("  epoch #{ep}: loss #{Float.round(Enum.sum(losses) / length(losses), 4)}")
      acc
    end)

  p
end

# Scores of all candidates of `r` for the state (goal, used rows).
score_fn = fn p, names? ->
  sc = Nx.Defn.jit(&BiEnc.scores/4)

  fn r, used_idx ->
    g = dense.([conj_row.(r, names?)])
    u = dense.([mean_rows.(Enum.map(used_idx, &row.(elem(r.axioms, &1), names?)))])

    r.axioms
    |> Tuple.to_list()
    |> Enum.chunk_every(2048)
    |> Enum.flat_map(fn chunk ->
      sc.(p, g, u, dense.(Enum.map(chunk, &row.(&1, names?)))) |> Nx.to_flat_list()
    end)
  end
end

# ---------------------------------------------------------------------------
# Baselines (rankings: list of candidate indices, best first)
# ---------------------------------------------------------------------------

sine_rank = fn r ->
  r.axioms
  |> Tuple.to_list()
  |> Enum.with_index()
  |> Enum.sort_by(fn {a, _} -> {sine_layer.(a), hd(a.premise)} end)
  |> Enum.map(&elem(&1, 1))
end

# MePo (Meng & Paulson 2009), replayed on symbol sets: pass mark 0.6, decay 2.4,
# symbol weight 1 + 2 / log(freq + 1).
mepo_rank = fn r ->
  axs = r.axioms |> Tuple.to_list() |> Enum.with_index()

  df =
    Enum.reduce(axs, %{}, fn {a, _}, acc ->
      Enum.reduce(a.syms, acc, &Map.update(&2, &1, 1, fn c -> c + 1 end))
    end)

  w = fn s -> 1.0 + 2.0 / :math.log(Map.get(df, s, 1) + 1.0) end

  relevance = fn a, rel ->
    {m, n} =
      Enum.reduce(a.syms, {0.0, 0}, fn s, {m, n} ->
        if MapSet.member?(rel, s), do: {m + w.(s), n}, else: {m, n + 1}
      end)

    if m == 0.0, do: 0.0, else: m / (m + n)
  end

  loop = fn loop, rest, rel, pass, acc ->
    scored = Enum.map(rest, fn {a, i} -> {relevance.(a, rel), a, i} end)
    {hit, miss} = Enum.split_with(scored, fn {s, _, _} -> s >= pass end)

    if hit == [] do
      acc ++ (miss |> Enum.sort_by(fn {s, _, _} -> -s end) |> Enum.map(&elem(&1, 2)))
    else
      hit = Enum.sort_by(hit, fn {s, _, _} -> -s end)
      rel = Enum.reduce(hit, rel, fn {_, a, _}, rel -> MapSet.union(rel, a.syms) end)

      loop.(
        loop,
        Enum.map(miss, fn {_, a, i} -> {a, i} end),
        rel,
        pass + (1.0 - pass) / 2.4,
        acc ++ Enum.map(hit, &elem(&1, 2))
      )
    end
  end

  loop.(loop, axs, r.conj.syms, 0.6, [])
end

premise_model =
  train
  |> Enum.flat_map(fn r ->
    {pos, neg} = r.axioms |> Tuple.to_list() |> Enum.split_with(&(&1.label == 1))
    neg = neg |> Enum.shuffle() |> Enum.take(200)

    Enum.map(pos, &{&1.premise, 1, 0.5 / length(pos)}) ++
      Enum.map(neg, &{&1.premise, 0, 0.5 / length(neg)})
  end)
  |> ClauseModel.train(hidden: 16, epochs: 400, raw: PremiseModel.raw_range())

premise_rank = fn r ->
  r.axioms
  |> Tuple.to_list()
  |> Enum.with_index()
  |> Enum.sort_by(fn {a, _} -> -ClauseModel.logit(premise_model, a.premise) end)
  |> Enum.map(&elem(&1, 1))
end

by_score = fn scores ->
  scores |> Enum.with_index() |> Enum.sort_by(&(-elem(&1, 0))) |> Enum.map(&elem(&1, 1))
end

models = for names? <- [false, true], do: {names?, train_model.(names?)}

rankers =
  [{"SInE replay", sine_rank}, {"MePo replay", mepo_rank}, {"PremiseModel MLP", premise_rank}] ++
    Enum.map(models, fn {names?, p} ->
      s = score_fn.(p, names?)

      {"bi-encoder #{if names?, do: "anon+names", else: "anon"}",
       fn r -> by_score.(s.(r, [])) end}
    end)

# Worst rank (1-based) of the core axioms in a ranking: the k needed for full coverage.
worst = fn _r, ranking, positives ->
  pos = MapSet.new(positives)

  ranking
  |> Enum.with_index(1)
  |> Enum.filter(fn {i, _} -> MapSet.member?(pos, i) end)
  |> Enum.map(&elem(&1, 1))
  |> Enum.max()
end

core_of = fn r -> for {a, i} <- Enum.with_index(Tuple.to_list(r.axioms)), a.label == 1, do: i end

ks = [8, 16, 32, 55, 64, 128, 256]

static =
  for {label, f} <- rankers do
    w =
      Enum.map(valid, fn r ->
        {tuple_size(r.axioms), worst.(r, f.(r), core_of.(r)), length(core_of.(r))}
      end)

    {label, w}
  end

median = fn l -> l |> Enum.sort() |> Enum.at(div(length(l), 2)) end

lines = [
  "## Static full coverage@k (held-out #{length(valid)} problems)",
  "",
  "Cells: problems whose whole external core is in the top k / problems with more than k candidates.",
  "",
  "| Ranker | " <> Enum.map_join(ks, " | ", &"k=#{&1}") <> " | median k for full coverage |",
  "|---|" <> String.duplicate("---|", length(ks) + 1)
]

lines =
  lines ++
    for {label, w} <- static do
      cells =
        Enum.map_join(ks, " | ", fn k ->
          big = Enum.filter(w, fn {n, _, _} -> n > k end)
          "#{Enum.count(big, fn {_, wr, _} -> wr <= k end)}/#{length(big)}"
        end)

      "| #{label} | #{cells} | #{median.(Enum.map(w, &elem(&1, 1)))} |"
    end

# Core + m: proofs degrade beyond about 20-32 extra axioms (thesis log Entry 028),
# so the bar is the whole core within its own size plus m.
margins = [8, 20, 32]

lines =
  lines ++
    [
      "",
      "## Full coverage within core + m (held-out)",
      "",
      "Cells: problems whose whole core is in the top (core size + m) / problems with more candidates than that.",
      "",
      "| Ranker | " <> Enum.map_join(margins, " | ", &"core+#{&1}") <> " |",
      "|---|" <> String.duplicate("---|", length(margins))
    ] ++
    for {label, w} <- static do
      cells =
        Enum.map_join(margins, " | ", fn m ->
          big = Enum.filter(w, fn {n, _, c} -> n > c + m end)
          "#{Enum.count(big, fn {_, wr, c} -> wr <= c + m end)}/#{length(big)}"
        end)

      "| #{label} | #{cells} |"
    end

# State-conditioned: later states of the held-out problems.
later =
  for r <- valid,
      {_g, _u, remaining, used} <- states.(r, false),
      used != [],
      do: {r, remaining, used}

state_lines =
  if later == [] do
    []
  else
    rows =
      for {names?, p} <- models, mode <- [:static, :state] do
        s = score_fn.(p, names?)

        w =
          Enum.map(later, fn {r, remaining, used} ->
            ranking =
              s.(r, if(mode == :state, do: used, else: []))
              |> by_score.()
              |> Enum.reject(&(&1 in used))

            {tuple_size(r.axioms) - length(used), worst.(r, ranking, remaining)}
          end)

        cells =
          Enum.map_join(ks, " | ", fn k ->
            big = Enum.filter(w, fn {n, _} -> n > k end)
            "#{Enum.count(big, fn {_, wr} -> wr <= k end)}/#{length(big)}"
          end)

        "| #{if names?, do: "anon+names", else: "anon"}, #{mode} query | #{cells} | #{median.(Enum.map(w, &elem(&1, 1)))} |"
      end

    [
      "",
      "## Remaining-core coverage at later proof states (#{length(later)} states)",
      "",
      "State t: the core axioms the external proof combined before step t are the context and are removed from the candidates; cells count states whose remaining core is in the top k.",
      "",
      "| Model | " <> Enum.map_join(ks, " | ", &"k=#{&1}") <> " | median k |",
      "|---|" <> String.duplicate("---|", length(ks) + 1)
    ] ++ rows
  end

report = Enum.join(lines ++ state_lines, "\n") <> "\n"
IO.puts("\n" <> report)
if path = args[:report], do: File.write!(Path.expand(path), report)
