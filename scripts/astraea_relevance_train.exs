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

# RELNN_EXLA_PIN=1 selects the versions that build on allegro (gcc 14, OTP 29).
Mix.install(
  if System.get_env("RELNN_EXLA_PIN"),
    do: [{:nx, "== 1.0.0"}, {:exla, "== 1.0.0"}, {:fine, "== 0.1.6", override: true}],
    else: [{:nx, "~> 1.0"}, {:exla, "~> 1.0"}]
)

for f <-
      ~w(engine/clause_model engine/premise_model relevance/features relevance/baselines relevance/bi_encoder),
    do: Code.require_file(Path.expand("../astraea/lib/astraea/#{f}.ex", __DIR__))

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

problems =
  dirs
  |> Enum.flat_map(&Path.wildcard(Path.join(Path.expand(&1), "*.etf")))
  |> Enum.sort()
  |> then(fn l -> if m = args[:max_problems], do: Enum.take(l, m), else: l end)
  |> Enum.map(&(&1 |> File.read!() |> :erlang.binary_to_term()))
  |> Enum.filter(fn r ->
    Enum.any?(r.axioms, &(&1.label == 1)) and Enum.any?(r.axioms, &(&1.label == 0))
  end)
  |> Enum.map(fn r ->
    core = for {a, i} <- Enum.with_index(r.axioms), a.label == 1, into: MapSet.new(), do: i
    r |> Map.put(:axioms, List.to_tuple(r.axioms)) |> Map.put(:core, core)
  end)

{valid, train} = Enum.split_with(problems, fn r -> :erlang.phash2(r.name, 10) == 0 end)

IO.puts(
  "problems #{length(train)} train / #{length(valid)} valid, " <>
    "candidates #{Enum.sum(Enum.map(problems, &tuple_size(&1.axioms)))}"
)

alias Astraea.Relevance.{Baselines, BiEncoder}

train_model = fn names? ->
  BiEncoder.train(train,
    names: names?,
    hidden: Keyword.get(args, :hidden, 256),
    dim: Keyword.get(args, :dim, 64),
    epochs: Keyword.get(args, :epochs, 12),
    negs: Keyword.get(args, :negs, 120),
    seed: seed,
    log: &IO.puts/1
  )
end

states = &BiEncoder.states/2
score_fn = &BiEncoder.score_fun/2
sine_rank = fn r -> r.axioms |> Tuple.to_list() |> Baselines.sine_rank() end
mepo_rank = fn r -> r.axioms |> Tuple.to_list() |> Baselines.mepo_rank(r.conj.syms) end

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
