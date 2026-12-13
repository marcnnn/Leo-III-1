# Bootstrap step 3: train the relevance ranker on Astraea's own proofs and rank
# the candidates of the unsolved pool problems and the test problems
# (Notes/neural_relevance_design.md, "Bootstrap without an external oracle").
#
#   elixir scripts/astraea_bootstrap_train.exs --prep prep --results res \
#     --pool pool.txt --test test.txt --out-rank r1.rank [--names] [--epochs 12] \
#     [--seed 1] [--report r1.md]
#
# Labels: for every pool problem with an Astraea proof in the JSON lines under
# --results (any round, any source), the smallest set of candidate axioms one
# of its proofs used; sets above 64 axioms are dropped. Test problems are never
# trained on; the script stops if a test problem has a labelled row. No external prover output is read.
#
# Before the final model, a check model is trained on 90% of the labelled pool
# and full coverage within core + 8/20/32 is reported on the other 10% against
# SInE and MePo replays (labels are Astraea's own proofs, so this measures
# agreement with what Astraea used). The final model, trained on all labelled
# problems, ranks the unsolved pool problems and every test problem.

# RELNN_EXLA_PIN=1 selects the versions that build on allegro (gcc 14, OTP 29).
Mix.install(
  if System.get_env("RELNN_EXLA_PIN"),
    do: [
      {:nx, "== 1.0.0"},
      {:exla, "== 1.0.0"},
      {:fine, "== 0.1.6", override: true},
      {:jason, "~> 1.4"}
    ],
    else: [{:nx, "~> 1.0"}, {:exla, "~> 1.0"}, {:jason, "~> 1.4"}]
)

for f <- ~w(features baselines bi_encoder),
    do: Code.require_file(Path.expand("../astraea/lib/astraea/relevance/#{f}.ex", __DIR__))

alias Astraea.Relevance.BiEncoder

{args, _, _} =
  OptionParser.parse(System.argv(),
    strict: [
      prep: :string,
      results: :string,
      pool: :string,
      test: :string,
      out_rank: :string,
      names: :boolean,
      epochs: :integer,
      seed: :integer,
      report: :string
    ]
  )

Nx.global_default_backend(EXLA.Backend)
Nx.Defn.global_default_options(compiler: EXLA)

read_list = fn key -> args |> Keyword.fetch!(key) |> File.read!() |> String.split() end
pool = read_list.(:pool)
test = read_list.(:test)
prep = Path.expand(Keyword.fetch!(args, :prep))
names? = Keyword.get(args, :names, true)
seed = Keyword.get(args, :seed, 1)

rows =
  args
  |> Keyword.fetch!(:results)
  |> Path.expand()
  |> then(&if(File.dir?(&1), do: Path.wildcard(Path.join(&1, "**/*.jsonl")), else: [&1]))
  |> Enum.flat_map(&(&1 |> File.read!() |> String.split("\n", trim: true)))
  |> Enum.map(&Jason.decode!/1)

test_set = MapSet.new(test)

leak =
  Enum.filter(rows, &(MapSet.member?(test_set, &1["problem"]) and &1["used"] not in [nil, []]))

if leak != [],
  do: raise("labelled rows for test problems: #{inspect(Enum.map(leak, & &1["problem"]))}")

# Label per problem: the smallest used set over all proofs found. A set larger
# than @max_used is not a label: some preprocessing steps (a `cnf` step of the
# CSR115 family) cite about 1000 input axioms, which says nothing about relevance.
max_used = 64

labels =
  rows
  |> Enum.filter(&(&1["status"] == "proved" and is_list(&1["used"]) and &1["used"] != []))
  |> Enum.group_by(& &1["problem"], &MapSet.new(&1["used"]))
  |> Map.new(fn {p, sets} -> {p, Enum.min_by(sets, &MapSet.size/1)} end)
  |> Map.reject(fn {_, s} -> MapSet.size(s) > max_used end)

solved = rows |> Enum.filter(&(&1["status"] == "proved")) |> MapSet.new(& &1["problem"])

load = fn name ->
  rec = Path.join(prep, name <> ".etf") |> File.read!() |> :erlang.binary_to_term()
  Map.put(rec, :axioms, List.to_tuple(rec.axioms))
end

records =
  for name <- pool, used = labels[name], used != nil do
    rec = load.(name)

    idx =
      for {a, i} <- Enum.with_index(Tuple.to_list(rec.axioms)),
          MapSet.member?(used, a.name),
          into: MapSet.new(),
          do: i

    rec |> Map.put(:core, idx) |> Map.put(:steps, [])
  end
  |> Enum.filter(&(MapSet.size(&1.core) > 0 and MapSet.size(&1.core) < tuple_size(&1.axioms)))

log = &IO.puts/1

log.(
  "pool #{length(pool)}, solved #{MapSet.size(MapSet.intersection(solved, MapSet.new(pool)))}, labelled for training #{length(records)}"
)

train_opts = [names: names?, epochs: Keyword.get(args, :epochs, 12), seed: seed, log: log]

# Check on 10% of the labelled pool.
{check, fit} = Enum.split_with(records, &(:erlang.phash2(&1.name, 10) == 0))

worst = fn order, core ->
  order
  |> Enum.with_index(1)
  |> Enum.filter(&MapSet.member?(core, elem(&1, 0)))
  |> Enum.map(&elem(&1, 1))
  |> Enum.max()
end

by_score = fn scores ->
  scores |> Enum.with_index() |> Enum.sort_by(&(-elem(&1, 0))) |> Enum.map(&elem(&1, 1))
end

report =
  if check == [] or fit == [] do
    "no check split (#{length(records)} labelled problems)\n"
  else
    s = BiEncoder.score_fun(BiEncoder.train(fit, train_opts), names?)

    rankers = [
      {"SInE replay", & &1.sine},
      {"MePo replay", & &1.mepo},
      {"bi-encoder", fn r -> by_score.(s.(r, [])) end}
    ]

    rows =
      for {label, f} <- rankers do
        cells =
          Enum.map_join([8, 20, 32], " | ", fn m ->
            big = Enum.filter(check, &(tuple_size(&1.axioms) > MapSet.size(&1.core) + m))
            hit = Enum.count(big, fn r -> worst.(f.(r), r.core) <= MapSet.size(r.core) + m end)
            "#{hit}/#{length(big)}"
          end)

        "| #{label} | #{cells} |"
      end

    Enum.join(
      [
        "Check on #{length(check)} labelled pool problems (model trained on the other #{length(fit)}); labels are the axioms Astraea's proofs used.",
        "",
        "| Ranker | core+8 | core+20 | core+32 |",
        "|---|---|---|---|" | rows
      ],
      "\n"
    ) <> "\n"
  end

IO.puts(report)
if path = args[:report], do: File.write!(Path.expand(path), report)

final = BiEncoder.score_fun(BiEncoder.train(records, train_opts), names?)

targets = Enum.reject(pool, &MapSet.member?(solved, &1)) ++ test

ranks =
  Map.new(targets, fn name ->
    rec = load.(name)
    order = by_score.(final.(rec, []))
    {name, Enum.map(order, &elem(rec.axioms, &1).name)}
  end)

File.write!(Path.expand(Keyword.fetch!(args, :out_rank)), :erlang.term_to_binary(ranks))

log.(
  "ranked #{map_size(ranks)} problems (#{length(targets) - length(test)} unsolved pool, #{length(test)} test)"
)
