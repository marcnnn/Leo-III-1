# Learned strategy selection: which of the wide strategies to run on a problem,
# from problem features alone (the "feel" of a problem).
#
#   elixir scripts/astraea_train_selector.exs --train train.csv --eval dev.csv \
#     [--features feats.csv] [--out selector.etf] [--hidden 16] [--epochs 400]
#
# The CSVs are per-strategy results of scripts/astraea_per_strategy.exs. A sample
# is (problem features ++ one-hot strategy) labelled 1 when the strategy proved
# the problem. Problems that every strategy proves or none proves carry no
# signal and are dropped from training. Problem features come from
# benchmarks/manifests/thf_catalog.csv, plus the columns of `--features` when
# given (problem first, numbers after).
#
# Evaluation on `--eval`, as in scripts/schedule_fit.py: k strategies share a
# budget of k * 2.5 s equally, and a problem counts as proved when one of them
# proved it within its slice. Compared are the fixed greedy schedule fitted on
# the training CSV, the model's top k per problem, the fixed first strategy plus
# the model's top k-1, and the per-problem oracle.

Mix.install([{:nx, "~> 1.0"}, {:exla, "~> 1.0"}])
Code.require_file(Path.expand("../astraea/lib/astraea/engine/clause_model.ex", __DIR__))
alias Astraea.Engine.ClauseModel

{args, _, _} =
  OptionParser.parse(System.argv(),
    strict: [train: :string, eval: :string, features: :string, out: :string, hidden: :integer,
             epochs: :integer, l2: :float, slice: :integer]
  )

Nx.global_default_backend(EXLA.Backend)
Nx.Defn.global_default_options(compiler: EXLA)

slice_ms = Keyword.get(args, :slice, 2_500)

# problem -> strategy -> ms of a proof (absent: not proved)
load = fn path ->
  path
  |> File.stream!()
  |> Stream.drop(1)
  |> Enum.reduce(%{}, fn line, acc ->
    [p, _status, _rating, s, result, ms | _] = String.split(String.trim(line), ",")
    acc = Map.put_new(acc, p, %{})

    if result == "proved" and ms != "",
      do: put_in(acc, [p, s], String.to_integer(ms)),
      else: acc
  end)
end

train = load.(args[:train])
eval = load.(args[:eval])
strategies = train |> Map.values() |> Enum.flat_map(&Map.keys/1) |> Enum.uniq() |> Enum.sort()
s_index = strategies |> Enum.with_index() |> Map.new()

# --- problem features ---------------------------------------------------------
catalog =
  Path.expand("../benchmarks/manifests/thf_catalog.csv", __DIR__)
  |> File.stream!()
  |> Stream.drop(1)
  |> Map.new(fn line ->
    [name, domain, spc, _rel, _status, _rating, includes, axioms | flags] =
      String.split(String.trim(line), ",")

    {name, %{domain: domain, spc: spc, includes: includes, axioms: axioms, flags: flags}}
  end)

extra =
  case args[:features] do
    nil ->
      %{}

    path ->
      path
      |> File.stream!()
      |> Stream.drop(1)
      |> Map.new(fn line ->
        [p | xs] = String.split(String.trim(line), ",")
        {p, Enum.map(xs, &elem(Float.parse(&1), 0))}
      end)
  end

n_extra = extra |> Map.values() |> List.first([]) |> length()
domains = catalog |> Map.values() |> Enum.map(& &1.domain) |> Enum.uniq() |> Enum.sort()
spc_tokens = catalog |> Map.values() |> Enum.flat_map(&String.split(&1.spc, "_")) |> Enum.uniq() |> Enum.sort()

num = fn s ->
  case Integer.parse(s) do
    {n, _} -> n
    :error -> 0
  end
end

problem_features = fn p ->
  c = Map.fetch!(catalog, p)
  toks = MapSet.new(String.split(c.spc, "_"))

  [:math.log(1 + num.(c.includes)), :math.log(1 + num.(c.axioms))] ++
    Enum.map(c.flags, &if(&1 == "True", do: 1.0, else: 0.0)) ++
    Enum.map(spc_tokens, &if(MapSet.member?(toks, &1), do: 1.0, else: 0.0)) ++
    Enum.map(domains, &if(&1 == c.domain, do: 1.0, else: 0.0)) ++
    Map.get(extra, p, List.duplicate(0.0, n_extra))
end

one_hot = fn s -> Enum.map(strategies, &if(&1 == s, do: 1.0, else: 0.0)) end

# --- training -----------------------------------------------------------------
informative =
  Enum.filter(train, fn {_p, proved} -> map_size(proved) in 1..(length(strategies) - 1) end)

samples =
  Enum.flat_map(informative, fn {p, proved} ->
    f = problem_features.(p)
    npos = map_size(proved)
    nneg = length(strategies) - npos

    Enum.map(strategies, fn s ->
      if Map.has_key?(proved, s),
        do: {f ++ one_hot.(s), 1, 0.5 / npos},
        else: {f ++ one_hot.(s), 0, 0.5 / nneg}
    end)
  end)

IO.puts(
  "train problems #{map_size(train)}, informative #{length(informative)}, " <>
    "samples #{length(samples)}, features #{length(hd(samples) |> elem(0))}"
)

model =
  ClauseModel.train(samples,
    hidden: Keyword.get(args, :hidden, 16),
    epochs: Keyword.get(args, :epochs, 400),
    l2: Keyword.get(args, :l2, 1.0e-3),
    raw: -1..-1
  )

if out = args[:out],
  do: ClauseModel.save(Map.merge(model, %{strategies: strategies, kind: :selector}), out)

rank = fn p ->
  f = problem_features.(p)
  Enum.sort_by(strategies, &(-ClauseModel.logit(model, f ++ one_hot.(&1))))
end

# --- evaluation ---------------------------------------------------------------
proved_by = fn table, p, picks, per ->
  Enum.any?(picks, fn s -> (ms = table[p][s]) && ms <= per end)
end

greedy = fn table, k, per ->
  Enum.reduce(1..k, [], fn _, chosen ->
    best =
      (strategies -- chosen)
      |> Enum.max_by(fn s ->
        Enum.count(table, fn {p, _} -> proved_by.(table, p, [s | chosen], per) end)
      end)

    chosen ++ [best]
  end)
end

count = fn pick_fun, per ->
  Enum.count(eval, fn {p, _} -> proved_by.(eval, p, pick_fun.(p), per) end)
end

IO.puts("\neval problems #{map_size(eval)}; budget k * #{slice_ms} ms, each strategy #{slice_ms} ms")
IO.puts("k  fixed  model  fixed+model  oracle   (fixed schedule from the training CSV)")

for k <- [1, 2, 3, 4, 6] do
  fixed = greedy.(train, k, slice_ms)
  ranked = Map.new(Map.keys(eval), &{&1, rank.(&1)})
  model_k = count.(&Enum.take(ranked[&1], k), slice_ms)
  hybrid = count.(&Enum.uniq([hd(fixed) | Enum.take(ranked[&1], k)]) |> Enum.take(k), slice_ms)
  oracle = Enum.count(eval, fn {_p, proved} -> map_size(proved) > 0 end)

  IO.puts(
    "#{k}  #{String.pad_leading("#{count.(fn _ -> fixed end, slice_ms)}", 5)}  " <>
      "#{String.pad_leading("#{model_k}", 5)}  #{String.pad_leading("#{hybrid}", 11)}  " <>
      "#{String.pad_leading("#{oracle}", 6)}   #{Enum.join(fixed, " ")}"
  )
end
