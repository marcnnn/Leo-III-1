# Trains Astraea.Engine.ClauseModel on traces from scripts/astraea_traces.exs.
#
#   elixir scripts/astraea_train_clause_model.exs --out model.etf DIR [DIR ...]
#     [--hidden 16] [--epochs 400] [--max-neg 40] [--min-given 10]
#
# Standalone (Mix.install) so it can use EXLA without adding it to Astraea's
# dependencies; the model module is loaded from the source tree. Each problem
# contributes its own-run and reconstruction traces; per problem at most
# --max-neg negatives per positive are kept (a random subset); see `prepare`
# for the weighting. 10% of the problems are held out to report the loss
# and the ranking accuracy (positive given clause scored above a negative one of
# the same problem).

Mix.install([{:nx, "~> 1.0"}, {:exla, "~> 1.0"}])

Code.require_file(Path.expand("../astraea/lib/astraea/engine/clause_model.ex", __DIR__))
alias Astraea.Engine.ClauseModel

{args, dirs, _} =
  OptionParser.parse(System.argv(),
    strict: [out: :string, hidden: :integer, epochs: :integer, max_neg: :integer, lr: :float, min_given: :integer, l2: :float]
  )

Nx.global_default_backend(EXLA.Backend)
Nx.Defn.global_default_options(compiler: EXLA)
:rand.seed(:exsss, {1, 2, 3})

max_neg = Keyword.get(args, :max_neg, 40)

problems =
  dirs
  |> Enum.flat_map(&Path.wildcard(Path.join(Path.expand(&1), "*.etf")))
  |> Enum.map(fn file ->
    %{own: own, recon: recon} = file |> File.read!() |> :erlang.binary_to_term()
    {Path.basename(file, ".etf"), own ++ recon}
  end)
  |> Enum.reject(fn {_n, samples} -> Enum.all?(samples, &(elem(&1, 1) == 0)) end)
  # A problem traced in several rounds counts once per round; that is intended
  # (DAgger aggregation), but keep the split by problem name.
  |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))
  |> Enum.map(fn {name, lists} -> {name, Enum.concat(lists)} end)

{valid, train} = Enum.split_with(problems, fn {name, _} -> :erlang.phash2(name, 10) == 0 end)

# Each problem has the same total weight, split evenly between its positive and
# negative given clauses, so long searches on hard problems are not drowned out
# by the many short ones. Traces with fewer than --min-given clauses are skipped.
min_given = Keyword.get(args, :min_given, 10)

prepare = fn probs ->
  Enum.flat_map(probs, fn {_name, samples} ->
    {pos, neg} = Enum.split_with(samples, &(elem(&1, 1) == 1))
    neg = neg |> Enum.shuffle() |> Enum.take(max(length(pos), 1) * max_neg)

    if length(pos) + length(neg) < min_given or pos == [] or neg == [] do
      []
    else
      Enum.map(pos, &{elem(&1, 0), 1, 0.5 / length(pos)}) ++
        Enum.map(neg, &{elem(&1, 0), 0, 0.5 / length(neg)})
    end
  end)
end

train_s = prepare.(train)
valid_s = prepare.(valid)

IO.puts(
  "problems #{length(train)} train / #{length(valid)} valid, samples #{length(train_s)} " <>
    "(#{Enum.count(train_s, &(elem(&1, 1) == 1))} positive)"
)

{t, model} =
  :timer.tc(fn ->
    ClauseModel.train(train_s,
      hidden: Keyword.get(args, :hidden, 16),
      epochs: Keyword.get(args, :epochs, 400),
      lr: Keyword.get(args, :lr, 0.01),
      l2: Keyword.get(args, :l2, 1.0e-4)
    )
  end)

# Pairwise ranking accuracy within each validation problem.
rank_acc = fn probs ->
  {ok, all} =
    Enum.reduce(probs, {0, 0}, fn {_n, samples}, {ok, all} ->
      scored = Enum.map(samples, fn {f, l} -> {ClauseModel.logit(model, f), l} end)
      {pos, neg} = Enum.split_with(scored, &(elem(&1, 1) == 1))
      neg = Enum.take(Enum.shuffle(neg), 200)
      for {p, _} <- pos, {q, _} <- neg, reduce: {ok, all} do
        {o, a} -> {if(p > q, do: o + 1, else: o), a + 1}
      end
    end)

  ok / max(all, 1)
end

IO.puts("trained in #{div(t, 1_000_000)} s")
IO.puts("loss train #{Float.round(ClauseModel.loss(model, train_s), 4)} valid #{Float.round(ClauseModel.loss(model, valid_s), 4)}")
IO.puts("pairwise ranking accuracy valid #{Float.round(rank_acc.(valid), 4)} train #{Float.round(rank_acc.(Enum.take(train, 200)), 4)}")

out = Path.expand(Keyword.fetch!(args, :out))
ClauseModel.save(model, out)
IO.puts("saved #{out}")
