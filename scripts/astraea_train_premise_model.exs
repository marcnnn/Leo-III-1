# Trains Astraea.Engine.PremiseModel on data from scripts/astraea_premise_data.exs.
#
#   elixir scripts/astraea_train_premise_model.exs --out premise.etf DIR [--hidden 16] [--epochs 400]
#
# 10% of the problems are held out. For them the script reports, per selection
# size k of the portfolio strategies, the share of problems whose whole external
# unsat core is among the k selected axioms: with the model, and with the
# default SInE filter (axioms triggered within three layers, lightest first),
# counting only problems with more than k candidate axioms.

Mix.install([{:nx, "~> 1.0"}, {:exla, "~> 1.0"}])

for f <- ~w(clause_model premise_model),
    do: Code.require_file(Path.expand("../astraea/lib/astraea/engine/#{f}.ex", __DIR__))

alias Astraea.Engine.{ClauseModel, PremiseModel}

{args, dirs, _} =
  OptionParser.parse(System.argv(),
    strict: [out: :string, hidden: :integer, epochs: :integer, max_neg: :integer]
  )

Nx.global_default_backend(EXLA.Backend)
Nx.Defn.global_default_options(compiler: EXLA)
:rand.seed(:exsss, {1, 2, 3})
max_neg = Keyword.get(args, :max_neg, 200)

problems =
  dirs
  |> Enum.flat_map(&Path.wildcard(Path.join(Path.expand(&1), "*.etf")))
  |> Enum.map(&{Path.basename(&1, ".etf"), &1 |> File.read!() |> :erlang.binary_to_term()})
  |> Enum.filter(fn {_n, s} -> Enum.any?(s, &(elem(&1, 1) == 1)) and Enum.any?(s, &(elem(&1, 1) == 0)) end)

{valid, train} = Enum.split_with(problems, fn {name, _} -> :erlang.phash2(name, 10) == 0 end)

# Each problem weighs 1, half on its core axioms, half on the others.
samples =
  Enum.flat_map(train, fn {_n, s} ->
    {pos, neg} = Enum.split_with(s, &(elem(&1, 1) == 1))
    neg = neg |> Enum.shuffle() |> Enum.take(max_neg)
    Enum.map(pos, &{elem(&1, 0), 1, 0.5 / length(pos)}) ++ Enum.map(neg, &{elem(&1, 0), 0, 0.5 / length(neg)})
  end)

IO.puts("problems #{length(train)} train / #{length(valid)} valid, samples #{length(samples)}")

model =
  ClauseModel.train(samples,
    hidden: Keyword.get(args, :hidden, 16),
    epochs: Keyword.get(args, :epochs, 400),
    raw: PremiseModel.raw_range()
  )

# The default filter, replayed from the features: triggered (feature 12 is the
# "never triggered" flag) and lightest first (feature 0 is the log size).
sine_order = fn s ->
  s
  |> Enum.reject(fn {f, _} -> Enum.at(f, 12) == 1.0 end)
  |> Enum.sort_by(fn {f, _} -> hd(f) end)
end

model_order = fn s -> Enum.sort_by(s, fn {f, _} -> -ClauseModel.logit(model, f) end) end

# Whether the first k of `ordered` contain every core axiom of `s`.
covered = fn ordered, s, k ->
  core = Enum.count(s, &(elem(&1, 1) == 1))
  ordered |> Enum.take(k) |> Enum.count(&(elem(&1, 1) == 1)) == core
end

for k <- [16, 40, 55, 90] do
  big = Enum.filter(valid, fn {_n, s} -> length(s) > k end)
  m = Enum.count(big, fn {_n, s} -> covered.(model_order.(s), s, k) end)
  si = Enum.count(big, fn {_n, s} -> covered.(sine_order.(s), s, k) end)
  IO.puts("k=#{k}: #{length(big)} problems with more axioms, whole core kept: model #{m}, SInE #{si}")
end

out = Path.expand(Keyword.fetch!(args, :out))
ClauseModel.save(model, out)
IO.puts("saved #{out}")
