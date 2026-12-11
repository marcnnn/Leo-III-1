# Training data for the learned premise selection (Astraea.Engine.PremiseModel).
#
#   mix run ../scripts/astraea_premise_data.exs --split train --proofs ~/tmp/train_proofs \
#     --out ~/tmp/premise [--jobs 4]
#
# For every problem with an E-HO or Vampire proof in --proofs, the axioms the
# premise filter would rank get their features (`Astraea.Clausifier.premise_samples/2`)
# and label 1 when the external proof's unsat core names them. Writes one
# `<name>.etf` with `[{features, label}]` per problem.

alias Astraea.{Clausifier, TptpLower}
alias Astraea.External.Reconstruct

{args, _, _} =
  OptionParser.parse(System.argv(),
    strict: [split: :string, proofs: :string, out: :string, jobs: :integer, only: :string]
  )

split = Keyword.get(args, :split, "train")
if String.contains?(split, "holdout"), do: raise("refusing the holdout split")

repo = Path.expand("..", File.cwd!())
manifests = Path.join(repo, "benchmarks/manifests")
root = Astraea.TptpCorpus.default_tptp_root()
proofs = args |> Keyword.get(:proofs, "~/tmp/train_proofs") |> Path.expand()
out = args |> Keyword.fetch!(:out) |> Path.expand()
File.mkdir_p!(out)

names =
  case args[:only] do
    nil -> manifests |> Path.join("tptp_thf0_#{split}.txt") |> File.read!() |> String.split()
    list -> String.split(list, ",")
  end

catalog =
  manifests
  |> Path.join("thf_catalog.csv")
  |> File.stream!()
  |> Stream.drop(1)
  |> Map.new(fn line ->
    [name, _, _, rel | _] = String.split(line, ",")
    {name, rel}
  end)

core_of = fn name ->
  Enum.find_value(["E", "V"], fn tag ->
    file = Path.join(proofs, "#{tag}_#{name}.out")

    if File.exists?(file) and File.read!(file) =~ "SZS output start" do
      file
      |> File.read!()
      |> String.split("\n")
      |> Enum.drop_while(&(not String.contains?(&1, "SZS output start")))
      |> Reconstruct.core_names()
    end
  end)
end

names
|> Task.async_stream(
  fn name ->
    with core when core != nil <- core_of.(name),
         {:ok, lowered} <- TptpLower.from_file(Path.join(root, catalog[name])) do
      samples =
        for {ax, feats} <- Clausifier.premise_samples(lowered),
            do: {feats, if(MapSet.member?(core, ax), do: 1, else: 0)}

      File.write!(Path.join(out, "#{name}.etf"), :erlang.term_to_binary(samples))
      {name, length(samples), Enum.count(samples, &(elem(&1, 1) == 1))}
    else
      _ -> {name, 0, 0}
    end
  end,
  max_concurrency: Keyword.get(args, :jobs, 4),
  timeout: 120_000,
  on_timeout: :kill_task,
  zip_input_on_exit: true
)
|> Enum.reduce({0, 0, 0}, fn
  {:ok, {_n, s, p}}, {k, ss, ps} -> {k + 1, ss + s, ps + p}
  {:exit, _}, acc -> acc
end)
|> then(fn {k, s, p} -> IO.puts("problems #{k}, axioms #{s}, in core #{p}") end)
