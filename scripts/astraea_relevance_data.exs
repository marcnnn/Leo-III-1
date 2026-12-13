# Dataset for the neural relevance prototype (Notes/neural_relevance_design.md).
# Offline only; the prover is not touched.
#
#   mix run ../scripts/astraea_relevance_data.exs --split train --proofs ~/tmp/train_proofs \
#     --out ~/tmp/relevance [--jobs 4] [--only A,B]
#
# For every problem with an E-HO or Vampire proof in --proofs, writes `<name>.etf`:
#
#   %{name, conj: %{anon, name, syms},
#     axioms: [%{name, anon, name_f, syms, premise, label}],
#     steps: [[axiom index]]}
#
# `anon` / `name_f` are the sparse features of `Astraea.Relevance.Features`,
# `premise` the `Astraea.Engine.PremiseModel` features of the same axiom (for a
# fair comparison), `label` 1 when the external unsat core names the axiom.
# `steps` orders the core axioms by when the external proof first combines them
# with another clause (an inference with two or more parents): a cheap stand-in
# for "the proof state at step t" until Astraea traces record axiom ancestry.
# Candidates are the axioms `Clausifier.premise_samples/1` ranks (hypotheses and
# extracted definitions excluded), so all baselines rank the same set.

alias Astraea.{Clausifier, TptpLower}
alias Astraea.External.Reconstruct
alias Astraea.Relevance.Features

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

proof_lines = fn name ->
  Enum.find_value(["E", "V"], fn tag ->
    file = Path.join(proofs, "#{tag}_#{name}.out")

    if File.exists?(file) and File.read!(file) =~ "SZS output start" do
      file
      |> File.read!()
      |> String.split("\n")
      |> Enum.drop_while(&(not String.contains?(&1, "SZS output start")))
      |> Enum.take_while(&(not String.contains?(&1, "SZS output end")))
    end
  end)
end

# Usage time of each input formula: index of the first proof line with >= 2
# parents whose ancestors include it (fallback: first line reaching it at all).
usage_order = fn lines ->
  head_re = ~r/^\s*(?:thf|tff|fof|cnf|tcf)\(\s*('(?:[^'\\]|\\.)*'|[A-Za-z0-9_]+)\s*,/
  file_re = ~r/file\([^,]*,\s*('(?:[^'\\]|\\.)*'|[A-Za-z0-9_]+)\s*\)/
  tok_re = ~r/[A-Za-z0-9_]+/

  # TSTP lines can wrap; join them into one formula per entry.
  entries =
    lines
    |> Enum.reject(&String.starts_with?(String.trim_leading(&1), "%"))
    |> Enum.join("\n")
    |> String.split(~r/\)\.\s*\n/)

  {_, first_multi, first_any, _} =
    Enum.reduce(entries, {%{}, %{}, %{}, 0}, fn entry, {anc, multi, any, i} ->
      entry = String.replace(entry, "\n", " ")

      case Regex.run(head_re, entry, capture: :all_but_first) do
        [lname] ->
          src_at =
            [
              :binary.match(entry, "inference("),
              :binary.match(entry, "file("),
              :binary.match(entry, "introduced(")
            ]
            |> Enum.flat_map(fn
              {pos, _} -> [pos]
              :nomatch -> []
            end)
            |> Enum.min(fn -> byte_size(entry) end)

          src = binary_part(entry, src_at, byte_size(entry) - src_at)

          inputs =
            Regex.scan(file_re, src, capture: :all_but_first)
            |> Enum.map(fn [n] -> String.trim(n, "'") end)

          parents =
            Regex.scan(tok_re, src)
            |> Enum.map(&hd/1)
            |> Enum.filter(&(Map.has_key?(anc, &1) and &1 != lname))
            |> Enum.uniq()

          mine =
            Enum.reduce(parents, MapSet.new(inputs), &MapSet.union(Map.fetch!(anc, &1), &2))

          any = Enum.reduce(mine, any, &Map.put_new(&2, &1, i))

          multi =
            if length(parents) >= 2,
              do: Enum.reduce(mine, multi, &Map.put_new(&2, &1, i)),
              else: multi

          {Map.put(anc, lname, mine), multi, any, i + 1}

        _ ->
          {anc, multi, any, i}
      end
    end)

  Map.merge(first_any, first_multi)
end

job = fn name ->
  with lines when lines != nil <- proof_lines.(name),
       {:ok, lowered} <- TptpLower.from_file(Path.join(root, catalog[name])) do
    core = Reconstruct.core_names(lines)
    time = usage_order.(lines)
    arena = lowered.arena
    by_name = Map.new(lowered.axioms, fn {n, _role, id} -> {n, id} end)
    premise = Clausifier.premise_samples(lowered)

    hyps =
      for {_n, role, id} <- lowered.axioms, role in ["hypothesis", "assumption"], do: id

    conj_ids = Enum.map(lowered.conjectures, &elem(&1, 1)) ++ hyps
    {ca, cn} = Features.features(arena, conj_ids)

    axioms =
      premise
      |> Enum.filter(fn {n, _} -> Map.has_key?(by_name, n) end)
      |> Enum.map(fn {n, pf} ->
        id = Map.fetch!(by_name, n)
        {a, nm} = Features.features(arena, [id])

        %{
          name: n,
          anon: a,
          name_f: nm,
          syms: Features.symbols(arena, [id]),
          premise: pf,
          label: if(MapSet.member?(core, n), do: 1, else: 0)
        }
      end)

    steps =
      axioms
      |> Enum.with_index()
      |> Enum.filter(fn {ax, _} -> ax.label == 1 end)
      |> Enum.group_by(fn {ax, _} -> Map.get(time, ax.name, :infinity) end, &elem(&1, 1))
      |> Enum.sort_by(&elem(&1, 0))
      |> Enum.map(&elem(&1, 1))

    rec = %{
      name: name,
      conj: %{anon: ca, name: cn, syms: Features.symbols(arena, conj_ids)},
      axioms: axioms,
      steps: steps
    }

    File.write!(Path.join(out, "#{name}.etf"), :erlang.term_to_binary(rec, compressed: 6))
    {name, length(axioms), Enum.count(axioms, &(&1.label == 1)), length(steps)}
  else
    nil ->
      {name, 0, 0, 0}

    other ->
      IO.puts("#{name}: skipped #{inspect(other) |> String.slice(0, 100)}")
      {name, 0, 0, 0}
  end
end

names
|> Task.async_stream(
  fn name ->
    try do
      job.(name)
    rescue
      e ->
        IO.puts("#{name}: #{Exception.message(e) |> String.slice(0, 120)}")
        {name, 0, 0, 0}
    end
  end,
  max_concurrency: Keyword.get(args, :jobs, 4),
  timeout: 180_000,
  on_timeout: :kill_task,
  zip_input_on_exit: true,
  ordered: false
)
|> Stream.with_index(1)
|> Enum.reduce({0, 0, 0}, fn
  {{:ok, {_n, a, p, _s}}, i}, {k, aa, pp} ->
    if rem(i, 100) == 0, do: IO.puts("#{i}/#{length(names)}")
    {k + if(a > 0, do: 1, else: 0), aa + a, pp + p}

  {{:exit, {n, r}}, _i}, acc ->
    IO.puts("#{n}: exit #{inspect(r) |> String.slice(0, 40)}")
    acc
end)
|> then(fn {k, a, p} -> IO.puts("problems #{k}, candidate axioms #{a}, in core #{p}") end)
