# Bootstrap step 2: prove problems with Astraea, on the whole problem or on
# premise slices, and record which candidate axioms each proof used
# (Notes/neural_relevance_design.md, "Bootstrap without an external oracle").
#
# Run with an Astraea release from the repo's astraea/ directory:
#   TPTP=<root> bin/astraea_release eval '
#     System.argv(["--list", "chunk.txt", "--prep", "prep", "--source", "sine", ...])
#     Code.eval_file("../scripts/astraea_bootstrap_prove.exs")'
#
# Options:
#   --list FILE      problems, one per line
#   --prep DIR       output of astraea_bootstrap_prepare.exs
#   --source S       full | sine | mepo | model
#                      full: the default 1-core schedule on the whole problem
#                      otherwise: slices of the top k candidates of that ranking
#   --rank FILE      for --source model: term_to_binary map problem => [axiom name]
#   --ks 8,16,32,64  slice sizes; "u64" adds a slice of the top 64 plus every
#                    candidate the SInE filter triggers (layer 1-3)
#   --budget MS      total time per problem, split evenly over the slices (20000)
#   --minimize       after a proof, re-prove on the used axioms alone (a quarter
#                    of a slice's time) and keep the smaller premise set
#   --tag T          label written into every row (e.g. r0, r1, ctl1)
#   --out FILE       JSON lines, appended
#
# Every proof is checked by `Astraea.ProofChecker` inside the prover. A
# saturation on a slice is not a counter-model of the problem and is recorded
# as "slice_saturated", never as CounterSatisfiable. Candidates outside the
# slice are dropped; every other axiom (hypotheses, definitions) is kept.

alias Astraea.{Schedule, TptpLower, Tstp}
alias Astraea.External.Reconstruct

{args, _, _} =
  OptionParser.parse(System.argv(),
    strict: [
      list: :string,
      prep: :string,
      source: :string,
      rank: :string,
      ks: :string,
      budget: :integer,
      minimize: :boolean,
      tag: :string,
      out: :string
    ]
  )

if String.contains?(args[:list], "holdout"), do: raise("refusing a holdout list")
root = Astraea.TptpCorpus.default_tptp_root()
prep = Path.expand(Keyword.fetch!(args, :prep))
source = Keyword.get(args, :source, "full")
budget = Keyword.get(args, :budget, 20_000)
tag = Keyword.get(args, :tag, source)
minimize? = Keyword.get(args, :minimize, false)
out = Path.expand(Keyword.fetch!(args, :out))
names = args[:list] |> File.read!() |> String.split()
ks = args |> Keyword.get(:ks, "8,16,32,64") |> String.split(",")
ranks = if f = args[:rank], do: f |> File.read!() |> :erlang.binary_to_term(), else: %{}

path_of = fn name -> Path.join([root, "Problems", String.slice(name, 0, 3), name <> ".p"]) end

# Candidate names in ranked order for this problem and source.
ranking = fn rec ->
  names_of = fn idx -> Enum.map(idx, &Enum.at(rec.axioms, &1).name) end

  case source do
    "sine" -> names_of.(rec.sine)
    "mepo" -> names_of.(rec.mepo)
    "model" -> Map.get(ranks, rec.name) || raise("no model ranking for #{rec.name}")
  end
end

sine_triggered = fn rec ->
  for a <- rec.axioms, Astraea.Relevance.Baselines.sine_layer(a) <= 3, do: a.name
end

restrict = fn lowered, candidates, keep ->
  axioms =
    Enum.filter(lowered.axioms, fn {n, _role, _id} ->
      not MapSet.member?(candidates, n) or MapSet.member?(keep, n)
    end)

  %{lowered | axioms: axioms}
end

used_axioms = fn lowered, steps, stats, candidates, name ->
  try do
    lowered
    |> Tstp.derivation(steps, stats, problem: name)
    |> String.split("\n")
    |> Reconstruct.core_names()
    |> MapSet.intersection(candidates)
  rescue
    _ -> nil
  end
end

attempt = fn lowered, ms ->
  t = System.monotonic_time(:millisecond)
  r = Schedule.prove_lowered(lowered, timeout_ms: ms, cores: 1)
  {r, System.monotonic_time(:millisecond) - t}
end

job = fn name ->
  rec = Path.join(prep, name <> ".etf") |> File.read!() |> :erlang.binary_to_term()
  {:ok, lowered} = TptpLower.from_file(path_of.(name))
  candidates = MapSet.new(rec.axioms, & &1.name)

  slices =
    if source == "full" do
      [{"full", nil}]
    else
      order = ranking.(rec)

      Enum.map(ks, fn
        "u" <> k ->
          {"u" <> k, MapSet.new(Enum.take(order, String.to_integer(k)) ++ sine_triggered.(rec))}

        k ->
          {k, MapSet.new(Enum.take(order, String.to_integer(k)))}
      end)
    end

  per_slice = div(budget, length(slices))

  {result, spent} =
    Enum.reduce_while(slices, {nil, 0}, fn {label, keep}, {_, spent} ->
      problem = if keep, do: restrict.(lowered, candidates, keep), else: lowered
      {r, ms} = attempt.(problem, per_slice)

      case r do
        {:proved, steps, stats} ->
          {:halt, {{:proved, label, problem, steps, stats}, spent + ms}}

        other ->
          status =
            cond do
              keep != nil and is_tuple(other) and
                  elem(other, 0) in [:counter_satisfiable, :satisfiable, :saturated] ->
                "slice_saturated"

              is_tuple(other) ->
                to_string(elem(other, 0))

              true ->
                inspect(other)
            end

          {:cont, {{:failed, status}, spent + ms}}
      end
    end)

  case result do
    {:proved, label, problem, steps, stats} ->
      used = used_axioms.(problem, steps, stats, candidates, name)

      used =
        if minimize? and used != nil and MapSet.size(used) > 0 do
          small = restrict.(lowered, candidates, used)

          case attempt.(small, max(div(per_slice, 4), 1_000)) do
            {{:proved, s2, st2}, _} ->
              u2 = used_axioms.(small, s2, st2, candidates, name)
              if u2 != nil and MapSet.size(u2) < MapSet.size(used), do: u2, else: used

            _ ->
              used
          end
        else
          used
        end

      %{
        problem: name,
        tag: tag,
        source: source,
        status: "proved",
        slice: label,
        ms: spent,
        candidates: MapSet.size(candidates),
        used: if(used, do: MapSet.to_list(used), else: nil)
      }

    {:failed, status} ->
      %{
        problem: name,
        tag: tag,
        source: source,
        status: status,
        slice: nil,
        ms: spent,
        candidates: MapSet.size(candidates),
        used: nil
      }
  end
end

File.mkdir_p!(Path.dirname(out))

for name <- names do
  # A hard stop in case a slice overruns its deadline (lowering, proof printing).
  task =
    Task.async(fn ->
      try do
        job.(name)
      rescue
        e ->
          msg = e |> Exception.message() |> String.slice(0, 120)
          %{problem: name, tag: tag, source: source, status: "error: " <> msg}
      end
    end)

  row =
    case Task.yield(task, 2 * budget + 60_000) || Task.shutdown(task, :brutal_kill) do
      {:ok, row} -> row
      _ -> %{problem: name, tag: tag, source: source, status: "killed", ms: 2 * budget + 60_000}
    end

  File.write!(out, Jason.encode!(row) <> "\n", [:append])
end
