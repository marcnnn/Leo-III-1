# Oracle lemmas: how much would perfect lemma proposals help Astraea?
#
# For every problem with an E proof (`<proofs>/E_<problem>.out`), the derived
# formulas of the proof that follow from the assumptions alone (role `plain`, not
# depending on the negated conjecture), use only the problem's own symbols (no
# Skolem or definition symbols of E) and come from at least one real inference
# (not clausification alone) are proposed as lemmas to `Astraea.Lemmas.prove/2`.
# Each problem runs twice with the same strategy and total time: without lemmas
# and with them. Refuses the holdout split.
#
#   mix run ../scripts/oracle_lemmas.exs --split dev --proofs ~/tmp/gap_proofs \
#     --out oracle.csv [--timeout 10000] [--lemma-ms 1000] [--max-lemmas 12] [--jobs 10]

alias Astraea.{Lemmas, Prover, TptpCorpus, TptpLower}

{args, _, _} =
  OptionParser.parse(System.argv(),
    strict: [split: :string, proofs: :string, out: :string, timeout: :integer,
             lemma_ms: :integer, max_lemmas: :integer, jobs: :integer, only: :string]
  )

split = Keyword.get(args, :split, "dev")
if String.contains?(split, "holdout"), do: raise("refusing the holdout split")
proofs = Path.expand(Keyword.fetch!(args, :proofs))
timeout = Keyword.get(args, :timeout, 10_000)
lemma_ms = Keyword.get(args, :lemma_ms, 1_000)
max_lemmas = Keyword.get(args, :max_lemmas, 12)
jobs = Keyword.get(args, :jobs, 10)
root = TptpCorpus.default_tptp_root()
catalog = TptpCorpus.load_catalog_map()

# The `goal_standard` strategy of the default portfolio.
strategy = [
  sine_limit: 55,
  inline_bridges: false,
  scoring_mode: :goal_directed,
  max_clause_lits: 8,
  max_clause_weight: 60
]

clausification =
  ~w(apply_def fof_simplification split_conjunct fof_nnf variable_rename shift_quantors
     skolemize distribute split_equiv assume_negation dynamic_cnf lift_lambdas fool_unroll cn)

line_re = ~r/^thf\(([^,]+),\s*plain,\s*(.*),\s*(inference\(.*)\)\.\s*$/

lemmas_of = fn path ->
  path
  |> File.read!()
  |> String.split("\n")
  |> Enum.drop_while(&(not String.contains?(&1, "SZS output start")))
  |> Enum.flat_map(fn line ->
    case Regex.run(line_re, line, capture: :all_but_first) do
      [_name, formula, annotation] ->
        rules = Regex.scan(~r/inference\((\w+)/, annotation, capture: :all_but_first) |> List.flatten()

        if Enum.any?(rules, &(&1 not in clausification)) and
             not Regex.match?(~r/\b(esk|epred)\d+_\d+\b/, formula),
           do: [formula],
           else: []

      _ ->
        []
    end
  end)
  |> Enum.uniq()
  |> Enum.take(-max_lemmas)
end

names =
  case args[:only] do
    nil ->
      proofs
      |> Path.join("E_*.out")
      |> Path.wildcard()
      |> Enum.filter(&String.contains?(File.read!(&1), "SZS output start"))
      |> Enum.map(&(&1 |> Path.basename(".out") |> String.replace_prefix("E_", "")))

    list ->
      String.split(list, ",")
  end

manifest =
  Path.expand("../benchmarks/manifests/tptp_thf0_#{split}.txt", __DIR__)
  |> File.read!()
  |> String.split()
  |> MapSet.new()

names = Enum.filter(names, &MapSet.member?(manifest, &1))
IO.puts("#{length(names)} problems")

tag = fn
  {:proved, _, _} -> "proved"
  {t, _} when is_atom(t) -> Atom.to_string(t)
  other -> inspect(other) |> String.slice(0, 40) |> String.replace(",", ";")
end

timed = fn f ->
  t0 = System.monotonic_time(:millisecond)
  r = f.()
  {r, System.monotonic_time(:millisecond) - t0}
end

rows =
  names
  |> Task.async_stream(
    fn p ->
      path = Path.join(root, catalog[p].rel_path)
      lemmas = lemmas_of.(Path.join(proofs, "E_#{p}.out"))

      {base, base_ms} =
        timed.(fn ->
          case TptpLower.from_file(path, tptp_root: root) do
            {:ok, low} -> Prover.prove_lowered(low, strategy ++ [timeout_ms: timeout])
            err -> err
          end
        end)

      {with_l, with_ms, valid, proved} =
        case Lemmas.lower_valid(path, lemmas, tptp_root: root) do
          {:ok, low, rejected} ->
            {{res, results}, ms} =
              timed.(fn -> Lemmas.prove(low, strategy ++ [timeout_ms: timeout, lemma_ms: lemma_ms]) end)

            {res, ms, length(lemmas) - rejected, Enum.count(results, &(elem(&1, 1) == :proved))}

          err ->
            {err, 0, 0, 0}
        end

      Enum.join([p, length(lemmas), valid, proved, tag.(base), base_ms, tag.(with_l), with_ms], ",")
    end,
    max_concurrency: jobs,
    ordered: false,
    timeout: timeout * 3 + 120_000,
    on_timeout: :kill_task
  )
  |> Enum.map(fn
    {:ok, row} -> row
    {:exit, _} -> "killed,,,,,,,"
  end)

File.write!(
  Keyword.fetch!(args, :out),
  "problem,lemmas,valid,proved_lemmas,base,base_ms,with_lemmas,with_ms\n" <> Enum.join(rows, "\n") <> "\n"
)

fields = Enum.map(rows, &String.split(&1, ","))
IO.puts("proved without lemmas #{Enum.count(fields, &(Enum.at(&1, 4) == "proved"))}, " <>
  "with #{Enum.count(fields, &(Enum.at(&1, 6) == "proved"))}")
