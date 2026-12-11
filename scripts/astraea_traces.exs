# Training traces for the learned clause evaluation (Astraea.Engine.ClauseModel).
#
#   mix run ../scripts/astraea_traces.exs --split train --proofs ~/tmp/train_proofs \
#     --out ~/tmp/traces/r0 [--model m.etf] [--own-ms 5000] [--recon-ms 10000] [--jobs 12]
#
# For every problem of the split, Astraea runs twice with `trace_given: true`:
#   own   - on the full problem (with --model, guided by that model: the DAgger step)
#   recon - on the unsat core of the E-HO or Vampire proof in --proofs
#           (`Astraea.External.Reconstruct.problem/3`)
# Every proof is LCF-checked by the prover. Each problem writes `<name>.etf` with
# its labelled given clauses, and `summary.csv` records both outcomes, so failed
# reconstructions (the external prover found a proof, Astraea did not) can be triaged.

alias Astraea.{Prover, TptpLower}
alias Astraea.External.Reconstruct
alias Astraea.Engine.ClauseModel

{args, _, _} =
  OptionParser.parse(System.argv(),
    strict: [
      split: :string,
      proofs: :string,
      out: :string,
      model: :string,
      own_ms: :integer,
      recon_ms: :integer,
      jobs: :integer,
      only: :string
    ]
  )

split = Keyword.get(args, :split, "train")
if String.contains?(split, "holdout"), do: raise("refusing the holdout split")

repo = Path.expand("..", File.cwd!())
manifests = Path.join(repo, "benchmarks/manifests")
root = Astraea.TptpCorpus.default_tptp_root()
proofs = args |> Keyword.get(:proofs, "~/tmp/train_proofs") |> Path.expand()
out = args |> Keyword.fetch!(:out) |> Path.expand()
File.mkdir_p!(out)
own_ms = Keyword.get(args, :own_ms, 5_000)
recon_ms = Keyword.get(args, :recon_ms, 10_000)
model = if path = args[:model], do: ClauseModel.load(Path.expand(path)), else: false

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

# The `goal_standard` strategy of the default portfolio.
strategy = [
  sine_limit: 55,
  inline_bridges: false,
  scoring_mode: :goal_directed,
  max_clause_lits: 8,
  max_clause_weight: 60
]

# Second reconstruction attempt when the first fails: deeper higher-order
# unification, primitive substitution and flex resolution without clause limits
# (rescued 12 of 54 saturated and 3 of 59 timed-out cores in round 0).
fallback =
  Keyword.merge(strategy,
    max_clause_lits: :infinity,
    max_clause_weight: :infinity,
    unify_depth: 4,
    unifier_count: 4,
    prim_subst: 2,
    flex_resolution: :all
  )

outcome = fn
  {:proved, steps, st} -> {"proved", st.iterations, length(steps), Map.get(st, :given_trace, [])}
  {:error, {:lcf_verification_failed, _, _}} -> {"lcf_failed", 0, 0, []}
  {:error, :empty_core} -> {"empty_core", 0, 0, []}
  {:error, reason} -> {"error:" <> String.slice(inspect(reason), 0, 40), 0, 0, []}
  {tag, st} when is_map(st) ->
    {"#{tag}#{if Map.get(st, :complete) == false, do: "_incomplete"}", st.iterations, 0, []}
  other -> {"other:" <> String.slice(inspect(other), 0, 40), 0, 0, []}
end

external_proof = fn name ->
  Enum.find_value(["E", "V"], fn tag ->
    file = Path.join(proofs, "#{tag}_#{name}.out")

    with true <- File.exists?(file),
         text = File.read!(file),
         true <- text =~ "SZS output start" do
      lines =
        text
        |> String.split("\n")
        |> Enum.drop_while(&(not String.contains?(&1, "SZS output start")))

      {tag, lines}
    else
      _ -> nil
    end
  end)
end

timed = fn fun ->
  t = System.monotonic_time(:millisecond)
  r = fun.()
  {r, System.monotonic_time(:millisecond) - t}
end

job = fn name ->
  path = Path.join(root, catalog[name])

  case TptpLower.from_file(path) do
    {:ok, lowered} ->
      opts = strategy ++ [trace_given: true, clause_model: model]

      {own, own_t} =
        timed.(fn -> outcome.(Prover.prove_lowered(lowered, opts ++ [timeout_ms: own_ms])) end)

      {teacher, recon, recon_t, core_size} =
        case external_proof.(name) do
          nil ->
            {"", {"no_proof", 0, 0, []}, 0, 0}

          {tag, lines} ->
            core = Reconstruct.core_names(lines)

            {r, t} =
              timed.(fn ->
                case outcome.(Reconstruct.problem(lowered, core, opts ++ [timeout_ms: recon_ms])) do
                  {"proved", _, _, _} = ok ->
                    ok

                  {status, _, _, _} = failed ->
                    fb_opts = Keyword.merge(opts, fallback) ++ [timeout_ms: div(recon_ms, 2)]

                    case outcome.(Reconstruct.problem(lowered, core, fb_opts)) do
                      {"proved", it, len, tr} -> {"proved_fallback(#{status})", it, len, tr}
                      _ -> failed
                    end
                end
              end)

            {tag, r, t, MapSet.size(core)}
        end

      {own_s, own_it, own_len, own_tr} = own
      {rec_s, rec_it, rec_len, rec_tr} = recon

      File.write!(
        Path.join(out, "#{name}.etf"),
        :erlang.term_to_binary(%{own: own_tr, recon: rec_tr})
      )

      [name, own_s, own_it, own_len, own_t, teacher, core_size, rec_s, rec_it, rec_len, recon_t,
       length(own_tr), length(rec_tr)]

    {:error, reason} ->
      [name, "parse_error:" <> String.slice(inspect(reason), 0, 30), 0, 0, 0, "", 0, "", 0, 0, 0, 0, 0]
  end
end

header =
  ~w(problem own own_iters own_len own_ms teacher core_size recon recon_iters recon_len recon_ms own_samples recon_samples)

summary = File.open!(Path.join(out, "summary.csv"), [:write, :utf8])
IO.write(summary, Enum.join(header, ",") <> "\n")

names
|> Task.async_stream(
  fn name ->
    try do
      job.(name)
    rescue
      e -> [name, "crash:" <> String.slice(Exception.message(e), 0, 40) |> String.replace(",", ";"), 0, 0, 0, "", 0, "", 0, 0, 0, 0, 0]
    end
  end,
  max_concurrency: Keyword.get(args, :jobs, 12),
  timeout: own_ms + recon_ms * 2 + 60_000,
  on_timeout: :kill_task,
  zip_input_on_exit: true,
  ordered: false
)
|> Stream.with_index(1)
|> Enum.each(fn
  {{:ok, row}, i} ->
    IO.write(summary, Enum.map_join(row, ",", &to_string/1) <> "\n")
    if rem(i, 50) == 0, do: IO.puts("#{i}/#{length(names)}")

  {{:exit, {name, reason}}, _i} ->
    IO.write(summary, "#{name},exit:#{inspect(reason) |> String.slice(0, 20)},0,0,0,,0,,0,0,0,0,0\n")
end)

File.close(summary)
IO.puts("done")
