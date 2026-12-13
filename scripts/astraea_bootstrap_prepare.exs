# Bootstrap step 1: per-problem candidate axioms and features
# (Notes/neural_relevance_design.md, "Bootstrap without an external oracle").
# Offline; reads problems only, proves nothing.
#
# Run with an Astraea release (no Mix needed) from the repo's astraea/ directory:
#   TPTP=<root> bin/astraea_release eval '
#     for f <- ~w(features baselines), do: Code.require_file("lib/astraea/relevance/#{f}.ex")
#     System.argv(["--list", "pool.txt", "--out", "prep"])
#     Code.eval_file("../scripts/astraea_bootstrap_prepare.exs")'
#
# Writes `<out>/<problem>.etf` with
#   %{name, conj: %{anon, name, syms}, hyps: [name],
#     axioms: [%{name, anon, name_f, syms, premise}], sine: [index], mepo: [index]}
# where `axioms` are the candidates of `Clausifier.premise_samples/1`
# (hypotheses and extracted definitions are always kept by the prover and are
# not ranked) and `sine` / `mepo` are the baseline rankings, best first.
# Problems that are already prepared are skipped.

alias Astraea.{Clausifier, TptpLower}
alias Astraea.Relevance.{Baselines, Features}

{args, _, _} =
  OptionParser.parse(System.argv(), strict: [list: :string, out: :string, jobs: :integer])

if String.contains?(args[:list], "holdout"), do: raise("refusing a holdout list")
root = Astraea.TptpCorpus.default_tptp_root()
out = Path.expand(Keyword.fetch!(args, :out))
File.mkdir_p!(out)
names = args[:list] |> File.read!() |> String.split()

path_of = fn name -> Path.join([root, "Problems", String.slice(name, 0, 3), name <> ".p"]) end

job = fn name ->
  target = Path.join(out, name <> ".etf")

  if File.exists?(target) do
    {name, :cached}
  else
    {:ok, lowered} = TptpLower.from_file(path_of.(name))
    arena = lowered.arena
    by_name = Map.new(lowered.axioms, fn {n, _role, id} -> {n, id} end)
    hyps = for {n, role, _} <- lowered.axioms, role in ["hypothesis", "assumption"], do: n
    hyp_ids = Enum.map(hyps, &Map.fetch!(by_name, &1))
    conj_ids = Enum.map(lowered.conjectures, &elem(&1, 1)) ++ hyp_ids
    {ca, cn} = Features.features(arena, conj_ids)

    axioms =
      lowered
      |> Clausifier.premise_samples()
      |> Enum.filter(fn {n, _} -> Map.has_key?(by_name, n) end)
      |> Enum.map(fn {n, pf} ->
        id = Map.fetch!(by_name, n)
        {a, nm} = Features.features(arena, [id])
        %{name: n, anon: a, name_f: nm, syms: Features.symbols(arena, [id]), premise: pf}
      end)

    conj = %{anon: ca, name: cn, syms: Features.symbols(arena, conj_ids)}

    rec = %{
      name: name,
      conj: conj,
      hyps: hyps,
      axioms: axioms,
      sine: Baselines.sine_rank(axioms),
      mepo: Baselines.mepo_rank(axioms, conj.syms)
    }

    File.write!(target, :erlang.term_to_binary(rec, compressed: 6))
    {name, length(axioms)}
  end
end

names
|> Task.async_stream(
  fn name ->
    try do
      job.(name)
    rescue
      e -> {name, {:error, Exception.message(e) |> String.slice(0, 120)}}
    end
  end,
  max_concurrency: Keyword.get(args, :jobs, 1),
  timeout: 900_000,
  on_timeout: :kill_task,
  zip_input_on_exit: true,
  ordered: false
)
|> Enum.each(fn
  {:ok, {name, {:error, msg}}} -> IO.puts("#{name}\terror\t#{msg}")
  {:ok, {name, n}} -> IO.puts("#{name}\t#{n}")
  {:exit, {name, reason}} -> IO.puts("#{name}\texit\t#{inspect(reason) |> String.slice(0, 60)}")
end)
