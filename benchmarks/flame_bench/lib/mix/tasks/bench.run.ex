defmodule Mix.Tasks.Bench.Run do
  @shortdoc "Runs Leo-III and Astraea on TPTP manifests through FLAME on SLURM"
  @moduledoc """
      mix bench.run --manifests tptp_thf0_smoke,tptp_thf_csa_sat \\
        --configs stock,e --timeout 60 --repeats 3 --nodes 4 --slots 8 \\
        --constraint E5-2690v4 --out ~/bench/results/dev_60s

  Options (defaults in `FlameBench.defaults/0`):

    * `--manifests` names in `benchmarks/manifests/` (without `.txt`) or file paths
    * `--provers` `leo3,astraea` (any other name is a build in `tools/<name>`);
      `--configs` `stock`, `e` (`--atp e=...`), and for Astraea `e_trust`
      (`--trust-external`) and `e_clauses` (`--atp-input clauses`)
    * `--timeout` the provers' `-t` in seconds; `--grace` seconds until the kill
    * `--repeats` runs of every problem; `--limit` only the first N problems
    * `--nodes` SLURM jobs at most; `--slots` problems at once per job, one core each
    * `--mem-per-slot`, `--partition`, `--constraint`, `--exclusive`, `--walltime`
    * `--boot-timeout-min` how long a job may wait in the queue
    * `--local` runs on this machine with `FLAME.LocalBackend` (for testing)
    * `--out` results directory; running again with the same `--out` resumes
    * `--no-outputs` keeps only `results.jsonl`, not the gzipped prover outputs

  Binaries: `$BENCH_LEO3`, `$BENCH_ASTRAEA`, `$BENCH_EPROVER`, `$TPTP`.
  """
  use Mix.Task

  @switches [
    manifests: :string,
    provers: :string,
    configs: :string,
    timeout: :integer,
    grace: :integer,
    repeats: :integer,
    limit: :integer,
    nodes: :integer,
    slots: :integer,
    mem_per_slot: :string,
    partition: :string,
    constraint: :string,
    exclusive: :boolean,
    walltime: :string,
    boot_timeout_min: :integer,
    local: :boolean,
    out: :string,
    outputs: :boolean
  ]

  @lists [:manifests, :provers, :configs]

  @impl true
  def run(argv) do
    {parsed, [], []} = OptionParser.parse(argv, strict: @switches)

    opts =
      Map.new(parsed, fn
        {key, value} when key in @lists -> {key, String.split(value, ",", trim: true)}
        pair -> pair
      end)

    Mix.Task.run("app.start")
    unless opts[:local], do: start_distribution()
    FlameBench.run(opts)
  end

  # The runners reach the parent at its InfiniBand address, like the
  # backend's job script does for the runners.
  defp start_distribution do
    unless Node.alive?() do
      System.cmd("epmd", ["-daemon"])

      host =
        System.get_env("SLURM_FLAME_HOST") ||
          raise "set SLURM_FLAME_HOST to this node's address (see run.sh)"

      {:ok, _} = Node.start(:"flame_bench_#{System.pid()}@#{host}", :longnames)
      Node.set_cookie(:crypto.strong_rand_bytes(18) |> Base.url_encode64() |> String.to_atom())
    end
  end
end
