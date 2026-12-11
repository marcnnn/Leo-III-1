defmodule FlameBench do
  @moduledoc """
  Leo-III vs Astraea on a SLURM cluster, with FLAME runners as SLURM jobs.

  This VM is the parent: it reads the manifests, queues one FLAME call per
  (problem, repeat) and appends the rows each call returns to
  `<out>/results.jsonl` (`FlameBench.Results`). Each runner is one SLURM job of
  `--slots` physical cores that runs up to `--slots` problems at once, one per
  core (`FlameBench.Job`, `FlameBench.Cores`). The provers run as their command
  line binaries, never inside the runner VM, so both pay their own start-up.

  The parent must run inside the cluster (it calls `sbatch`, and the runners
  connect back to it over Erlang distribution), from a directory on the shared
  file system: the backend writes `flame_auto.sh` there and the job inherits the
  parent's environment (`sbatch --export=ALL`), asdf versions included. See
  `run.sh` for Allegro.
  """
  require Logger

  alias FlameBench.{Job, Results}

  @defaults %{
    manifests: ["tptp_thf0_smoke"],
    provers: ["leo3", "astraea"],
    configs: ["stock"],
    timeout: 60,
    grace: 10,
    repeats: 1,
    nodes: 2,
    slots: 8,
    mem_per_slot: "4G",
    partition: "small",
    constraint: nil,
    exclusive: false,
    walltime: "12:00:00",
    boot_timeout_min: 240,
    local: false,
    limit: nil,
    outputs: true
  }

  def defaults, do: @defaults

  def run(opts) do
    opts = Map.merge(@defaults, opts) |> with_paths()
    File.mkdir_p!(Path.join(opts.out, "slurm"))
    write_meta(opts)

    tasks = tasks(opts)
    done = Results.done_keys(opts.out)
    todo = Enum.reject(tasks, fn t -> Enum.all?(t.runs, &MapSet.member?(done, key(t, &1))) end)

    Logger.info("#{length(tasks)} problem runs, #{length(todo)} to do, results in #{opts.out}")

    {:ok, _} = Supervisor.start_link([pool_spec(opts)], strategy: :one_for_one)

    todo
    |> Task.async_stream(&call/1,
      max_concurrency: if(opts.local, do: opts.slots, else: opts.nodes * opts.slots),
      timeout: :infinity,
      ordered: false
    )
    |> Stream.with_index(1)
    |> Enum.each(fn
      {{:ok, {:ok, rows}}, i} ->
        Results.append(opts.out, rows)
        summary = Enum.map_join(rows, " ", &"#{&1.prover}/#{&1.config}=#{&1.status}")
        Logger.info("[#{i}/#{length(todo)}] #{hd(rows).problem} #{summary}")

      {{:ok, {:error, task, reason}}, i} ->
        Logger.error("[#{i}/#{length(todo)}] #{task.problem} failed: #{inspect(reason)}")
    end)
  end

  defp call(task) do
    {:ok, FLAME.call(FlameBench.Pool, fn -> Job.run(task) end, timeout: :infinity)}
  catch
    kind, reason -> {:error, task, {kind, reason}}
  end

  # Leo-III has no `--trust-external` or `--atp-input`.
  @doc false
  def config?("leo3", config), do: config in ["stock", "e"]

  def config?(reference, config) when reference in ["eprover_ho", "zipperposition"],
    do: config == "stock"

  def config?(_astraea, _config), do: true

  defp key(task, run), do: {task.problem, run.prover, run.config, task.repeat}

  defp tasks(opts) do
    runs =
      for prover <- opts.provers,
          config <- opts.configs,
          config?(prover, config),
          do: %{prover: prover, config: config}

    problems =
      opts.manifests
      |> Enum.flat_map(&manifest/1)
      |> Enum.uniq()
      |> then(&if opts.limit, do: Enum.take(&1, opts.limit), else: &1)

    for repeat <- 0..(opts.repeats - 1), problem <- problems do
      path = Path.join([opts.tptp, "Problems", String.slice(problem, 0, 3), problem <> ".p"])

      %{
        problem: problem,
        path: path,
        expected: expected_status(path),
        repeat: repeat,
        runs: runs,
        timeout: opts.timeout,
        grace: opts.grace,
        tptp: opts.tptp,
        bin: opts.bin,
        out: opts.out,
        outputs: opts.outputs
      }
    end
  end

  defp manifest(name) do
    file =
      if File.exists?(name),
        do: name,
        else: Path.expand("../manifests/#{name}.txt", File.cwd!())

    file |> File.read!() |> String.split("\n", trim: true) |> Enum.map(&String.trim/1)
  end

  # The `% Status` line of the TPTP problem header.
  defp expected_status(path) do
    case File.read(path) do
      {:ok, text} ->
        case Regex.run(~r/^% Status\s*:\s*(\w+)/m, text) do
          [_, status] -> status
          nil -> nil
        end

      {:error, _} ->
        nil
    end
  end

  defp with_paths(opts) do
    # Everything lives under $BENCH_ROOT: tools, TPTP, sources and results.
    root = System.get_env("BENCH_ROOT", Path.join(System.user_home!(), "bench"))

    Map.merge(
      %{
        tptp: System.get_env("TPTP", Path.join(root, "tptp/TPTP-v9.3.1")),
        out:
          Path.join(
            root,
            "results/run_#{Calendar.strftime(DateTime.utc_now(), "%Y%m%d_%H%M")}"
          ),
        # Prover names as in `--provers`; any other name `x` runs
        # `tools/x/bin/astraea` (another Astraea build).
        bin:
          Map.new(opts.provers, fn
            "leo3" ->
              {"leo3", System.get_env("BENCH_LEO3", Path.join(root, "tools/leo3/bin/leo3"))}

            "astraea" ->
              {"astraea",
               System.get_env("BENCH_ASTRAEA", Path.join(root, "tools/astraea/bin/astraea"))}

            "eprover_ho" ->
              {"eprover_ho",
               System.get_env(
                 "BENCH_EPROVER_HO",
                 Path.join(root, "tools/eprover_ho/bin/eprover-ho")
               )}

            "zipperposition" ->
              {"zipperposition",
               System.get_env(
                 "BENCH_ZIPPERPOSITION",
                 Path.join(root, "tools/zipperposition/bin/zipperposition")
               )}

            name ->
              {name, Path.join(root, "tools/#{name}/bin/astraea")}
          end)
          |> Map.put(
            :eprover,
            System.get_env("BENCH_EPROVER", Path.join(root, "tools/eprover/bin/eprover"))
          )
      },
      opts
    )
    |> Map.update!(:out, &Path.expand/1)
  end

  defp write_meta(opts) do
    source = Path.expand("../../SOURCE_STATE", File.cwd!())

    meta =
      opts
      |> Map.take(
        [:manifests, :provers, :configs, :timeout, :grace, :repeats, :nodes, :slots] ++
          [:mem_per_slot, :partition, :constraint, :exclusive, :tptp, :bin]
      )
      |> Map.put(:source_state, File.read(source) |> elem(1) |> to_string() |> String.split())
      |> Map.put(:started, DateTime.utc_now())

    File.write!(Path.join(opts.out, "meta.json"), Jason.encode!(meta, pretty: true))
  end

  defp pool_spec(opts) do
    {FLAME.Pool,
     name: FlameBench.Pool,
     backend: backend(opts),
     min: 0,
     max: if(opts.local, do: 1, else: opts.nodes),
     max_concurrency: opts.slots,
     timeout: :infinity,
     boot_timeout: :timer.minutes(opts.boot_timeout_min),
     idle_shutdown_after: :timer.minutes(2),
     code_sync: code_sync(opts)}
  end

  defp backend(%{local: true}), do: FLAME.LocalBackend
  defp backend(opts), do: {FLAMESlurmBackend, slurm_job: slurm_job(opts)}

  defp code_sync(%{local: true}), do: false

  # Only this project's beams go to the runner; it installs flame and the backend
  # itself. They are extracted into a per-job directory on the shared file system.
  defp code_sync(opts) do
    [
      start_apps: false,
      copy_apps: false,
      copy_paths: [Path.dirname(:code.which(__MODULE__)) |> to_string()],
      extract_dir:
        {FLAMESlurmBackend.SlurmClient, :path_job_id, [Path.join(opts.out, "extract") <> "/"]}
    ]
  end

  # Slurm counts hardware threads as CPUs and allocates whole cores
  # (CR_Core_Memory), so 2 CPUs per slot is one physical core per slot.
  defp slurm_job(opts) do
    optional =
      [
        opts.constraint && "#SBATCH --constraint=#{opts.constraint}",
        opts.exclusive && "#SBATCH --exclusive"
      ]
      |> Enum.filter(& &1)
      |> Enum.join("\n")

    mem = String.replace(opts.mem_per_slot, ~r/\d+/, &"#{String.to_integer(&1) * opts.slots}")

    """
    #!/bin/bash
    #SBATCH -J flame_bench
    #SBATCH -o #{opts.out}/slurm/flame.%j.out
    #SBATCH --partition=#{opts.partition}
    #SBATCH --nodes=1
    #SBATCH --ntasks=1
    #SBATCH --cpus-per-task=#{2 * opts.slots}
    #SBATCH --mem=#{mem}
    #SBATCH --time=#{opts.walltime}
    #{optional}
    export SLURM_FLAME_HOST=$(ip -f inet addr show ib0 | awk '/inet/ {print $2}' | cut -d/ -f1)
    """
  end
end
