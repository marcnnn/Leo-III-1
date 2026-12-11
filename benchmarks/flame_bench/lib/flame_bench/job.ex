defmodule FlameBench.Job do
  @moduledoc """
  One problem on one runner: every (prover, config) of the task in turn, each
  pinned to the same physical core.

  The order of the provers alternates with the repeat, so neither of them always
  runs on a cold or a warm cache. Each prover runs under `timeout -k`, which puts
  itself in a new process group and signals the whole group, so a JVM or a BEAM
  started by a launcher script, and the E processes started by `--atp`, die with
  it. The kill comes `grace` seconds after the prover's own `-t`, so the prover
  can print its SZS status; whether that answer still counts is decided by the
  report from the measured wall time.
  """

  # E and Zipperposition print `# SZS ...`, Leo-III and Astraea `% SZS ...`.
  @status ~r/^[%#] SZS status (\w+)/m
  @proof ~r/^[%#] SZS output start/m
  # Astraea re-proves external refutations (LCF) and says whether it could;
  # Leo-III reports E's answer as it is.
  @external [
    {~r/^% External refutation by \S+, reconstructed/m, "verified"},
    {~r/^% External refutation by \S+, not reconstructed/m, "unverified"},
    {~r/^% External prover '[^']+' found a proof/m, "unverified"}
  ]
  # Astraea without --trust-external drops a refutation it cannot re-prove.
  @dropped ~r/^% Unverified external refutation: .* at (\d+) ms/m

  def run(task) do
    core = FlameBench.Cores.checkout()

    try do
      task.runs
      |> rotate(task.repeat)
      |> Enum.map(&run_one(task, &1, core))
    after
      FlameBench.Cores.checkin(core)
    end
  end

  defp rotate(list, n),
    do: Enum.drop(list, rem(n, length(list))) ++ Enum.take(list, rem(n, length(list)))

  defp run_one(task, %{prover: prover, config: config} = run, core) do
    {bin, args} = command(task, run)
    cpu_file = Path.join(System.tmp_dir!(), "flame_bench_#{System.unique_integer([:positive])}")

    wrapped =
      time_prefix(cpu_file) ++
        ["timeout", "-k", "5", "#{task.timeout + task.grace}"] ++
        taskset(core) ++ [bin | args]

    started = DateTime.utc_now()

    {micros, {output, exit_code}} =
      :timer.tc(fn ->
        System.cmd(hd(wrapped), tl(wrapped),
          stderr_to_stdout: true,
          env: [{"TPTP", task.tptp}]
        )
      end)

    cpu_s = read_cpu(cpu_file)
    File.rm(cpu_file)

    out_file =
      Path.join([
        task.out,
        "outputs",
        "#{prover}_#{config}_r#{task.repeat}",
        task.problem <> ".out.gz"
      ])

    if task.outputs do
      File.mkdir_p!(Path.dirname(out_file))
      File.write!(out_file, output, [:compressed])
    end

    %{
      problem: task.problem,
      expected: task.expected,
      prover: prover,
      config: config,
      repeat: task.repeat,
      timeout_s: task.timeout,
      status: status(output),
      proof: Regex.match?(@proof, output),
      external: external(output),
      dropped_external_s: dropped_external(output),
      wall_s: Float.round(micros / 1_000_000, 3),
      cpu_s: cpu_s,
      exit: exit_code,
      killed: exit_code in [124, 137],
      node: node_host(),
      core: core,
      started: DateTime.to_iso8601(started),
      output: if(task.outputs, do: Path.relative_to(out_file, task.out))
    }
  end

  # Every prover has Leo-III's command line; `task.bin` maps its name to the
  # binary, so other Astraea builds (e.g. `astraea_prefix`) run side by side.
  # E-HO and Zipperposition are the references and have their own command lines.
  defp command(task, %{prover: "eprover_ho"}) do
    {Map.fetch!(task.bin, "eprover_ho"),
     ["--auto-schedule=1", "-s", "--proof-object", "--cpu-limit=#{task.timeout}", task.path]}
  end

  # `tools/zipperposition/bin/zipperposition <problem> <timeout>` runs the CASC
  # portfolio (`portfolio.lams.parallel.py`, E-HO as backend) on the pinned core.
  defp command(task, %{prover: "zipperposition"}) do
    {Map.fetch!(task.bin, "zipperposition"), [task.path, "#{task.timeout}"]}
  end

  defp command(task, %{prover: prover, config: config}) do
    {Map.fetch!(task.bin, prover),
     [task.path, "-t", "#{task.timeout}", "-p"] ++ atp(task, config)}
  end

  # Both provers take Leo-III's `--atp name=call`; the other configs are
  # Astraea's only (`FlameBench.config?/2`).
  defp atp(_task, "stock"), do: []
  # `flags:a+b` passes `--a --b` (Astraea strategy switches).
  defp atp(_task, "flags:" <> flags),
    do: flags |> String.split("+", trim: true) |> Enum.map(&("--" <> &1))

  defp atp(task, "e"), do: ["--atp", "e=" <> task.bin.eprover]
  # E's refutations count without Astraea's reconstruction, as in Leo-III.
  defp atp(task, "e_trust"), do: atp(task, "e") ++ ["--trust-external"]
  # The input clauses instead of the formulas before the CNF.
  defp atp(task, "e_clauses"), do: atp(task, "e") ++ ["--atp-input", "clauses"]

  defp external(output) do
    Enum.find_value(@external, fn {re, kind} -> if Regex.match?(re, output), do: kind end)
  end

  defp dropped_external(output) do
    case Regex.run(@dropped, output) do
      [_, ms] -> String.to_integer(ms) / 1000
      nil -> nil
    end
  end

  defp status(output) do
    case Regex.run(@status, output) do
      [_, status] -> status
      nil -> nil
    end
  end

  defp time_prefix(file) do
    if File.exists?("/usr/bin/time"), do: ["/usr/bin/time", "-f", "%U %S", "-o", file], else: []
  end

  defp taskset(core) do
    if System.find_executable("taskset"), do: ["taskset", "-c", "#{core}"], else: []
  end

  # /usr/bin/time counts the children it waited for: timeout, taskset and the
  # prover, including the processes the prover waited for.
  defp read_cpu(file) do
    with {:ok, text} <- File.read(file),
         [_, user, sys] <- Regex.run(~r/([\d.]+) ([\d.]+)\s*$/, text) do
      Float.round(String.to_float(user) + String.to_float(sys), 3)
    else
      _ -> nil
    end
  end

  defp node_host do
    {:ok, host} = :inet.gethostname()
    to_string(host)
  end
end
