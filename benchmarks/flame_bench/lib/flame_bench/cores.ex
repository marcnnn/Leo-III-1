defmodule FlameBench.Cores do
  @moduledoc """
  Hands out the physical cores of a runner, one per running prover.

  Started lazily on the runner node by the first `checkout/0`. The cores are the
  ones the SLURM cgroup allows this VM (`Cpus_allowed_list`), reduced to one
  hardware thread per physical core so that two provers never share a core
  through hyperthreading. A core is returned when its holder exits.
  """
  use GenServer

  def checkout do
    GenServer.call(server(), {:checkout, self()}, :infinity)
  end

  def checkin(core), do: GenServer.cast(server(), {:checkin, core})

  defp server do
    case GenServer.start(__MODULE__, nil, name: __MODULE__) do
      {:ok, pid} -> pid
      {:error, {:already_started, pid}} -> pid
    end
  end

  @impl true
  def init(nil), do: {:ok, %{free: physical_cores(), held: %{}, waiting: :queue.new()}}

  @impl true
  def handle_call({:checkout, pid}, from, state) do
    case state.free do
      [core | rest] -> {:reply, core, hold(%{state | free: rest}, core, pid)}
      [] -> {:noreply, %{state | waiting: :queue.in({from, pid}, state.waiting)}}
    end
  end

  @impl true
  def handle_cast({:checkin, core}, state), do: {:noreply, release(state, core)}

  @impl true
  def handle_info({:DOWN, ref, :process, _, _}, state) do
    case Enum.find(state.held, fn {_core, r} -> r == ref end) do
      {core, _} -> {:noreply, release(state, core)}
      nil -> {:noreply, state}
    end
  end

  defp hold(state, core, pid) do
    %{state | held: Map.put(state.held, core, Process.monitor(pid))}
  end

  defp release(state, core) do
    case Map.pop(state.held, core) do
      {nil, _} ->
        state

      {ref, held} ->
        Process.demonitor(ref, [:flush])
        state = %{state | held: held}

        case :queue.out(state.waiting) do
          {{:value, {from, pid}}, waiting} ->
            GenServer.reply(from, core)
            hold(%{state | waiting: waiting}, core, pid)

          {:empty, _} ->
            %{state | free: state.free ++ [core]}
        end
    end
  end

  @doc "The allowed CPUs of this VM, one hardware thread per physical core."
  def physical_cores do
    allowed()
    |> Enum.uniq_by(&core_id/1)
    |> Enum.sort()
  end

  defp allowed do
    with {:ok, status} <- File.read("/proc/self/status"),
         [_, list] <- Regex.run(~r/^Cpus_allowed_list:\s*(\S+)/m, status) do
      list
      |> String.split(",")
      |> Enum.flat_map(fn range ->
        case String.split(range, "-") do
          [a, b] -> Enum.to_list(String.to_integer(a)..String.to_integer(b))
          [a] -> [String.to_integer(a)]
        end
      end)
    else
      _ -> Enum.to_list(0..(System.schedulers_online() - 1))
    end
  end

  defp core_id(cpu) do
    topology = "/sys/devices/system/cpu/cpu#{cpu}/topology/"

    with {:ok, package} <- File.read(topology <> "physical_package_id"),
         {:ok, core} <- File.read(topology <> "core_id") do
      {String.trim(package), String.trim(core)}
    else
      _ -> cpu
    end
  end
end
