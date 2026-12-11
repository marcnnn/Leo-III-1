defmodule FlameBench.Results do
  @moduledoc """
  The result rows of a run, one JSON object per line in `<out>/results.jsonl`.

  Rows are appended as soon as a problem finishes, so a run that is stopped (or
  whose SLURM jobs hit their walltime) is resumed by starting it again with the
  same `--out`: problems with rows for all their (prover, config) pairs are skipped.
  """

  def path(out), do: Path.join(out, "results.jsonl")

  def read(out) do
    case File.read(path(out)) do
      {:ok, text} ->
        text
        |> String.split("\n", trim: true)
        |> Enum.map(&Jason.decode!/1)

      {:error, :enoent} ->
        []
    end
  end

  def done_keys(out) do
    out
    |> read()
    |> MapSet.new(&{&1["problem"], &1["prover"], &1["config"], &1["repeat"]})
  end

  def append(out, rows) do
    lines = Enum.map(rows, &[Jason.encode!(&1), ?\n])
    File.write!(path(out), lines, [:append])
  end
end
