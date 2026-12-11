defmodule Mix.Tasks.Bench.Report do
  @shortdoc "Summarizes a bench.run results directory"
  @moduledoc """
      mix bench.report ~/bench/results/dev_60s

  Writes `report.md` next to `results.jsonl` and prints it. Soundness comes
  first: an answer that contradicts the TPTP status of the problem, or the other
  prover's answer on the same problem, is listed with its output file.

  An answer counts as solved when the prover printed a definite SZS status
  within its timeout (wall time, start-up included); a definite status after
  the timeout counts as late.

  External refutations are counted separately: *verified* ones Astraea
  re-proved with its own kernel, *unverified* ones it reported as they are
  (`--trust-external`, and every E proof of Leo-III). *Dropped* counts runs
  that did not solve the problem although E had refuted the clauses Astraea
  sent, because Astraea could not re-prove that refutation.
  """
  use Mix.Task

  @positive ~w(Theorem Unsatisfiable ContradictoryAxioms)
  @negative ~w(CounterSatisfiable Satisfiable)
  @gave_up ~w(GaveUp Timeout ResourceOut Unknown Incomplete MemoryOut Forced)

  @impl true
  def run([out]) do
    rows = FlameBench.Results.read(out)

    report =
      Enum.join([header(out, rows), soundness(rows), outcomes(rows), head_to_head(rows)], "\n")

    File.write!(Path.join(out, "report.md"), report)
    IO.puts(report)
  end

  defp header(out, rows) do
    problems = rows |> Enum.map(& &1["problem"]) |> Enum.uniq() |> length()

    "# Leo-III vs Astraea: #{Path.basename(out)}\n\n#{length(rows)} runs on #{problems} problems.\n"
  end

  defp polarity(s) when s in @positive, do: :positive
  defp polarity(s) when s in @negative, do: :negative
  defp polarity(_), do: nil

  defp solved?(r), do: polarity(r["status"]) != nil and r["wall_s"] <= r["timeout_s"]

  defp soundness(rows) do
    wrong =
      for r <- rows,
          p = polarity(r["status"]),
          e = polarity(r["expected"]),
          p && e && p != e,
          do:
            "| #{r["problem"]} | #{r["prover"]}/#{r["config"]} r#{r["repeat"]} | #{r["status"]} | #{r["expected"]} | `#{r["output"]}` |"

    disagree =
      rows
      |> Enum.group_by(&{&1["problem"], &1["config"], &1["repeat"]})
      |> Enum.flat_map(fn {{problem, config, repeat}, group} ->
        answers =
          group
          |> Enum.map(&{&1["prover"], &1["status"]})
          |> Enum.filter(fn {_, s} -> polarity(s) end)

        if answers |> Enum.map(fn {_, s} -> polarity(s) end) |> Enum.uniq() |> length() > 1,
          do: [
            "| #{problem} | #{config} r#{repeat} | #{Enum.map_join(answers, ", ", fn {p, s} -> "#{p}: #{s}" end)} |"
          ],
          else: []
      end)

    """
    ## Soundness

    Answers contradicting the TPTP status: **#{length(wrong)}**

    #{table(["Problem", "Run", "Answer", "TPTP status", "Output"], wrong)}
    Answers contradicting the other prover: **#{length(disagree)}**

    #{table(["Problem", "Run", "Answers"], disagree)}
    """
  end

  defp outcomes(rows) do
    lines =
      rows
      |> Enum.group_by(&{&1["prover"], &1["config"]})
      |> Enum.sort()
      |> Enum.map(fn {{prover, config}, group} ->
        solved = Enum.filter(group, &solved?/1)
        late = Enum.count(group, &(polarity(&1["status"]) && not solved?(&1)))
        gave_up = Enum.count(group, &(&1["status"] in @gave_up))
        no_status = Enum.count(group, &is_nil(&1["status"]))
        other = length(group) - length(solved) - late - gave_up - no_status
        proofs = Enum.count(solved, &(polarity(&1["status"]) == :positive and not &1["proof"]))
        verified = Enum.count(solved, &(&1["external"] == "verified"))
        unverified = Enum.count(solved, &(&1["external"] == "unverified"))
        dropped = Enum.count(group, &(&1["dropped_external_s"] && not solved?(&1)))

        "| #{prover} | #{config} | #{length(group)} | #{length(solved)} | #{verified} | #{unverified} | #{dropped} | #{median(solved)} | #{late} | #{gave_up} | #{no_status} | #{other} | #{proofs} |"
      end)

    """
    ## Outcomes per prover and config

    #{table(["Prover", "Config", "Runs", "Solved", "By E, verified", "By E, unverified", "E proof dropped", "Median s (solved)", "Late", "Gave up / timeout", "No status", "Other (errors)", "Proved, no proof"], lines)}
    """
  end

  # A problem counts as solved by a prover when at least half of its repeats solved it.
  defp head_to_head(rows) do
    solved = solved_problems(rows)

    lines =
      for {{prover, config}, problems} <- Enum.sort(solved), prover != "leo3" do
        # Leo-III's `e` run is the reference for every E config of Astraea.
        leo =
          Map.get(solved, {"leo3", if(config == "stock", do: "stock", else: "e")}, MapSet.new())

        "| #{config} | #{prover} | #{MapSet.size(problems)} | #{MapSet.size(MapSet.intersection(leo, problems))} | #{MapSet.size(MapSet.difference(leo, problems))} | #{MapSet.size(MapSet.difference(problems, leo))} |"
      end

    """
    ## Head to head

    Against Leo-III with the same config; the `e_*` configs against Leo-III's `e`.

    #{table(["Config", "Prover", "Solved", "Both", "Only Leo-III", "Only this prover"], lines)}
    """
  end

  # `{prover, config} => problems` solved in at least half of their repeats.
  defp solved_problems(rows) do
    rows
    |> Enum.group_by(&{&1["prover"], &1["config"]})
    |> Map.new(fn {key, group} ->
      problems =
        group
        |> Enum.group_by(& &1["problem"])
        |> Enum.filter(fn {_, rs} ->
          2 * Enum.count(rs, &solved?/1) >= length(rs) and Enum.any?(rs, &solved?/1)
        end)
        |> MapSet.new(&elem(&1, 0))

      {key, problems}
    end)
  end

  defp median([]), do: "-"

  defp median(rows) do
    sorted = rows |> Enum.map(& &1["wall_s"]) |> Enum.sort()
    Float.round(Enum.at(sorted, div(length(sorted), 2)) * 1.0, 2)
  end

  defp table(_, []), do: ""

  defp table(header, lines) do
    Enum.join(
      [
        "| " <> Enum.join(header, " | ") <> " |",
        "|" <> String.duplicate("---|", length(header)) | lines
      ],
      "\n"
    ) <> "\n"
  end
end
