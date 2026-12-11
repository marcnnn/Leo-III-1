defmodule Astraea.LemmasTest do
  use ExUnit.Case, async: true

  alias Astraea.Lemmas

  @problem """
  thf(p_type, type, p: $i > $o).
  thf(q_type, type, q: $i > $o).
  thf(a_type, type, a: $i).
  thf(b_type, type, b: $i).
  thf(pa, axiom, p @ a).
  thf(pq, axiom, ![X: $i]: ((p @ X) => (q @ X))).
  thf(goal, conjecture, q @ a).
  """

  @non_theorem """
  thf(p_type, type, p: $i > $o).
  thf(a_type, type, a: $i).
  thf(b_type, type, b: $i).
  thf(pa, axiom, p @ a).
  thf(goal, conjecture, p @ b).
  """

  defp write(source) do
    path = Path.join(System.tmp_dir!(), "lemmas_#{System.unique_integer([:positive])}.p")
    File.write!(path, source)
    on_exit(fn -> File.rm(path) end)
    path
  end

  test "a proved lemma is used, a false one is rejected" do
    {:ok, lowered} = Lemmas.with_lemmas(write(@problem), ["![X: $i]: (q @ X)", "q @ a"])
    {result, lemmas} = Lemmas.prove(lowered, timeout_ms: 5_000)

    assert {:proved, _, _} = result
    assert [{"astraea_lemma_1", :failed, _}, {"astraea_lemma_2", :proved, _}] = lemmas
  end

  test "a false lemma cannot prove a non-theorem" do
    {:ok, lowered} = Lemmas.with_lemmas(write(@non_theorem), ["p @ b"])
    {result, [{_, status, _}]} = Lemmas.prove(lowered, timeout_ms: 3_000)

    assert status == :failed
    refute match?({:proved, _, _}, result)
  end

  test "lemmas that do not type-check are dropped" do
    {:ok, lowered, 1} = Lemmas.lower_valid(write(@problem), ["q @ a", "q @ unknown_sym @ a"])
    assert Enum.count(lowered.axioms, fn {_, role, _} -> role == "lemma" end) == 1
  end

  test "the CLI proves --lemmas first and reports them" do
    problem = write(@problem)
    lemmas = write("q @ a\n% a comment\nthf(l, lemma, ![X: $i]: (q @ X)).\n")

    out =
      ExUnit.CaptureIO.capture_io(fn ->
        Astraea.CLI.run([problem, "-t", "5", "--lemmas", lemmas])
      end)

    assert out =~ "% Lemma astraea_lemma_1: proved"
    assert out =~ "% Lemma astraea_lemma_2: failed"
    assert out =~ "SZS status Theorem"
  end
end
