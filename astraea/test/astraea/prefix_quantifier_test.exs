defmodule Astraea.PrefixQuantifierTest do
  use ExUnit.Case, async: true

  # `!!`, `??`, `@@+` and `@@-` applied to a term without a type argument (TH0
  # style), next to the explicit TH1 form. The cases are those of
  # leoprover/Leo-III#85, where Leo-III rejects the TH0 form with a TypeError.

  alias Astraea.{ProofChecker, Prover}

  @p "thf(p_type, type, p: $i > $o)."
  @all_p "( ! [Y: $i] : ( p @ Y ) )"

  defp run(src), do: Prover.prove_string(src, timeout_ms: 5_000)

  defp assert_theorem(src) do
    assert {:proved, steps, stats} = run(src)
    assert :ok == ProofChecker.verify_refutation(stats.arena, steps)
  end

  defp conj(f), do: @p <> "\nthf(c, conjecture, #{f})."

  test "!! applied to a lambda" do
    assert_theorem(conj("( ( !! @ ( ^ [X: $i] : ( p @ X ) ) ) => #{@all_p} )"))
  end

  test "!! applied to a constant" do
    assert_theorem(conj("( ( !! @ p ) => #{@all_p} )"))
  end

  test "?? applied to a lambda" do
    assert_theorem(conj("( #{@all_p} => ( ?? @ ( ^ [X: $i] : ( p @ X ) ) ) )"))
  end

  test "@@+ applied to a lambda" do
    assert_theorem(conj("( ( ?? @ p ) => ( p @ ( @@+ @ ( ^ [X: $i] : ( p @ X ) ) ) ) )"))
  end

  test "explicit type argument still works" do
    assert_theorem(conj("( ( !! @ $i @ ( ^ [X: $i] : ( p @ X ) ) ) => #{@all_p} )"))
  end

  test "explicit and implicit forms agree for a declared type" do
    assert_theorem("""
    thf(t_type, type, t: $tType).
    thf(q_type, type, q: t > $o).
    thf(c, conjecture, ( ( !! @ t @ q ) <=> ( !! @ q ) )).
    """)
  end

  test "both forms under a type quantifier" do
    assert_theorem(
      "thf(c, conjecture, ! [A: $tType, P: A > $o] : ( ( !! @ A @ P ) => ( !! @ P ) ))."
    )
  end

  test "?? @ p does not imply its universal closure" do
    refute match?({:proved, _, _}, run(conj("( ( ?? @ p ) => #{@all_p} )")))
  end

  test "!! applied to a term that is not a predicate is a type error" do
    src = "thf(a_type, type, a: $i).\nthf(c, conjecture, ( !! @ a ))."
    assert {:error, "!! applied to a term of type $i"} = run(src)
  end
end
