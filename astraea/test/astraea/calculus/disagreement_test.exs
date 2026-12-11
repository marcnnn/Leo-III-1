defmodule Astraea.Calculus.DisagreementTest do
  use ExUnit.Case, async: true

  alias Astraea.Arena
  alias Astraea.Calculus.Disagreement

  # p : $i > $o, g : $i > $i, a b : $i, F : $i > $i
  defp signature do
    arena = Arena.new()
    {arena, p} = Arena.mk_const(arena, "p", {:arrow, :i, :o})
    {arena, g} = Arena.mk_const(arena, "g", {:arrow, :i, :i})
    {arena, a} = Arena.mk_const(arena, "a", :i)
    {arena, b} = Arena.mk_const(arena, "b", :i)
    {arena, f} = Arena.mk_fvar(arena, 1, {:arrow, :i, :i})
    {arena, %{p: p, g: g, a: a, b: b, f: f}}
  end

  test "an applied variable against a rigid term is a constraint only with :flex" do
    {arena, s} = signature()
    {arena, fa} = Arena.mk_app(arena, s.f, s.a)
    {arena, gb} = Arena.mk_app(arena, s.g, s.b)
    {arena, p_fa} = Arena.mk_app(arena, s.p, fa)
    {arena, p_gb} = Arena.mk_app(arena, s.p, gb)

    assert Disagreement.pairs(arena, p_fa, p_gb, 2) == :error
    assert Disagreement.pairs(arena, p_fa, p_gb, 2, flex: true) == {:ok, [{fa, gb}]}
  end

  test "base-type clashes and bare variables stay errors under :flex" do
    {arena, s} = signature()
    {arena, x} = Arena.mk_fvar(arena, 2, :i)
    {arena, p_a} = Arena.mk_app(arena, s.p, s.a)
    {arena, p_b} = Arena.mk_app(arena, s.p, s.b)
    {arena, p_x} = Arena.mk_app(arena, s.p, x)

    assert Disagreement.pairs(arena, p_a, p_b, 2, flex: true) == :error
    assert Disagreement.pairs(arena, p_x, p_b, 2, flex: true) == :error
  end
end
