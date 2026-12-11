defmodule Astraea.AvatarFuzzTest do
  @moduledoc """
  Differential tests of AVATAR: random clause sets run without AVATAR, with every
  component active (`avatar_model: false`) and model-guided with each branch
  choice. A proof must pass the kernel, and a complete saturation (a model answer)
  must never meet a proof of the same clauses. Ground clause sets are also checked
  against brute-force satisfiability.
  """
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Astraea.{Arena, ProofChecker, Prover}

  @configs [
    [avatar: false],
    [avatar: true, avatar_model: false],
    [avatar: true, avatar_branch: :first],
    [avatar: true, avatar_branch: :last],
    [avatar: true, avatar_branch: {:random, 3}]
  ]

  @limits [timeout_ms: 2_000, max_iterations: 300]

  @preds ~w(p q r)
  @props ~w(s t)
  @consts ~w(a b)

  # ---------------------------------------------------------------------------
  # Generators: abstract literals, built into an arena by `build/1`
  # ---------------------------------------------------------------------------

  # Five ground atoms: few enough that random sets are often unsatisfiable and
  # their refutations need SAT case splits over the AVATAR components.
  defp ground_atom do
    one_of([
      tuple({constant(:pred), member_of(~w(p q)), map(member_of(@consts), &{:const, &1})}),
      constant({:prop, "s"})
    ])
  end

  # Terms over `a`, `b`, two clause-local variables and a unary `f` (depth <= 2).
  defp fo_term do
    leaf = one_of([map(member_of(@consts), &{:const, &1}), map(integer(0..1), &{:var, &1})])
    one_of([leaf, map(leaf, &{:f, &1}), map(leaf, &{:f, {:f, &1}})])
  end

  defp open_atom do
    frequency([
      {4, tuple({constant(:pred), member_of(@preds), fo_term()})},
      {1, map(member_of(@props), &{:prop, &1})}
    ])
  end

  defp clause_set(atom_gen, min_clauses, max_clauses, min_lits \\ 1) do
    literal = tuple({member_of([:pos, :neg]), atom_gen})

    list_of(list_of(literal, min_length: min_lits, max_length: 3),
      min_length: min_clauses,
      max_length: max_clauses
    )
  end

  # ---------------------------------------------------------------------------
  # Properties
  # ---------------------------------------------------------------------------

  # Without unit clauses, every refutation of a ground set needs SAT case splits.
  property "on ground clause sets every answer matches brute-force satisfiability" do
    check all(
            clauses <-
              one_of([clause_set(ground_atom(), 3, 10), clause_set(ground_atom(), 4, 12, 2)]),
            max_runs: 200
          ) do
      sat? = brute_force_sat?(clauses)
      {arena, input} = build(clauses)

      for opts <- @configs do
        case run(arena, input, opts) do
          :proved -> assert not sat?, "proof of a satisfiable set with #{inspect(opts)}"
          :model -> assert sat?, "model of an unsatisfiable set with #{inspect(opts)}"
          :unknown -> :ok
        end
      end
    end
  end

  property "on first-order clause sets no configuration contradicts another" do
    check all(clauses <- clause_set(open_atom(), 2, 6), max_runs: 100) do
      {arena, input} = build(clauses)
      answers = Map.new(@configs, &{&1, run(arena, input, &1)})
      claims = answers |> Map.values() |> Enum.reject(&(&1 == :unknown)) |> Enum.uniq()

      assert length(claims) <= 1, "conflicting answers #{inspect(answers)}"
    end
  end

  # ---------------------------------------------------------------------------
  # Helpers
  # ---------------------------------------------------------------------------

  # `:proved` (kernel-checked), `:model` (complete saturation) or `:unknown`.
  defp run(arena, input, opts) do
    case Prover.prove_clauses(arena, input, opts ++ @limits) do
      {:proved, steps, stats} ->
        assert :ok == ProofChecker.verify_refutation(stats.arena, steps),
               "kernel rejected a proof with #{inspect(opts)}"

        :proved

      {:saturated, %{complete: true}} ->
        :model

      _ ->
        :unknown
    end
  end

  defp brute_force_sat?(clauses) do
    atoms = clauses |> List.flatten() |> Enum.map(&elem(&1, 1)) |> Enum.uniq()

    Enum.any?(0..(Integer.pow(2, length(atoms)) - 1), fn bits ->
      value =
        atoms
        |> Enum.with_index()
        |> Map.new(fn {a, i} -> {a, Bitwise.band(Bitwise.bsr(bits, i), 1) == 1} end)

      Enum.all?(clauses, fn lits ->
        Enum.any?(lits, fn {pol, a} -> value[a] == (pol == :pos) end)
      end)
    end)
  end

  # Builds the clauses into a fresh arena; clause `k` gets its own variables, so
  # input clauses never share one.
  defp build(clauses) do
    arena = Arena.new()
    {arena, f} = Arena.mk_const(arena, "f", {:arrow, :i, :i})

    {arena, syms} =
      Enum.reduce(@consts ++ @preds ++ @props, {arena, %{}}, fn name, {ar, acc} ->
        ty =
          cond do
            name in @consts -> :i
            name in @preds -> {:arrow, :i, :o}
            true -> :o
          end

        {ar, c} = Arena.mk_const(ar, name, ty)
        {ar, Map.put(acc, name, c)}
      end)

    syms = Map.put(syms, "f", f)

    clauses
    |> Enum.with_index()
    |> Enum.map_reduce(arena, fn {lits, k}, ar ->
      {ar, lits} =
        Enum.map_reduce(lits, ar, fn {pol, atom}, a ->
          {a, id} = build_atom(a, syms, atom, k)
          {{pol, id}, a}
        end)
        |> then(fn {lits, a} -> {a, lits} end)

      {MapSet.new(lits), ar}
    end)
    |> then(fn {input, arena} -> {arena, input} end)
  end

  defp build_atom(arena, syms, {:prop, name}, _k), do: {arena, syms[name]}

  defp build_atom(arena, syms, {:pred, name, t}, k) do
    {arena, arg} = build_term(arena, syms, t, k)
    Arena.mk_app(arena, syms[name], arg)
  end

  defp build_term(arena, syms, {:const, name}, _k), do: {arena, syms[name]}
  defp build_term(arena, _syms, {:var, i}, k), do: Arena.mk_fvar(arena, 2 * k + i + 1, :i)

  defp build_term(arena, syms, {:f, t}, k) do
    {arena, arg} = build_term(arena, syms, t, k)
    Arena.mk_app(arena, syms["f"], arg)
  end
end
