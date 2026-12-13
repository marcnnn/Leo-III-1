defmodule Astraea.Engine.Csr do
  @moduledoc """
  Non-Unit Contextual Simplify-Reflect (CSR).

  Given a target clause `C = L_1 | ... | L_n` (`n >= 2`) and an active clause
  `D = M_1 | ... | M_k` (`2 <= k <= n`, `k <= @max_clause_lits`), `D` simplifies `C`
  by deleting a literal `target_lit` of `C` when there exist:

    1. A literal `active_lit` of `D` and `target_lit` of `C` with opposite polarity,
    2. A one-way matching substitution `σ` (binding only free variables of `D`) such that:
       - `active_lit σ` is complementary to `target_lit` (modulo top-level equality
         symmetry, matching `Astraea.ProofChecker`'s `:resolve` rule),
       - Every remaining literal in `(D \\ {active_lit}) σ` is syntactically equal to
         some literal in `C \\ {target_lit}` (non-injective subset matching is sound
         because resolving `C` with `D σ` yields `(C \\ {target_lit}) ∪ (D \\ {active_lit}) σ`),
       - `σ` is idempotent (`Astraea.Engine.Demodulator.idempotent?/2`), so the kernel's
         triangular `:subst` agrees with simultaneous substitution, and
       - `D`'s AVATAR guards are a subset of `C`'s AVATAR guards.

  This module only discovers reductions; the prover emits the corresponding `:subst`
  (when `subst != %{}`) and `:resolve` kernel steps.
  """

  import Bitwise

  alias Astraea.Arena
  alias Astraea.Engine.Demodulator

  @max_clause_lits 5

  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8
  @tag_forall 9

  @flag_has_bvar 0x01
  @flag_has_fvar 0x02

  @type polarity :: :pos | :neg
  @type literal :: {polarity(), Arena.term_id()}
  @type reduction :: %{
          active: map(),
          active_lit: literal(),
          target_lit: literal(),
          subst: Arena.subst()
        }

  @doc "Default maximum literal count for active clauses participating in CSR."
  @spec max_clause_lits() :: pos_integer()
  def max_clause_lits, do: @max_clause_lits

  @doc """
  Whether `clause_item` is eligible as an active CSR premise (`2 <= |lits| <= max_lits`).
  """
  @spec eligible_active?(map(), pos_integer()) :: boolean()
  def eligible_active?(%{lits: lits}, max_lits \\ @max_clause_lits) do
    size = MapSet.size(lits)
    size >= 2 and size <= max_lits
  end

  @doc """
  Finds the first active clause in `candidate_actives` that reduces `target_item` via CSR.

  Returns `{:ok, %{active: active, active_lit: active_lit, target_lit: target_lit, subst: subst}}`
  or `:none`.

  Options:
    * `:max_lits` - maximum literal count for active clauses (default `#{@max_clause_lits}`).
  """
  @spec find_reduction(Arena.t(), map(), Enumerable.t(), keyword()) ::
          {:ok, reduction()} | :none
  def find_reduction(%Arena{} = arena, target_item, candidate_actives, opts \\ []) do
    c_size = MapSet.size(target_item.lits)
    max_lits = Keyword.get(opts, :max_lits, @max_clause_lits)

    if c_size < 2 or max_lits < 2 do
      :none
    else
      {c_pos_atoms, c_pos, c_neg_atoms, c_neg} = split_by_polarity(target_item.lits)
      target_guards = Map.get(target_item, :guards, MapSet.new())
      target_id = target_item.id

      Enum.find_value(candidate_actives, :none, fn active ->
        d_size = MapSet.size(active.lits)

        if active.id != target_id and d_size >= 2 and d_size <= c_size and d_size <= max_lits and
             guards_within?(active, target_guards) do
          {d_pos_atoms, d_pos, d_neg_atoms, d_neg} = split_by_polarity(active.lits)

          can_flip_pos =
            d_pos >= 1 and c_neg >= 1 and (d_pos == 1 or c_pos >= 1) and
              (d_neg == 0 or c_neg >= 2)

          can_flip_neg =
            d_neg >= 1 and c_pos >= 1 and (d_neg == 1 or c_neg >= 1) and
              (d_pos == 0 or c_pos >= 2)

          (can_flip_pos &&
             try_flip(arena, active, :pos, d_pos_atoms, d_neg_atoms, c_neg_atoms, c_pos_atoms)) ||
            (can_flip_neg &&
               try_flip(arena, active, :neg, d_neg_atoms, d_pos_atoms, c_pos_atoms, c_neg_atoms))
        end
      end)
    end
  end

  @doc """
  Convenience wrapper testing whether a single `active_item` reduces `target_item` via CSR.
  """
  @spec reduce_clause(Arena.t(), map(), map(), keyword()) :: {:ok, reduction()} | :none
  def reduce_clause(%Arena{} = arena, target_item, active_item, opts \\ []) do
    find_reduction(arena, target_item, [active_item], opts)
  end

  # ---------------------------------------------------------------------------
  # Literal Matching
  # ---------------------------------------------------------------------------

  defp try_flip(arena, active, flip_pol, d_flip_atoms, d_other_atoms, c_opp_atoms, c_same_atoms) do
    opp_pol = opposite(flip_pol)

    Enum.find_value(d_flip_atoms, fn atom_d ->
      rem_d_same = List.delete(d_flip_atoms, atom_d)

      Enum.find_value(c_opp_atoms, fn atom_c ->
        case match_flipped_atom(arena, atom_d, atom_c) do
          [] ->
            nil

          initial_substs ->
            rem_c_opp = if d_other_atoms == [], do: [], else: List.delete(c_opp_atoms, atom_c)

            Enum.find_value(initial_substs, fn s1 ->
              case match_rem_lits(arena, rem_d_same, d_other_atoms, c_same_atoms, rem_c_opp, s1) do
                {:ok, subst} ->
                  {:ok,
                   %{
                     active: active,
                     active_lit: {flip_pol, atom_d},
                     target_lit: {opp_pol, atom_c},
                     subst: subst
                   }}

                :none ->
                  nil
              end
            end)
        end
      end)
    end)
  end

  # Matches all remaining non-flipped literals of D into C \ {target_lit} (non-injectively).
  defp match_rem_lits(arena, [], [], _c_same_atoms, _c_opp_atoms, subst) do
    clean = strip_identity_bindings(arena, subst)
    if Demodulator.idempotent?(arena, clean), do: {:ok, clean}, else: :none
  end

  # Fast path for the common 2-literal active clause (1 remaining literal).
  defp match_rem_lits(arena, [pat], [], c_same_atoms, _c_opp_atoms, subst) do
    Enum.find_value(c_same_atoms, :none, fn tgt ->
      case match_exact(arena, pat, tgt, subst) do
        {:ok, s2} ->
          clean = strip_identity_bindings(arena, s2)
          if Demodulator.idempotent?(arena, clean), do: {:ok, clean}, else: nil

        :error ->
          nil
      end
    end)
  end

  defp match_rem_lits(arena, [], [pat], _c_same_atoms, c_opp_atoms, subst) do
    Enum.find_value(c_opp_atoms, :none, fn tgt ->
      case match_exact(arena, pat, tgt, subst) do
        {:ok, s2} ->
          clean = strip_identity_bindings(arena, s2)
          if Demodulator.idempotent?(arena, clean), do: {:ok, clean}, else: nil

        :error ->
          nil
      end
    end)
  end

  defp match_rem_lits(arena, [pat | rest_same], rem_opp, c_same_atoms, c_opp_atoms, subst) do
    Enum.find_value(c_same_atoms, :none, fn tgt ->
      case match_exact(arena, pat, tgt, subst) do
        {:ok, s2} ->
          case match_rem_lits(arena, rest_same, rem_opp, c_same_atoms, c_opp_atoms, s2) do
            {:ok, _} = found -> found
            :none -> nil
          end

        :error ->
          nil
      end
    end)
  end

  defp match_rem_lits(arena, [], [pat | rest_opp], c_same_atoms, c_opp_atoms, subst) do
    Enum.find_value(c_opp_atoms, :none, fn tgt ->
      case match_exact(arena, pat, tgt, subst) do
        {:ok, s2} ->
          case match_rem_lits(arena, [], rest_opp, c_same_atoms, c_opp_atoms, s2) do
            {:ok, _} = found -> found
            :none -> nil
          end

        :error ->
          nil
      end
    end)
  end

  # The resolved (flipped) literal may use top-level equality symmetry because
  # `ProofChecker` allows resolving `{:pos, eq(l, r)}` with `{:neg, eq(r, l)}`.
  # Nested equations are matched syntactically so `subst_fvar` reproduces the exact term.
  defp match_flipped_atom(arena, pat_id, target_id) do
    case {Arena.get_node(arena, pat_id), Arena.get_node(arena, target_id)} do
      {{@tag_eq, _, _, l, r}, {@tag_eq, _, _, s, t}} ->
        direct =
          with {:ok, s1} <- match_exact(arena, l, s, %{}),
               {:ok, s2} <- match_exact(arena, r, t, s1) do
            [s2]
          else
            :error -> []
          end

        swapped =
          with {:ok, s1} <- match_exact(arena, l, t, %{}),
               {:ok, s2} <- match_exact(arena, r, s, s1) do
            if s2 in direct, do: [], else: [s2]
          else
            :error -> []
          end

        direct ++ swapped

      _ ->
        case match_exact(arena, pat_id, target_id, %{}) do
          {:ok, s} -> [s]
          :error -> []
        end
    end
  end

  # Exact syntactic one-way matching: unlike `Arena.match_pattern/4`, `@tag_eq` is
  # matched only in direct `{lp, lt}, {rp, rt}` orientation so `subst_fvar` produces
  # the exact target literal (avoiding unmerged swapped duplicates in `:resolve`).
  defp match_exact(%Arena{native: ref}, pat_id, target_id, subst) when not is_nil(ref) do
    Astraea.Native.nif_arena_match_exact(ref, pat_id, target_id, subst)
  end

  defp match_exact(arena, pat_id, target_id, subst) do
    nodes = arena.nodes
    {tp, fp, ty_p, lp, rp} = Map.fetch!(nodes, pat_id)

    if band(fp, @flag_has_fvar) == 0 do
      if pat_id == target_id, do: {:ok, subst}, else: :error
    else
      {tt, ft, ty_t, lt, rt} = Map.fetch!(nodes, target_id)

      cond do
        ty_p != ty_t ->
          :error

        tp == @tag_fvar ->
          if band(ft, @flag_has_bvar) != 0 and Arena.has_loose_bvar?(arena, target_id, 0) do
            :error
          else
            case subst do
              %{^lp => ^target_id} -> {:ok, subst}
              %{^lp => _} -> :error
              _ -> {:ok, Map.put(subst, lp, target_id)}
            end
          end

        tp == tt ->
          case tp do
            @tag_not ->
              match_exact(arena, lp, lt, subst)

            t when t in [@tag_lam, @tag_forall] ->
              if lp == lt, do: match_exact(arena, rp, rt, subst), else: :error

            t when t in [@tag_app, @tag_eq, @tag_or] ->
              with {:ok, s1} <- match_exact(arena, lp, lt, subst) do
                match_exact(arena, rp, rt, s1)
              end

            _ ->
              :error
          end

        true ->
          :error
      end
    end
  end

  # Drops trivial `X => X` identity bindings so sharing a variable between `active`
  # and `target` without renaming it does not spuriously fail `idempotent?/2`.
  defp strip_identity_bindings(_arena, subst) when map_size(subst) == 0, do: subst

  defp strip_identity_bindings(arena, subst) do
    Enum.reduce(subst, subst, fn {var_id, term_id}, acc ->
      case Arena.get_node(arena, term_id) do
        {@tag_fvar, _, _, ^var_id, _} -> Map.delete(acc, var_id)
        _ -> acc
      end
    end)
  end

  defp split_by_polarity(lits) do
    Enum.reduce(lits, {[], 0, [], 0}, fn
      {:pos, atom}, {pos, pc, neg, nc} -> {[atom | pos], pc + 1, neg, nc}
      {:neg, atom}, {pos, pc, neg, nc} -> {pos, pc, [atom | neg], nc + 1}
    end)
  end

  defp guards_within?(active_item, target_guards) do
    MapSet.subset?(Map.get(active_item, :guards, MapSet.new()), target_guards)
  end

  defp opposite(:pos), do: :neg
  defp opposite(:neg), do: :pos
end
