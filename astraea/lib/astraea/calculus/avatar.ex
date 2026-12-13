defmodule Astraea.Calculus.Avatar do
  @moduledoc """
  AVATAR Clause Splitting (Advanced Vampire Architecture for Theorem Proving).

  Partitions non-unit clauses into variable-independent components:
  $$C = C_1 \\lor C_2 \\lor \\dots \\lor C_k$$
  where $\\text{vars}(C_i) \\cap \\text{vars}(C_j) = \\emptyset$ for $i \\ne j$.

  For each component $C_i$, AVATAR allocates a propositional abstraction guard variable
  $[C_i]$ in `Astraea.Engine.CdclSat`:
  1. The propositional clause $[C_1] \\lor \\dots \\lor [C_k]$ is asserted in the SAT solver.
  2. Each component $C_i$ enters saturation as an independent guarded clause $C_i \\leftarrow [C_i]$.
  3. When an empty clause is derived from guarded clauses ($\\bot \\leftarrow [A_1], \\dots, [A_m]$),
     the learned conflict clause $\\neg [A_1] \\lor \\dots \\lor \\neg [A_m]$ is fed back into
     the SAT solver.
  4. When the SAT solver becomes UNSAT, the propositional refutation certifies that all branches
     are closed.
  """

  alias Astraea.Arena

  @doc """
  Partitions a set of literals into variable-independent components.
  Two literals belong to the same component if they share at least one free variable.
  Ground literals (with zero free variables) each form their own distinct component.
  Returns a list of literal sets (MapSets).
  """
  @spec components(Arena.t(), MapSet.t(ProofChecker.literal())) :: [
          MapSet.t(ProofChecker.literal())
        ]
  def components(%Arena{} = arena, lits) do
    lit_list = MapSet.to_list(lits)

    # Compute free variable set for each literal
    lits_with_vars =
      Enum.map(lit_list, fn {_pol, atom} = lit ->
        vars =
          arena
          |> Arena.free_vars(atom)
          |> MapSet.new(fn {id, _ty} -> id end)

        {lit, vars}
      end)

    # Separate ground literals (each is an independent component)
    {ground, open} =
      Enum.split_with(lits_with_vars, fn {_lit, vars} -> MapSet.size(vars) == 0 end)

    ground_comps = Enum.map(ground, fn {lit, _vars} -> MapSet.new([lit]) end)

    # Group open literals into connected components via variable sharing graph
    open_comps = connected_components(open, [])

    ground_comps ++ open_comps
  end

  @doc """
  Determines whether a clause can be split into at least two independent components.
  """
  @spec splittable?(Arena.t(), MapSet.t(ProofChecker.literal())) :: boolean()
  def splittable?(%Arena{} = arena, lits) do
    if MapSet.size(lits) >= 2 do
      length(components(arena, lits)) >= 2
    else
      false
    end
  end

  # ---------------------------------------------------------------------------
  # Graph Connected Components for Variable Sharing
  # ---------------------------------------------------------------------------

  defp connected_components([], acc), do: acc

  defp connected_components([{lit, vars} | rest], acc) do
    {merged_comp, remaining} = grow_component(vars, [lit], rest)
    connected_components(remaining, [MapSet.new(merged_comp) | acc])
  end

  defp grow_component(comp_vars, comp_lits, remaining) do
    # Find any remaining literal that shares a variable with comp_vars
    {connected, unconnected} =
      Enum.split_with(remaining, fn {_l, v} ->
        not MapSet.disjoint?(comp_vars, v)
      end)

    if connected == [] do
      {comp_lits, unconnected}
    else
      new_vars =
        Enum.reduce(connected, comp_vars, fn {_l, v}, cv -> MapSet.union(cv, v) end)

      new_lits =
        comp_lits ++ Enum.map(connected, &elem(&1, 0))

      grow_component(new_vars, new_lits, unconnected)
    end
  end

  # ---------------------------------------------------------------------------
  # Propositional Refutation Reconstruction
  # ---------------------------------------------------------------------------

  @doc """
  Reconstructs a propositional resolution refutation from an unsatisfiable set of propositional clauses.
  Takes `clauses_map` (%{step_id => MapSet.t(literal())}) and `next_id`.
  Returns `{:ok, steps, empty_id}` or `:error`, also when more than
  `@max_resolvents` resolvents would be needed (variable elimination can blow up
  exponentially; the prover then keeps searching with the refutation unchecked).
  """
  @spec resolve_propositional_unsat(
          %{pos_integer() => MapSet.t(ProofChecker.literal())},
          pos_integer()
        ) :: {:ok, [ProofChecker.step()], pos_integer()} | :error
  @max_resolvents 20_000

  def resolve_propositional_unsat(clauses_map, next_id) do
    case Enum.find(clauses_map, fn {_id, lits} -> MapSet.size(lits) == 0 end) do
      {empty_id, _} ->
        {:ok, [], empty_id}

      nil ->
        case cdcl_refute(clauses_map, next_id, next_id + @max_resolvents) do
          {:ok, steps, empty_id} -> {:ok, steps, empty_id}
          :error -> do_prop_resolve(clauses_map, next_id, [], next_id + @max_resolvents)
        end
    end
  end

  # Proof-producing 1-UIP CDCL propositional refuter.
  # Every conflict-analysis resolution step emits `{:resolve, id, pos_id, neg_id, {:pos, atom}}`,
  # certifying complex propositional/pigeonhole AVATAR refutations (e.g. `SYO505^1`) in O(conflicts)
  # instead of Davis-Putnam's exponential variable-elimination blowup.
  defp cdcl_refute(clauses, next_id, stop) do
    st = %{
      clauses: clauses,
      next_id: next_id,
      steps: [],
      stop: stop,
      assign: %{},
      levels: %{},
      trail: [],
      level: 0
    }

    cdcl_loop(st)
  end

  defp cdcl_loop(%{next_id: nid, stop: stop}) when nid >= stop, do: :error

  defp cdcl_loop(st) do
    case cdcl_propagate(st) do
      {:conflict, conf_cid, st1} ->
        if st1.level == 0 do
          case resolve_level0_conflict(st1, conf_cid, st1.trail) do
            {:ok, empty_id, st2} -> {:ok, Enum.reverse(st2.steps), empty_id}
            :error -> :error
          end
        else
          case analyze_1uip(st1, conf_cid, st1.trail) do
            {:ok, learned_cid, st2} ->
              learned_lits = Map.fetch!(st2.clauses, learned_cid)

              if MapSet.size(learned_lits) == 0 do
                {:ok, Enum.reverse(st2.steps), learned_cid}
              else
                bt_level =
                  learned_lits
                  |> Enum.map(fn {_pol, a} -> Map.get(st2.levels, a, 0) end)
                  |> Enum.reject(&(&1 == st2.level))
                  |> Enum.max(fn -> 0 end)

                st3 = cdcl_backtrack(st2, bt_level)
                cdcl_loop(st3)
              end

            :error ->
              :error
          end
        end

      {:ok, st1} ->
        case pick_cdcl_atom(st1.clauses, st1.assign) do
          nil ->
            :error

          {atom, val} ->
            lvl = st1.level + 1

            st2 = %{
              st1
              | level: lvl,
                assign: Map.put(st1.assign, atom, val),
                levels: Map.put(st1.levels, atom, lvl),
                trail: [{atom, val, lvl, nil} | st1.trail]
            }

            cdcl_loop(st2)
        end
    end
  end

  defp cdcl_propagate(st) do
    scan =
      Enum.reduce_while(st.clauses, :none, fn {cid, lits}, _acc ->
        case eval_prop_clause(lits, st.assign) do
          :sat -> {:cont, :none}
          :conflict -> {:halt, {:conflict, cid}}
          {:unit, pol, atom} -> {:halt, {:unit, cid, pol, atom}}
          :open -> {:cont, :none}
        end
      end)

    case scan do
      :none ->
        {:ok, st}

      {:conflict, cid} ->
        {:conflict, cid, st}

      {:unit, cid, pol, atom} ->
        val = pol == :pos

        st2 = %{
          st
          | assign: Map.put(st.assign, atom, val),
            levels: Map.put(st.levels, atom, st.level),
            trail: [{atom, val, st.level, cid} | st.trail]
        }

        cdcl_propagate(st2)
    end
  end

  defp resolve_level0_conflict(st, cid, trail) do
    lits = Map.fetch!(st.clauses, cid)

    cond do
      MapSet.size(lits) == 0 ->
        {:ok, cid, st}

      trail == [] ->
        :error

      true ->
        [{atom, val, _lvl, reason_cid} | rest] = trail
        opp = if val, do: {:neg, atom}, else: {:pos, atom}

        if reason_cid != nil and MapSet.member?(lits, opp) do
          {pos_id, neg_id} = if val, do: {reason_cid, cid}, else: {cid, reason_cid}

          case emit_prop_resolve(st, pos_id, neg_id, atom) do
            {:ok, res_id, st2} -> resolve_level0_conflict(st2, res_id, rest)
            :error -> :error
          end
        else
          resolve_level0_conflict(st, cid, rest)
        end
    end
  end

  defp analyze_1uip(st, cid, trail) do
    lits = Map.fetch!(st.clauses, cid)
    lvl = st.level

    at_lvl =
      Enum.count(lits, fn {_pol, a} -> Map.get(st.levels, a, 0) == lvl end)

    cond do
      at_lvl <= 1 ->
        {:ok, cid, st}

      trail == [] ->
        :error

      true ->
        [{atom, val, t_lvl, reason_cid} | rest] = trail
        opp = if val, do: {:neg, atom}, else: {:pos, atom}

        if t_lvl == lvl and reason_cid != nil and MapSet.member?(lits, opp) do
          {pos_id, neg_id} = if val, do: {reason_cid, cid}, else: {cid, reason_cid}

          case emit_prop_resolve(st, pos_id, neg_id, atom) do
            {:ok, res_id, st2} -> analyze_1uip(st2, res_id, rest)
            :error -> :error
          end
        else
          analyze_1uip(st, cid, rest)
        end
    end
  end

  defp cdcl_backtrack(st, target_lvl) do
    {dropped, kept} =
      Enum.split_while(st.trail, fn {_atom, _val, lvl, _reason} -> lvl > target_lvl end)

    {assign, levels} =
      Enum.reduce(dropped, {st.assign, st.levels}, fn {atom, _val, _lvl, _r}, {a, l} ->
        {Map.delete(a, atom), Map.delete(l, atom)}
      end)

    %{st | assign: assign, levels: levels, trail: kept, level: target_lvl}
  end

  defp eval_prop_clause(lits, assign) do
    Enum.reduce_while(lits, :conflict, fn {pol, atom}, acc ->
      case Map.fetch(assign, atom) do
        {:ok, val} ->
          if (pol == :pos and val) or (pol == :neg and not val) do
            {:halt, :sat}
          else
            {:cont, acc}
          end

        :error ->
          case acc do
            :conflict -> {:cont, {:unit, pol, atom}}
            {:unit, _, _} -> {:halt, :open}
          end
      end
    end)
  end

  defp pick_cdcl_atom(clauses, assign) do
    # Score unassigned atoms by Jeroslow-Wang weight across unsatisfied clauses.
    scores =
      Enum.reduce(clauses, %{}, fn {_cid, lits}, acc ->
        case open_clause_lits(lits, assign) do
          :sat ->
            acc

          [] ->
            acc

          open ->
            w =
              case length(open) do
                1 -> 16
                2 -> 8
                3 -> 4
                4 -> 2
                _ -> 1
              end

            Enum.reduce(open, acc, fn {pol, a}, m ->
              {p, n} = Map.get(m, a, {0, 0})
              if pol == :pos, do: Map.put(m, a, {p + w, n}), else: Map.put(m, a, {p, n + w})
            end)
        end
      end)

    if map_size(scores) == 0 do
      nil
    else
      {atom, {p, n}} = Enum.max_by(scores, fn {_a, {p, n}} -> p + n + min(p, n) * 2 end)
      {atom, p >= n}
    end
  end

  defp open_clause_lits(lits, assign) do
    Enum.reduce_while(lits, [], fn {pol, atom} = lit, acc ->
      case Map.fetch(assign, atom) do
        {:ok, val} ->
          if (pol == :pos and val) or (pol == :neg and not val),
            do: {:halt, :sat},
            else: {:cont, acc}

        :error ->
          {:cont, [lit | acc]}
      end
    end)
  end

  defp emit_prop_resolve(%{next_id: nid, stop: stop}, _pos_id, _neg_id, _atom)
       when nid >= stop,
       do: :error

  defp emit_prop_resolve(st, pos_id, neg_id, atom) do
    p_lits = Map.fetch!(st.clauses, pos_id)
    n_lits = Map.fetch!(st.clauses, neg_id)

    res_lits =
      MapSet.union(MapSet.delete(p_lits, {:pos, atom}), MapSet.delete(n_lits, {:neg, atom}))

    nid = st.next_id
    step = {:resolve, nid, pos_id, neg_id, {:pos, atom}}

    {:ok, nid,
     %{
       st
       | clauses: Map.put(st.clauses, nid, res_lits),
         next_id: nid + 1,
         steps: [step | st.steps]
     }}
  end

  defp do_prop_resolve(_clauses, next_id, _steps_acc, stop) when next_id >= stop, do: :error

  defp do_prop_resolve(clauses, next_id, steps_acc, stop) do
    case Enum.find(clauses, fn {_id, lits} -> MapSet.size(lits) == 0 end) do
      {empty_id, _} ->
        {:ok, Enum.reverse(steps_acc), empty_id}

      nil ->
        unit_candidates =
          Enum.filter(clauses, fn {_id, lits} -> MapSet.size(lits) == 1 end)

        # 1. First priority: any two complementary unit clauses resolve directly to empty clause
        empty_unit_result =
          Enum.find_value(unit_candidates, fn {u_id, u_lits} ->
            [{u_pol, u_atom}] = MapSet.to_list(u_lits)
            opp_lit = {flip_pol(u_pol), u_atom}

            Enum.find_value(unit_candidates, fn {c_id, c_lits} ->
              if c_id != u_id and MapSet.member?(c_lits, opp_lit) do
                {pos_id, neg_id} = if u_pol == :pos, do: {u_id, c_id}, else: {c_id, u_id}
                step = {:resolve, next_id, pos_id, neg_id, {:pos, u_atom}}
                {MapSet.new(), step}
              else
                nil
              end
            end)
          end)

        case empty_unit_result do
          {_empty_set, step} ->
            {:ok, Enum.reverse([step | steps_acc]), next_id}

          nil ->
            # 2. General unit propagation
            unit_resolution_result =
              Enum.find_value(unit_candidates, fn {u_id, u_lits} ->
                [{u_pol, u_atom}] = MapSet.to_list(u_lits)
                opp_lit = {flip_pol(u_pol), u_atom}

                Enum.find_value(clauses, fn {c_id, c_lits} ->
                  if c_id != u_id and MapSet.member?(c_lits, opp_lit) do
                    resolvent = MapSet.delete(c_lits, opp_lit)

                    if MapSet.size(resolvent) == 0 or
                         not Enum.any?(clauses, fn {_id, l} -> l == resolvent end) do
                      {pos_id, neg_id} =
                        if u_pol == :pos, do: {u_id, c_id}, else: {c_id, u_id}

                      step = {:resolve, next_id, pos_id, neg_id, {:pos, u_atom}}
                      {resolvent, step}
                    else
                      nil
                    end
                  else
                    nil
                  end
                end)
              end)

            case unit_resolution_result do
              {resolvent, step} ->
                if MapSet.size(resolvent) == 0 do
                  {:ok, Enum.reverse([step | steps_acc]), next_id}
                else
                  do_prop_resolve(
                    Map.put(clauses, next_id, resolvent),
                    next_id + 1,
                    [step | steps_acc],
                    stop
                  )
                end

              nil ->
                general_prop_resolve(clauses, next_id, steps_acc, stop)
            end
        end
    end
  end

  # Davis-Putnam elimination of the atom with the fewest resolvents.
  defp general_prop_resolve(clauses, next_id, steps_acc, stop) do
    pos_atoms =
      Enum.reduce(clauses, MapSet.new(), fn {_id, lits}, acc ->
        Enum.reduce(lits, acc, fn
          {:pos, a}, ac -> MapSet.put(ac, a)
          _, ac -> ac
        end)
      end)

    neg_atoms =
      Enum.reduce(clauses, MapSet.new(), fn {_id, lits}, acc ->
        Enum.reduce(lits, acc, fn
          {:neg, a}, ac -> MapSet.put(ac, a)
          _, ac -> ac
        end)
      end)

    pivot_atoms = MapSet.intersection(pos_atoms, neg_atoms)

    occurrences =
      Enum.reduce(clauses, %{}, fn {_id, lits}, acc ->
        Enum.reduce(lits, acc, fn lit, a -> Map.update(a, lit, 1, &(&1 + 1)) end)
      end)

    best_pivot =
      if MapSet.size(pivot_atoms) == 0,
        do: nil,
        else:
          Enum.min_by(pivot_atoms, fn a ->
            Map.get(occurrences, {:pos, a}, 0) * Map.get(occurrences, {:neg, a}, 0)
          end)

    known = MapSet.new(clauses, &elem(&1, 1))

    case best_pivot do
      nil ->
        :error

      pivot ->
        pos_clauses =
          Enum.filter(clauses, fn {_id, lits} -> MapSet.member?(lits, {:pos, pivot}) end)

        neg_clauses =
          Enum.filter(clauses, fn {_id, lits} -> MapSet.member?(lits, {:neg, pivot}) end)

        pairs = for p <- pos_clauses, n <- neg_clauses, do: {p, n}

        {new_clauses, new_steps, next_id_acc, finished, _known} =
          Enum.reduce_while(
            pairs,
            {clauses, steps_acc, next_id, nil, known},
            fn {{p_id, p_lits}, {n_id, n_lits}}, {cls, acc, nid, _, kn} ->
              res =
                MapSet.union(
                  MapSet.delete(p_lits, {:pos, pivot}),
                  MapSet.delete(n_lits, {:neg, pivot})
                )

              cond do
                nid >= stop ->
                  {:halt, {cls, acc, nid, :budget, kn}}

                tautology?(res) or MapSet.member?(kn, res) ->
                  {:cont, {cls, acc, nid, nil, kn}}

                true ->
                  step = {:resolve, nid, p_id, n_id, {:pos, pivot}}

                  if MapSet.size(res) == 0 do
                    {:halt, {cls, [step | acc], nid, :done, kn}}
                  else
                    {:cont,
                     {Map.put(cls, nid, res), [step | acc], nid + 1, nil, MapSet.put(kn, res)}}
                  end
              end
            end
          )

        case finished do
          :done -> {:ok, Enum.reverse(new_steps), next_id_acc}
          :budget -> :error
          nil -> eliminate(new_clauses, pivot, next_id_acc, new_steps, stop)
        end
    end
  end

  defp eliminate(new_clauses, pivot, next_id_acc, new_steps, stop) do
    remaining =
      new_clauses
      |> Enum.reject(fn {_id, lits} ->
        MapSet.member?(lits, {:pos, pivot}) or MapSet.member?(lits, {:neg, pivot})
      end)
      |> Map.new()

    do_prop_resolve(remaining, next_id_acc, new_steps, stop)
  end

  defp flip_pol(:pos), do: :neg
  defp flip_pol(:neg), do: :pos

  defp tautology?(lits) do
    Enum.any?(lits, fn
      {:pos, a} -> MapSet.member?(lits, {:neg, a})
      {:neg, a} -> MapSet.member?(lits, {:pos, a})
    end)
  end
end
