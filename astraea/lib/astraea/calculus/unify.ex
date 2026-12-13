defmodule Astraea.Calculus.Unify do
  @moduledoc """
  Huet-style higher-order pre-unification over `Astraea.Arena` (Leo-III `PreUni`,
  `PatternUni` and `FlexFlexUni`, `leo.modules.calculus.Unification`).

  A unification problem is a list of pairs `{s, t, k}` under `k` common binders
  (loose de Bruijn indices `< k`). The deterministic rules are applied exhaustively:

    * *delete* `s = s`, *eta* (pairs of arrow type are compared under a new binder),
    * *decompose* rigid-rigid pairs with equal heads (a head clash fails),
    * *bind* / pattern fast path: `F xs = t` where `xs` are distinct bound variables,
      `F` does not occur in `t` and the loose bound variables of `t` are among `xs`
      is solved by the most general binding `F := ^ [xs]: t`; if `F` occurs on a
      rigid path of `t` the pair has no unifier,
    * flex-rigid pairs that are not solved this way and flex-flex pairs are postponed.

  When only postponed pairs remain, the first flex-rigid pair is solved
  nondeterministically by *imitation* of the rigid head and by every type-correct
  *projection*. The search tree is explored breadth-first, so unifiers come out in
  order of increasing search depth.

  Flex-flex pairs are never enumerated (pre-unification). They are closed off when a
  unifier is reported: pattern pairs by their most general unifier (`F xs = F ys`
  and `F xs = G ys`), other pairs by the trivial binding of both heads to the same
  fresh constant function. All bindings are instances, so every reported unifier is
  sound for the `:subst` kernel rule; only completeness is lost.

  The search is bounded by `:max_depth` (imitation/projection steps per branch),
  `:max_unifiers` and `:max_steps` (expanded configurations). Every cut-off branch,
  truncated search and trivially closed flex-flex pair is counted in `cutoffs` so the
  prover can tell an exhausted search from a saturated one.
  """

  import Bitwise

  alias Astraea.Arena
  alias Astraea.Calculus.Terms

  @tag_bvar 2
  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8
  @tag_forall 9

  @flag_has_bvar 0x01
  @flag_has_fvar 0x02

  @default_max_depth 2
  @default_max_unifiers 2
  @default_max_steps 24
  @default_max_constraints 2
  @default_max_constrained 2

  @type pair :: {Arena.term_id(), Arena.term_id()}
  @type result :: {Arena.t(), non_neg_integer(), [Arena.subst()], non_neg_integer()}
  @type constrained :: {Arena.subst(), [pair()]}
  @type constrained_result ::
          {Arena.t(), non_neg_integer(), [Arena.subst()], [constrained()], non_neg_integer()}

  @doc """
  Returns up to `:max_unifiers` pre-unifiers of all `pairs` (closed terms), each
  restricted to the free variables of the problem and fully resolved (no binding
  refers to another bound variable of the same unifier).

  `next_fvar` is the first free-variable id the search may use for fresh variables;
  the returned counter is past every fresh variable used in a returned unifier.
  """
  @spec unifiers(Arena.t(), [pair()], non_neg_integer(), keyword()) :: result()
  def unifiers(arena, pairs, next_fvar, opts \\ [])

  def unifiers(%Arena{native: ref} = arena, pairs, next_fvar, opts) when not is_nil(ref) do
    opts = parse_opts(opts)

    {nf, substs, cutoffs} =
      Astraea.Native.nif_arena_unify(
        ref,
        pairs,
        next_fvar,
        opts.max_depth,
        opts.max_unifiers,
        opts.max_steps
      )

    {arena, nf, substs, cutoffs}
  end

  def unifiers(%Arena{} = arena, pairs, next_fvar, opts) do
    if fo_eligible_opts?(opts) do
      case pairs do
        [] ->
          {arena, next_fvar, [%{}], 0}

        _ ->
          case fo_unify_dispatch(arena, pairs) do
            :fail ->
              {arena, next_fvar, [], 0}

            {:ok, arena, solved} ->
              {arena, next_fvar, [solved], 0}

            :fallback ->
              huet_unifiers(arena, pairs, next_fvar, opts)
          end
      end
    else
      huet_unifiers(arena, pairs, next_fvar, opts)
    end
  end

  @doc """
  Like `unifiers/4`, but also returns up to `:max_constrained` partial substitutions paired
  with their remaining closed disagreement constraints (each with at most `:max_constraints`
  pairs) when either:

    * pre-unification finds no full unifiers and hits a depth or step bound, or
    * pre-unification falls back to trivial constant-function closing of a non-pattern,
      non-decomposable flex-flex pair (in which case both the solved unifiers and the
      non-lossy flex-flex constraints are returned).
  """
  @spec unifiers_with_constraints(Arena.t(), [pair()], non_neg_integer(), keyword()) ::
          constrained_result()
  def unifiers_with_constraints(arena, pairs, next_fvar, opts \\ [])

  def unifiers_with_constraints(%Arena{native: ref} = arena, pairs, next_fvar, opts)
      when not is_nil(ref) do
    opts = parse_constrained_opts(opts)

    {nf, substs, constraints, cutoffs} =
      Astraea.Native.nif_arena_unify_with_constraints(
        ref,
        pairs,
        next_fvar,
        opts.max_depth,
        opts.max_unifiers,
        opts.max_steps,
        opts.max_constraints,
        opts.max_constrained
      )

    {arena, nf, substs, constraints, cutoffs}
  end

  def unifiers_with_constraints(%Arena{} = arena, pairs, next_fvar, opts) do
    if fo_eligible_opts?(opts) do
      case pairs do
        [] ->
          {arena, next_fvar, [%{}], [], 0}

        _ ->
          case fo_unify_dispatch(arena, pairs) do
            :fail ->
              {arena, next_fvar, [], [], 0}

            {:ok, arena, solved} ->
              {arena, next_fvar, [solved], [], 0}

            :fallback ->
              huet_unifiers_with_constraints(arena, pairs, next_fvar, opts)
          end
      end
    else
      huet_unifiers_with_constraints(arena, pairs, next_fvar, opts)
    end
  end

  @doc false
  @spec huet_unifiers(Arena.t(), [pair()], non_neg_integer(), keyword()) :: result()
  def huet_unifiers(%Arena{} = arena, pairs, next_fvar, opts \\ []) do
    opts = parse_opts(opts)

    root = %{
      todo: Enum.map(pairs, fn {s, t} -> {s, t, 0} end),
      flex_rigid: [],
      flex_flex: [],
      subst: %{},
      depth: 0
    }

    ctx = %{arena: arena, next_fvar: next_fvar, cutoffs: 0}
    {ctx, substs} = search(:queue.from_list([root]), ctx, [], 0, opts.max_steps, opts)

    case substs do
      [] ->
        {ctx.arena, ctx.next_fvar, [], ctx.cutoffs}

      [subst] when map_size(subst) == 0 ->
        {ctx.arena, ctx.next_fvar, [%{}], ctx.cutoffs}

      _ ->
        domain = pairs_domain(arena, pairs)
        {unifiers, ctx} = Enum.map_reduce(substs, ctx, &restrict(&2, &1, domain))
        {ctx.arena, ctx.next_fvar, Enum.uniq(unifiers), ctx.cutoffs}
    end
  end

  defp huet_unifiers_with_constraints(arena, pairs, next_fvar, opts) do
    opts = parse_constrained_opts(opts)

    root = %{
      todo: Enum.map(pairs, fn {s, t} -> {s, t, 0} end),
      flex_rigid: [],
      flex_flex: [],
      subst: %{},
      depth: 0
    }

    ctx = %{arena: arena, next_fvar: next_fvar, cutoffs: 0}

    {ctx, substs, deferred, ff_deferred} =
      if opts.max_constrained <= 0 or opts.max_constraints <= 0 do
        {ctx, substs} = search(:queue.from_list([root]), ctx, [], 0, opts.max_steps, opts)
        {ctx, substs, [], []}
      else
        max_def = opts.max_constrained * 4

        search_with_constraints(
          :queue.from_list([root]),
          ctx,
          [],
          0,
          [],
          0,
          [],
          0,
          max_def,
          opts.max_steps,
          opts
        )
      end

    cond do
      substs == [%{}] and ff_deferred == [] ->
        {ctx.arena, ctx.next_fvar, [%{}], [], ctx.cutoffs}

      substs != [] ->
        domain = pairs_domain(arena, pairs)
        {unifiers, ctx} = Enum.map_reduce(substs, ctx, &restrict(&2, &1, domain))

        {constraints, ctx} =
          if ff_deferred != [] do
            finalize_deferred(ctx, ff_deferred, domain, opts)
          else
            {[], ctx}
          end

        {ctx.arena, ctx.next_fvar, Enum.uniq(unifiers), constraints, ctx.cutoffs}

      deferred != [] or ff_deferred != [] ->
        domain = pairs_domain(arena, pairs)
        {constraints, ctx} = finalize_deferred(ctx, deferred ++ ff_deferred, domain, opts)
        {ctx.arena, ctx.next_fvar, [], constraints, ctx.cutoffs}

      true ->
        {ctx.arena, ctx.next_fvar, [], [], ctx.cutoffs}
    end
  end

  defp parse_opts([]),
    do: %{
      max_depth: @default_max_depth,
      max_unifiers: @default_max_unifiers,
      max_steps: @default_max_steps
    }

  defp parse_opts(opts) do
    %{
      max_depth: Keyword.get(opts, :max_depth, @default_max_depth),
      max_unifiers: Keyword.get(opts, :max_unifiers, @default_max_unifiers),
      max_steps: Keyword.get(opts, :max_steps, @default_max_steps)
    }
  end

  defp parse_constrained_opts([]),
    do: %{
      max_depth: @default_max_depth,
      max_unifiers: @default_max_unifiers,
      max_steps: @default_max_steps,
      max_constraints: @default_max_constraints,
      max_constrained: @default_max_constrained
    }

  defp parse_constrained_opts(opts) do
    %{
      max_depth: Keyword.get(opts, :max_depth, @default_max_depth),
      max_unifiers: Keyword.get(opts, :max_unifiers, @default_max_unifiers),
      max_steps: Keyword.get(opts, :max_steps, @default_max_steps),
      max_constraints: Keyword.get(opts, :max_constraints, @default_max_constraints),
      max_constrained: Keyword.get(opts, :max_constrained, @default_max_constrained)
    }
  end

  defp pairs_domain(arena, pairs) do
    Enum.reduce(pairs, MapSet.new(), fn {s, t}, acc ->
      acc = if Terms.has_fvar?(arena, s), do: MapSet.union(acc, Arena.free_vars(arena, s)), else: acc
      if Terms.has_fvar?(arena, t), do: MapSet.union(acc, Arena.free_vars(arena, t)), else: acc
    end)
  end

  # ---------------------------------------------------------------------------
  # First-order / rigid-and-bare-variable syntactic unification fast path
  # ---------------------------------------------------------------------------
  # Handles rigid decomposition and bare-variable bindings directly over Arena
  # nodes — including arrow-typed rigid terms and bare arrow-typed variables —
  # without computing `free_vars`, allocating search queues, or calling
  # `Terms.view`. Whenever any genuine higher-order feature is encountered
  # (lambdas, quantifiers, flex-headed applications, bound-head occurs checks,
  # or non-rigid occurs checks), it returns `:fallback` and delegates to full
  # Huet pre-unification.
  #
  # Invariant: every variable bound in `subst` is bound to a closed term (no
  # loose bvars) that is not a `@tag_lam`. If a bound arrow-typed variable later
  # appears as the head of an application (in `peel_fo_spine`, `fo_rigid_head?`,
  # or `fo_occurs_check_spine`), the fast path immediately returns `:fallback`.

  defp fo_eligible_opts?([]), do: true

  defp fo_eligible_opts?(opts) do
    Keyword.get(opts, :max_unifiers, @default_max_unifiers) >= 1 and
      Keyword.get(opts, :max_steps, @default_max_steps) >= 1
  end

  defp fo_unify_dispatch(%Arena{native: ref} = arena, pairs) when not is_nil(ref) do
    case Astraea.Native.nif_arena_fo_unify(ref, pairs) do
      {:ok, solved} -> {:ok, arena, solved}
      :fail -> :fail
      :fallback -> :fallback
    end
  end

  defp fo_unify_dispatch(arena, pairs) do
    case fo_unify(arena, pairs, %{}) do
      :fail ->
        :fail

      {:ok, raw_subst} ->
        {arena, solved} = resolve_fo_subst(arena, raw_subst)
        {:ok, arena, solved}

      :fallback ->
        :fallback
    end
  end

  defp fo_unify(_arena, [], subst), do: {:ok, subst}

  defp fo_unify(arena, [{s0, t0} | rest], subst) do
    if s0 == t0 do
      fo_unify(arena, rest, subst)
    else
      {s, {ts, fs, ty_s, ls, rs}} = deref_fo(arena, s0, subst)
      {t, {tt, ft, ty_t, lt, rt}} = deref_fo(arena, t0, subst)

      cond do
        s == t ->
          fo_unify(arena, rest, subst)

        ty_s != ty_t ->
          :fail

        ts == @tag_lam or tt == @tag_lam or ts == @tag_forall or tt == @tag_forall ->
          :fallback

        ts == @tag_fvar ->
          fo_bind(arena, ls, t, ft, rest, subst)

        tt == @tag_fvar ->
          fo_bind(arena, lt, s, fs, rest, subst)

        ts == @tag_app and tt == @tag_app ->
          with {:ok, hs, args_s} <- peel_fo_spine(arena, ls, [rs]),
               {:ok, ht, args_t} <- peel_fo_spine(arena, lt, [rt]) do
            if hs == ht do
              case zip_pairs(args_s, args_t, rest) do
                {:ok, next_pairs} -> fo_unify(arena, next_pairs, subst)
                :fail -> :fail
              end
            else
              :fail
            end
          end

        ts == @tag_app ->
          if fo_rigid_head?(arena, ls), do: :fail, else: :fallback

        tt == @tag_app ->
          if fo_rigid_head?(arena, lt), do: :fail, else: :fallback

        ts != tt ->
          :fail

        ts == @tag_not ->
          fo_unify(arena, [{ls, lt} | rest], subst)

        ts == @tag_or ->
          fo_unify(arena, [{ls, lt}, {rs, rt} | rest], subst)

        ts == @tag_eq ->
          if Arena.type_of(arena, ls) == Arena.type_of(arena, lt) do
            fo_unify(arena, [{ls, lt}, {rs, rt} | rest], subst)
          else
            :fail
          end

        true ->
          # Distinct hash-consed rigid leaves (const, bvar, skolem, comb)
          :fail
      end
    end
  end

  defp deref_fo(arena, term_id, subst) do
    node = Arena.get_node(arena, term_id)

    case node do
      {@tag_fvar, _, _, var_id, _} when map_size(subst) > 0 ->
        case Map.fetch(subst, var_id) do
          {:ok, rep} -> deref_fo(arena, rep, subst)
          :error -> {term_id, node}
        end

      _ ->
        {term_id, node}
    end
  end

  defp fo_bind(arena, var, t, ft, rest, subst) do
    cond do
      band(ft, @flag_has_bvar) != 0 and Arena.has_loose_bvar?(arena, t, 0) ->
        :fallback

      band(ft, @flag_has_fvar) == 0 ->
        fo_unify(arena, rest, Map.put(subst, var, t))

      map_size(subst) == 0 and not Arena.occurs_fvar?(arena, t, var) ->
        fo_unify(arena, rest, Map.put(subst, var, t))

      true ->
        case fo_occurs_check(arena, t, var, subst) do
          :ok -> fo_unify(arena, rest, Map.put(subst, var, t))
          :fail -> :fail
          :fallback -> :fallback
        end
    end
  end

  defp fo_occurs_check(arena, term_id, target_var, subst) do
    {tag, flags, _ty, left, right} = Arena.get_node(arena, term_id)

    if band(flags, @flag_has_fvar) == 0 do
      :ok
    else
      case tag do
        @tag_fvar ->
          if left == target_var do
            :fail
          else
            case Map.fetch(subst, left) do
              {:ok, rep} -> fo_occurs_check(arena, rep, target_var, subst)
              :error -> :ok
            end
          end

        @tag_app ->
          case fo_occurs_check_spine(arena, term_id, target_var, subst) do
            :flex -> :ok
            other -> other
          end

        @tag_not ->
          if map_size(subst) > 0 do
            # Substituting `subst` might turn `~ (~ X)` into `X` or `~ $true` into `$false`
            # during `beta_eta_norm`; fall back to Huet for exact equivalence.
            :fallback
          else
            fo_occurs_check(arena, left, target_var, subst)
          end

        @tag_eq ->
          case fo_occurs_check(arena, left, target_var, subst) do
            :ok -> fo_occurs_check(arena, right, target_var, subst)
            other -> other
          end

        @tag_or ->
          if map_size(subst) > 0 do
            # Substituting `subst` might turn a disjunct into `$true` and erase `target_var`
            # during `beta_eta_norm`; fall back to Huet for exact equivalence.
            :fallback
          else
            case fo_occurs_check(arena, left, target_var, subst) do
              :ok -> fo_occurs_check(arena, right, target_var, subst)
              other -> other
            end
          end

        t when t in [@tag_lam, @tag_forall] ->
          :fallback

        _ ->
          :ok
      end
    end
  end

  defp fo_occurs_check_spine(arena, term_id, target_var, subst) do
    case Arena.get_node(arena, term_id) do
      {@tag_app, _flags, _ty, fun, arg} ->
        case fo_occurs_check_spine(arena, fun, target_var, subst) do
          :ok ->
            fo_occurs_check(arena, arg, target_var, subst)

          :flex ->
            if Arena.occurs_fvar?(arena, arg, target_var, subst) do
              :fallback
            else
              :flex
            end

          other ->
            other
        end

      {@tag_fvar, _flags, _ty, var_id, _right} ->
        cond do
          var_id == target_var -> :fallback
          is_map_key(subst, var_id) -> :fallback
          true -> :flex
        end

      {@tag_lam, _flags, _ty, _dom, _body} ->
        :fallback

      _ ->
        :ok
    end
  end

  defp peel_fo_spine(arena, term_id, args) do
    case Arena.get_node(arena, term_id) do
      {@tag_app, _, _, fun, arg} -> peel_fo_spine(arena, fun, [arg | args])
      {@tag_fvar, _, _, _, _} -> :fallback
      {@tag_lam, _, _, _, _} -> :fallback
      _ -> {:ok, term_id, args}
    end
  end

  defp fo_rigid_head?(arena, term_id) do
    case Arena.get_node(arena, term_id) do
      {@tag_app, _, _, fun, _arg} -> fo_rigid_head?(arena, fun)
      {@tag_fvar, _, _, _, _} -> false
      {@tag_lam, _, _, _, _} -> false
      _ -> true
    end
  end

  defp zip_pairs([], [], acc), do: {:ok, acc}

  defp zip_pairs([a | as], [b | bs], acc) do
    case zip_pairs(as, bs, acc) do
      {:ok, rest} -> {:ok, [{a, b} | rest]}
      :fail -> :fail
    end
  end

  defp zip_pairs(_, _, _), do: :fail

  defp resolve_fo_subst(arena, raw_subst) when map_size(raw_subst) == 0, do: {arena, %{}}

  defp resolve_fo_subst(arena, raw_subst) when map_size(raw_subst) == 1 do
    {k, v, _} = :maps.next(:maps.iterator(raw_subst))
    {arena, v_norm} = Arena.beta_eta_norm(arena, v)
    if v_norm == v, do: {arena, raw_subst}, else: {arena, %{k => v_norm}}
  end

  defp resolve_fo_subst(arena, raw_subst) do
    Enum.reduce(raw_subst, {arena, %{}}, fn {k, v}, {ar, acc} ->
      {ar, v2} =
        if Terms.has_fvar?(ar, v) do
          Arena.subst_fvar(ar, v, raw_subst)
        else
          {ar, v}
        end

      {ar, v3} = if v2 == v, do: Arena.beta_eta_norm(ar, v2), else: {ar, v2}
      {ar, Map.put(acc, k, v3)}
    end)
  end

  @doc """
  Returns the first pre-unifier of `s` and `t`, or `:error` (convenience for tests).
  """
  @spec unify(Arena.t(), Arena.term_id(), Arena.term_id(), non_neg_integer(), keyword()) ::
          {:ok, Arena.t(), Arena.subst()} | :error
  def unify(%Arena{} = arena, s, t, next_fvar, opts \\ []) do
    case unifiers(arena, [{s, t}], next_fvar, Keyword.put(opts, :max_unifiers, 1)) do
      {arena, _nf, [subst | _], _cut} -> {:ok, arena, subst}
      _ -> :error
    end
  end

  # ---------------------------------------------------------------------------
  # Breadth-first search over configurations
  # ---------------------------------------------------------------------------

  defp search(queue, ctx, found, found_count, steps, opts) do
    cond do
      :queue.is_empty(queue) ->
        {ctx, Enum.reverse(found)}

      found_count >= opts.max_unifiers or steps == 0 ->
        {cut(ctx), Enum.reverse(found)}

      true ->
        {{:value, conf}, rest} = :queue.out(queue)

        case exhaust(ctx, conf) do
          {ctx, :fail} ->
            search(rest, ctx, found, found_count, steps - 1, opts)

          {ctx, {:solved, subst}} ->
            search(rest, ctx, [subst | found], found_count + 1, steps - 1, opts)

          {ctx, {:branch, _pair, %{depth: d}}} when d >= opts.max_depth ->
            search(rest, cut(ctx), found, found_count, steps - 1, opts)

          {ctx, {:branch, pair, conf}} ->
            {ctx, children} = branch(ctx, pair, conf)
            queue = Enum.reduce(children, rest, &:queue.in/2)
            search(queue, ctx, found, found_count, steps - 1, opts)
        end
    end
  end

  defp search_with_constraints(
         queue,
         ctx,
         found,
         found_count,
         deferred,
         def_count,
         ff_deferred,
         ff_count,
         max_def,
         steps,
         opts
       ) do
    cond do
      :queue.is_empty(queue) ->
        {ctx, Enum.reverse(found), Enum.reverse(deferred), Enum.reverse(ff_deferred)}

      found_count >= opts.max_unifiers ->
        {cut(ctx), Enum.reverse(found), [], Enum.reverse(ff_deferred)}

      steps == 0 ->
        deferred =
          if found_count == 0 do
            collect_queue_deferred(:queue.to_list(queue), deferred, def_count, max_def, opts)
          else
            []
          end

        {cut(ctx), Enum.reverse(found), Enum.reverse(deferred), Enum.reverse(ff_deferred)}

      true ->
        {{:value, conf}, rest} = :queue.out(queue)

        case exhaust_for_constraints(ctx, conf, ff_deferred, ff_count, max_def, opts) do
          {{ctx, :fail}, ff_deferred, ff_count} ->
            search_with_constraints(
              rest,
              ctx,
              found,
              found_count,
              deferred,
              def_count,
              ff_deferred,
              ff_count,
              max_def,
              steps - 1,
              opts
            )

          {{ctx, {:solved, subst}}, ff_deferred, ff_count} ->
            search_with_constraints(
              rest,
              ctx,
              [subst | found],
              found_count + 1,
              deferred,
              def_count,
              ff_deferred,
              ff_count,
              max_def,
              steps - 1,
              opts
            )

          {{ctx, {:branch, pair, %{depth: d} = conf}}, ff_deferred, ff_count}
          when d >= opts.max_depth ->
            {deferred, def_count} =
              if found_count == 0 and def_count < max_def do
                rem = [pair | conf.flex_rigid] ++ conf.flex_flex
                maybe_record_deferred(deferred, def_count, max_def, conf.subst, rem, opts)
              else
                {deferred, def_count}
              end

            search_with_constraints(
              rest,
              cut(ctx),
              found,
              found_count,
              deferred,
              def_count,
              ff_deferred,
              ff_count,
              max_def,
              steps - 1,
              opts
            )

          {{ctx, {:branch, pair, conf}}, ff_deferred, ff_count} ->
            {ctx, children} = branch(ctx, pair, conf)
            queue = Enum.reduce(children, rest, &:queue.in/2)

            search_with_constraints(
              queue,
              ctx,
              found,
              found_count,
              deferred,
              def_count,
              ff_deferred,
              ff_count,
              max_def,
              steps - 1,
              opts
            )
        end
    end
  end

  defp collect_queue_deferred([], deferred, _def_count, _max_def, _opts), do: deferred
  defp collect_queue_deferred(_rest, deferred, def_count, max_def, _opts) when def_count >= max_def,
    do: deferred

  defp collect_queue_deferred([conf | rest], deferred, def_count, max_def, opts) do
    rem = conf.todo ++ conf.flex_rigid ++ conf.flex_flex
    {deferred, def_count} = maybe_record_deferred(deferred, def_count, max_def, conf.subst, rem, opts)
    collect_queue_deferred(rest, deferred, def_count, max_def, opts)
  end

  defp maybe_record_deferred(deferred, def_count, max_def, subst, rem, opts) do
    if def_count < max_def and eligible_deferred_rem?(rem, opts.max_constraints) do
      {[{subst, rem} | deferred], def_count + 1}
    else
      {deferred, def_count}
    end
  end

  defp eligible_deferred_rem?([], _max_constraints), do: false
  defp eligible_deferred_rem?(rem, max_constraints), do: check_deferred_rem(rem, max_constraints)

  defp check_deferred_rem([], _rem_cap), do: true
  defp check_deferred_rem(_list, 0), do: false

  defp check_deferred_rem([{_s, _t, 0} | rest], rem_cap),
    do: check_deferred_rem(rest, rem_cap - 1)

  defp check_deferred_rem(_, _), do: false

  defp finalize_deferred(ctx, deferred, domain, opts) do
    {rev_constraints, ctx} =
      Enum.reduce(deferred, {[], ctx}, fn {raw_subst, rem}, {acc, ctx} ->
        case instantiate_deferred_pairs(ctx.arena, rem, raw_subst, []) do
          {:ok, arena, clean_pairs} ->
            clean_pairs = Enum.uniq(clean_pairs)

            if clean_pairs != [] and length(clean_pairs) <= opts.max_constraints do
              {partial_subst, ctx} = restrict(%{ctx | arena: arena}, raw_subst, domain)
              {[{partial_subst, clean_pairs} | acc], ctx}
            else
              {acc, %{ctx | arena: arena}}
            end

          {:reject, arena} ->
            {acc, %{ctx | arena: arena}}
        end
      end)

    constraints =
      rev_constraints
      |> Enum.reverse()
      |> Enum.uniq()
      |> Enum.take(opts.max_constrained)

    {constraints, ctx}
  end

  defp instantiate_deferred_pairs(arena, [], _subst, acc), do: {:ok, arena, Enum.reverse(acc)}

  defp instantiate_deferred_pairs(arena, [{s, t, 0} | rest], subst, acc) do
    {arena, s1} = Terms.instantiate(arena, s, subst)
    {arena, t1} = Terms.instantiate(arena, t, subst)
    {arena, s1} = Arena.beta_eta_norm(arena, s1)
    {arena, t1} = Arena.beta_eta_norm(arena, t1)

    cond do
      s1 == t1 ->
        instantiate_deferred_pairs(arena, rest, subst, acc)

      Arena.type_of(arena, s1) != Arena.type_of(arena, t1) or
        Arena.has_loose_bvar?(arena, s1, 0) or
        Arena.has_loose_bvar?(arena, t1, 0) or
        Terms.fvar?(arena, s1) or
          Terms.fvar?(arena, t1) ->
        {:reject, arena}

      true ->
        instantiate_deferred_pairs(arena, rest, subst, [{s1, t1} | acc])
    end
  end

  defp instantiate_deferred_pairs(arena, _other, _subst, _acc), do: {:reject, arena}

  defp cut(ctx), do: %{ctx | cutoffs: ctx.cutoffs + 1}

  # ---------------------------------------------------------------------------
  # Deterministic rules (Leo-III `detExhaust`)
  # ---------------------------------------------------------------------------

  defp exhaust(ctx, conf) do
    case exhaust_det(ctx, conf) do
      {ctx, {:flex_flex, %{flex_flex: [pair | rest]} = ff_conf}} ->
        close_flex_flex(ctx, pair, %{ff_conf | flex_flex: rest})

      other ->
        other
    end
  end

  defp exhaust_for_constraints(ctx, conf, ff_deferred, ff_count, max_ff, opts) do
    case exhaust_det(ctx, conf) do
      {ctx, {:flex_flex, %{flex_flex: [pair | rest]} = ff_conf}} ->
        {ctx, next_conf, trivial?} =
          close_flex_flex_step_checked(ctx, pair, %{ff_conf | flex_flex: rest})

        {ff_deferred, ff_count} =
          if trivial? and ff_count < max_ff and
               eligible_deferred_rem?(ff_conf.flex_flex, opts.max_constraints) do
            {[{ff_conf.subst, ff_conf.flex_flex} | ff_deferred], ff_count + 1}
          else
            {ff_deferred, ff_count}
          end

        exhaust_for_constraints(ctx, next_conf, ff_deferred, ff_count, max_ff, opts)

      other ->
        {other, ff_deferred, ff_count}
    end
  end

  defp exhaust_det(ctx, %{todo: [pair | rest]} = conf),
    do: step(ctx, pair, %{conf | todo: rest})

  defp exhaust_det(ctx, %{flex_rigid: [pair | rest]} = conf),
    do: {ctx, {:branch, pair, %{conf | flex_rigid: rest}}}

  defp exhaust_det(ctx, %{flex_flex: []} = conf),
    do: {ctx, {:solved, conf.subst}}

  defp exhaust_det(ctx, %{flex_flex: [_ | _]} = conf),
    do: {ctx, {:flex_flex, conf}}

  defp step(ctx, {s0, t0, k}, conf) do
    if s0 == t0 do
      exhaust_det(ctx, conf)
    else
      ty_s0 = Arena.type_of(ctx.arena, s0)
      ty_t0 = Arena.type_of(ctx.arena, t0)

      if ty_s0 != ty_t0 do
        {ctx, :fail}
      else
        {arena, s} = deref_head(ctx.arena, s0, conf.subst)
        {arena, t} = deref_head(arena, t0, conf.subst)
        ctx = %{ctx | arena: arena}

        if s == t do
          exhaust_det(ctx, conf)
        else
          ty_s = if s == s0, do: ty_s0, else: Arena.type_of(arena, s)
          ty_t = if t == t0, do: ty_t0, else: Arena.type_of(arena, t)

          if ty_s != ty_t do
            {ctx, :fail}
          else
            vs = Terms.view(arena, s)
            vt = Terms.view(arena, t)

            # Two rigid eta-short terms of arrow type decompose like their eta-expansions.
            if Terms.arrow_domain(arena, ty_s) != nil and
                 not (match?({:rigid, _, _}, vs) and match?({:rigid, _, _}, vt)) do
              {arena, s1} = Terms.eta_body(arena, s)
              {arena, t1} = Terms.eta_body(arena, t)
              exhaust_det(%{ctx | arena: arena}, %{conf | todo: [{s1, t1, k + 1} | conf.todo]})
            else
              dispatch(ctx, {s, t, k}, vs, vt, conf)
            end
          end
        end
      end
    end
  end

  defp deref_head(arena, term_id, subst) when map_size(subst) == 0, do: {arena, term_id}

  defp deref_head(arena, term_id, subst) do
    {tag, flags, _ty, left, right} = Arena.get_node(arena, term_id)

    if band(flags, @flag_has_fvar) == 0 do
      {arena, term_id}
    else
      case tag do
        @tag_fvar ->
          case Map.fetch(subst, left) do
            {:ok, rep} -> deref_head(arena, rep, subst)
            :error -> {arena, term_id}
          end

        @tag_app ->
          case flex_head_var(arena, left) do
            nil ->
              {arena, term_id}

            var ->
              case Map.fetch(subst, var) do
                {:ok, rep} ->
                  args = peel_app_args(arena, left, [right])
                  {arena, ap} = Terms.mk_apps(arena, rep, args)
                  {arena, app} = Arena.beta_eta_norm(arena, ap)
                  deref_head(arena, app, subst)

                :error ->
                  {arena, term_id}
              end
          end

        _ ->
          {arena, term_id}
      end
    end
  end

  defp flex_head_var(arena, term_id) do
    case Arena.get_node(arena, term_id) do
      {@tag_app, _, _, fun, _arg} -> flex_head_var(arena, fun)
      {@tag_fvar, _, _, var, _} -> var
      _ -> nil
    end
  end

  defp peel_app_args(arena, term_id, args) do
    case Arena.get_node(arena, term_id) do
      {@tag_app, _, _, fun, arg} -> peel_app_args(arena, fun, [arg | args])
      _ -> args
    end
  end

  defp dispatch(ctx, {_s, _t, k}, {:rigid, h, cs}, {:rigid, h, ds}, conf)
       when length(cs) == length(ds) do
    exhaust_det(ctx, %{conf | todo: prepend_rigid_pairs(cs, ds, k, conf.todo)})
  end

  defp dispatch(ctx, _pair, {:rigid, _, _}, {:rigid, _, _}, _conf), do: {ctx, :fail}

  defp dispatch(ctx, {s, t, k} = pair, {:flex, f, as}, {:flex, g, bs}, conf) do
    with :postpone <- try_bind(ctx, f, as, t, k, conf.subst),
         :postpone <- try_bind(ctx, g, bs, s, k, conf.subst) do
      exhaust_det(ctx, %{conf | flex_flex: [pair | conf.flex_flex]})
    else
      result -> continue_bind(ctx, result, conf)
    end
  end

  defp dispatch(ctx, {s, t, k}, {:rigid, _, _} = rv, {:flex, _, _} = fv, conf),
    do: dispatch(ctx, {t, s, k}, fv, rv, conf)

  defp dispatch(ctx, {_s, t, k} = pair, {:flex, f, as}, {:rigid, _, _}, conf) do
    case try_bind(ctx, f, as, t, k, conf.subst) do
      :postpone -> exhaust_det(ctx, %{conf | flex_rigid: conf.flex_rigid ++ [pair]})
      result -> continue_bind(ctx, result, conf)
    end
  end

  defp prepend_rigid_pairs([], [], _k, todo), do: todo

  defp prepend_rigid_pairs([{c, shift} | cs], [{d, shift} | ds], k, todo) do
    [{c, d, k + shift} | prepend_rigid_pairs(cs, ds, k, todo)]
  end

  defp continue_bind(ctx, :fail, _conf), do: {ctx, :fail}

  defp continue_bind(_ctx, {:bind, ctx, var, binding}, conf),
    do: exhaust_det(ctx, rebind(conf, var, binding))

  # Adds `var := binding` and moves postponed pairs back to the work list, since
  # they may have become decomposable.
  defp rebind(conf, var, binding) do
    %{
      conf
      | subst: Map.put(conf.subst, var, binding),
        todo: conf.todo ++ conf.flex_rigid ++ conf.flex_flex,
        flex_rigid: [],
        flex_flex: []
    }
  end

  # Pattern fast path (Leo-III `BindRule` generalised to Miller patterns).
  defp try_bind(ctx, f, args, t0, k, subst) do
    arena = ctx.arena
    var = var_id(arena, f)

    case pattern_indices(arena, args, k) do
      {:ok, idxs} ->
        {arena, t} = Terms.instantiate(arena, t0, subst)
        ctx = %{ctx | arena: arena}

        cond do
          not Arena.occurs_fvar?(arena, t, var) ->
            abstract(ctx, var, args, idxs, t)

          rigid_occurs?(arena, var, t) ->
            :fail

          true ->
            :postpone
        end

      :error ->
        :postpone
    end
  end

  defp abstract(ctx, var, args, idxs, t) do
    n = length(idxs)
    renaming = idxs |> Enum.with_index() |> Map.new(fn {i, j} -> {i, n - 1 - j} end)

    case Terms.rename_loose(ctx.arena, t, renaming) do
      {:ok, arena, body} ->
        {arena, binding} = Terms.mk_lams(arena, Enum.map(args, &Arena.type_of(arena, &1)), body)
        {:bind, %{ctx | arena: arena}, var, binding}

      :error ->
        if not Terms.has_fvar?(ctx.arena, t) or rigid_bvar_escape?(ctx.arena, t, renaming, 0) do
          :fail
        else
          :postpone
        end
    end
  end

  defp rigid_bvar_escape?(arena, term_id, renaming, depth) do
    case Terms.view(arena, term_id) do
      {:flex, _f, _args} ->
        false

      {:rigid, _head, args} ->
        case Arena.get_node(arena, term_id) do
          {@tag_bvar, _, _, idx, _} ->
            idx >= depth and not Map.has_key?(renaming, idx - depth)

          _ ->
            Enum.any?(args, fn {arg, shift} ->
              rigid_bvar_escape?(arena, arg, renaming, depth + shift)
            end)
        end

      {:lam, _dom, body} ->
        rigid_bvar_escape?(arena, body, renaming, depth + 1)
    end
  end

  # Distinct bound variables, all bound inside the `k` common binders.
  defp pattern_indices(_arena, [], _k), do: {:ok, []}
  defp pattern_indices(_arena, _args, 0), do: :error

  defp pattern_indices(arena, [a], k) do
    case Arena.get_node(arena, a) do
      {@tag_bvar, _, _, idx, _} when idx < k -> {:ok, [idx]}
      _ -> :error
    end
  end

  defp pattern_indices(arena, args, k), do: collect_pattern_indices(arena, args, k, 0, [])

  defp collect_pattern_indices(_arena, [], _k, _seen, acc), do: {:ok, :lists.reverse(acc)}

  defp collect_pattern_indices(arena, [a | rest], k, seen, acc) do
    case Arena.get_node(arena, a) do
      {@tag_bvar, _, _, idx, _} when idx < k ->
        bit = bsl(1, idx)

        if band(seen, bit) == 0 do
          collect_pattern_indices(arena, rest, k, bor(seen, bit), [idx | acc])
        else
          :error
        end

      _ ->
        :error
    end
  end

  # `F` occurs below a path of rigid heads of `t`: no unifier exists when `F` is a pattern.
  defp rigid_occurs?(arena, var, t) do
    case Terms.view(arena, t) do
      {:flex, _g, _args} -> false
      {:rigid, _h, cs} -> Enum.any?(cs, fn {c, _} -> on_rigid_path?(arena, var, c) end)
      {:lam, _dom, body} -> rigid_occurs?(arena, var, body)
    end
  end

  defp on_rigid_path?(arena, var, t) do
    case Terms.view(arena, t) do
      {:flex, g, _args} -> var_id(arena, g) == var
      _ -> rigid_occurs?(arena, var, t)
    end
  end

  defp var_id(arena, fvar_node), do: elem(Arena.get_node(arena, fvar_node), 3)

  # ---------------------------------------------------------------------------
  # Nondeterministic rules: imitation and projection
  # ---------------------------------------------------------------------------

  defp branch(ctx, {s, t, _k} = pair, conf) do
    {flex, rigid} = if Terms.flex?(ctx.arena, s), do: {s, t}, else: {t, s}
    {f, _args} = Terms.spine(ctx.arena, flex)
    {taus, beta} = Terms.arrow_types(ctx.arena, Arena.type_of(ctx.arena, f))
    {:rigid, head, _} = Terms.view(ctx.arena, rigid)

    {ctx, imitation} = imitation(ctx, taus, head)
    {ctx, projections} = projections(ctx, taus, beta)

    children =
      for binding <- imitation ++ projections do
        conf
        |> Map.put(:todo, [pair])
        |> rebind(var_id(ctx.arena, f), binding)
        |> Map.update!(:depth, &(&1 + 1))
      end

    {ctx, children}
  end

  # A bound variable of the common binder prefix cannot be imitated (it would escape).
  defp imitation(ctx, taus, {:sym, h}) do
    if Terms.bvar?(ctx.arena, h), do: {ctx, []}, else: wrap(build(ctx, taus, {:sym, h}))
  end

  defp imitation(ctx, taus, head), do: wrap(build(ctx, taus, head))

  defp projections(ctx, taus, beta) do
    taus
    |> Enum.with_index()
    |> Enum.filter(fn {tau, _j} -> elem(Terms.arrow_types(ctx.arena, tau), 1) == beta end)
    |> Enum.map_reduce(ctx, fn {_tau, j}, ctx -> swap(build(ctx, taus, {:project, j})) end)
    |> swap()
  end

  defp wrap({ctx, binding}), do: {ctx, [binding]}

  @doc """
  Huet's partial binding for a variable of type `taus > b`: `^ [xs]: h @ (H1 @ xs) ...
  @ (Hm @ xs)` with fresh `Hi`, where `h` is a symbol (`{:sym, id}`), a connective
  (`{:eq, ty}`, `:not`, `:or`, `{:forall, ty}`) or the projection `{:project, j}`
  onto the `j`-th bound variable. Shared with primitive substitution.
  """
  @spec partial_binding(
          Arena.t(),
          non_neg_integer(),
          [Arena.type_id()],
          Terms.head() | {:project, non_neg_integer()}
        ) ::
          {Arena.t(), non_neg_integer(), Arena.term_id()}
  def partial_binding(%Arena{} = arena, next_fvar, taus, head) do
    {ctx, binding} = build(%{arena: arena, next_fvar: next_fvar, cutoffs: 0}, taus, head)
    {ctx.arena, ctx.next_fvar, binding}
  end

  defp build(ctx, taus, {:sym, h}) do
    {sigmas, _} = Terms.arrow_types(ctx.arena, Arena.type_of(ctx.arena, h))
    {ctx, args} = fresh_apps(ctx, taus, sigmas)
    lam(ctx, taus, &Terms.mk_apps(&1, h, args))
  end

  defp build(ctx, taus, {:project, j}) do
    tau = Enum.at(taus, j)
    {rhos, _} = Terms.arrow_types(ctx.arena, tau)
    {ctx, args} = fresh_apps(ctx, taus, rhos)
    {arena, xj} = Arena.mk_bvar(ctx.arena, length(taus) - 1 - j, tau)
    lam(%{ctx | arena: arena}, taus, &Terms.mk_apps(&1, xj, args))
  end

  defp build(ctx, taus, {:eq, ty}) do
    {ctx, [l, r]} = fresh_apps(ctx, taus, [ty, ty])
    lam(ctx, taus, &Arena.mk_eq(&1, l, r))
  end

  defp build(ctx, taus, :not) do
    {ctx, [a]} = fresh_apps(ctx, taus, [Arena.ty_o()])
    lam(ctx, taus, &Arena.mk_not(&1, a))
  end

  defp build(ctx, taus, :or) do
    {ctx, [l, r]} = fresh_apps(ctx, taus, [Arena.ty_o(), Arena.ty_o()])
    lam(ctx, taus, &Arena.mk_or(&1, l, r))
  end

  defp build(ctx, taus, {:forall, dom}) do
    # Inside the quantifier the prefix `xs` is shifted by one and `Y` is `BVar(0)`.
    {ctx, body} = fresh_app(ctx, taus ++ [dom], Arena.ty_o())
    lam(ctx, taus, &Arena.mk_forall(&1, dom, body))
  end

  defp lam(ctx, taus, mk_body) do
    {arena, body} = mk_body.(ctx.arena)
    {arena, binding} = Terms.mk_lams(arena, taus, body)
    {%{ctx | arena: arena}, binding}
  end

  defp fresh_apps(ctx, taus, sigmas) do
    {apps, ctx} =
      Enum.map_reduce(sigmas, ctx, fn sigma, ctx -> swap(fresh_app(ctx, taus, sigma)) end)

    {ctx, apps}
  end

  # `H @ X1 @ ... @ Xn` for a fresh `H: taus > sigma` and the binder prefix `taus`.
  defp fresh_app(ctx, taus, sigma) do
    {arena, h} = fresh_var(ctx.arena, ctx.next_fvar, taus, sigma)
    {arena, xs} = Terms.bound_args(arena, taus)
    {arena, app} = Terms.mk_apps(arena, h, xs)
    {%{ctx | arena: arena, next_fvar: ctx.next_fvar + 1}, app}
  end

  defp fresh_var(arena, id, taus, sigma) do
    {arena, ty} = Terms.mk_arrows(arena, taus, sigma)
    Arena.mk_fvar(arena, id, ty)
  end

  defp swap({a, b}), do: {b, a}

  # ---------------------------------------------------------------------------
  # Closing flex-flex constraints (Leo-III `FlexFlexUni` / `PatternUni.flexflex`)
  # ---------------------------------------------------------------------------

  defp close_flex_flex(ctx, pair, conf) do
    {ctx, next_conf, _trivial?} = close_flex_flex_step_checked(ctx, pair, conf)
    exhaust(ctx, next_conf)
  end

  defp close_flex_flex_step_checked(ctx, {s0, t0, k} = pair, conf) do
    {arena, s} = Terms.instantiate(ctx.arena, s0, conf.subst)
    {arena, t} = Terms.instantiate(arena, t0, conf.subst)
    ctx = %{ctx | arena: arena}

    if s == t do
      {ctx, conf, false}
    else
      {f, as} = Terms.spine(arena, s)
      {g, bs} = Terms.spine(arena, t)

      {ctx, bindings, pairs, trivial?} =
        with {:ok, ia} <- pattern_indices(arena, as, k),
             {:ok, ib} <- pattern_indices(arena, bs, k) do
          {ctx, bindings} = pattern_flex_flex(ctx, {f, ia}, {g, ib})
          {ctx, bindings, [pair], false}
        else
          :error -> non_pattern_flex_flex(cut(ctx), {f, as}, {g, bs}, pair)
        end

      conf = Enum.reduce(bindings, conf, fn {var, b}, cf -> rebind(cf, var, b) end)

      todo =
        case pairs do
          [single] -> [single | conf.todo]
          _ -> pairs ++ conf.todo
        end

      {ctx, %{conf | todo: todo}, trivial?}
    end
  end

  # Outside the pattern fragment: decompose `F as = G bs` into `F := G` and `as = bs`
  # (a unifier, not a most general one) unless two arguments clash rigidly, else bind
  # both heads to the same fresh constant function.
  defp non_pattern_flex_flex(ctx, {f, as}, {g, bs}, {_s, _t, k} = pair) do
    arena = ctx.arena

    if decomposable_flex_flex?(arena, f, as, g, bs) do
      bindings = if f == g, do: [], else: [{var_id(arena, f), g}]
      {ctx, bindings, Enum.zip_with(as, bs, &{&1, &2, k}), false}
    else
      {ctx, bindings} = trivial_flex_flex(ctx, f, g)
      {ctx, bindings, [pair], true}
    end
  end

  defp decomposable_flex_flex?(arena, f, as, g, bs) do
    Arena.type_of(arena, f) == Arena.type_of(arena, g) and no_arg_clash?(arena, as, bs)
  end

  defp no_arg_clash?(_arena, [], []), do: true

  defp no_arg_clash?(arena, [a | as], [b | bs]) do
    if clash?(arena, a, b), do: false, else: no_arg_clash?(arena, as, bs)
  end

  defp no_arg_clash?(_arena, _, _), do: false

  defp clash?(_arena, a, a), do: false

  defp clash?(arena, a, b) do
    case rigid_head(arena, a) do
      :non_rigid ->
        false

      h1 ->
        case rigid_head(arena, b) do
          :non_rigid -> false
          h2 -> h1 != h2
        end
    end
  end

  defp rigid_head(arena, term_id) do
    case Arena.get_node(arena, term_id) do
      {@tag_eq, _, _, l, _} -> {:eq, Arena.type_of(arena, l)}
      {@tag_not, _, _, _, _} -> :not
      {@tag_or, _, _, _, _} -> :or
      {@tag_forall, _, _, dom, _} -> {:forall, dom}
      {@tag_lam, _, _, _, _} -> :non_rigid
      {@tag_fvar, _, _, _, _} -> :non_rigid
      {@tag_app, _, _, fun, _} -> rigid_spine_head(arena, fun)
      _ -> {:sym, term_id}
    end
  end

  defp rigid_spine_head(arena, term_id) do
    case Arena.get_node(arena, term_id) do
      {@tag_app, _, _, fun, _} -> rigid_spine_head(arena, fun)
      {@tag_fvar, _, _, _, _} -> :non_rigid
      _ -> {:sym, term_id}
    end
  end

  # `F xs = F ys`: keep the arguments where `xs` and `ys` agree.
  defp pattern_flex_flex(ctx, {f, ia}, {f, ib}) do
    keep = for {{x, y}, j} <- Enum.with_index(Enum.zip(ia, ib)), x == y, do: j
    {ctx, binding} = restricted_binding(ctx, f, keep)
    {ctx, [{var_id(ctx.arena, f), binding}]}
  end

  # `F xs = G ys`: both become `H` applied to the bound variables they share.
  defp pattern_flex_flex(ctx, {f, ia}, {g, ib}) do
    common = Enum.filter(ia, &(&1 in ib))
    positions = fn idxs -> Enum.map(common, fn i -> Enum.find_index(idxs, &(&1 == i)) end) end
    {ctx, h} = shared_head(ctx, f, positions.(ia))
    {ctx, bf} = binding_with_head(ctx, f, positions.(ia), h)
    {ctx, bg} = binding_with_head(ctx, g, positions.(ib), h)
    {ctx, [{var_id(ctx.arena, f), bf}, {var_id(ctx.arena, g), bg}]}
  end

  defp trivial_flex_flex(ctx, f, g) do
    {ctx, h} = shared_head(ctx, f, [])
    {ctx, bf} = binding_with_head(ctx, f, [], h)
    {ctx, bg} = binding_with_head(ctx, g, [], h)
    {ctx, Enum.uniq_by([{var_id(ctx.arena, f), bf}, {var_id(ctx.arena, g), bg}], &elem(&1, 0))}
  end

  defp restricted_binding(ctx, f, keep) do
    {ctx, h} = shared_head(ctx, f, keep)
    binding_with_head(ctx, f, keep, h)
  end

  # Fresh `H` whose arguments are the `keep` positions of `f`'s argument types.
  defp shared_head(ctx, f, keep) do
    {taus, beta} = Terms.arrow_types(ctx.arena, Arena.type_of(ctx.arena, f))
    {arena, h} = fresh_var(ctx.arena, ctx.next_fvar, Enum.map(keep, &Enum.at(taus, &1)), beta)
    {%{ctx | arena: arena, next_fvar: ctx.next_fvar + 1}, h}
  end

  # `^ [xs]: H @ x_p1 @ ... @ x_pm` for the positions `p` of `f`'s binder prefix.
  defp binding_with_head(ctx, f, positions, h) do
    {taus, _beta} = Terms.arrow_types(ctx.arena, Arena.type_of(ctx.arena, f))
    {arena, xs} = Terms.bound_args(ctx.arena, taus)
    {arena, body} = Terms.mk_apps(arena, h, Enum.map(positions, &Enum.at(xs, &1)))
    {arena, binding} = Terms.mk_lams(arena, taus, body)
    {%{ctx | arena: arena}, binding}
  end

  # ---------------------------------------------------------------------------
  # Solved form
  # ---------------------------------------------------------------------------

  defp restrict(ctx, subst, _domain) when map_size(subst) == 0, do: {%{}, ctx}

  defp restrict(ctx, subst, domain) do
    Enum.reduce(domain, {%{}, ctx}, fn {var, ty}, {acc, ctx} ->
      if Map.has_key?(subst, var) do
        {arena, fv} = Arena.mk_fvar(ctx.arena, var, ty)
        {arena, value} = Arena.subst_fvar(arena, fv, subst)
        {Map.put(acc, var, value), %{ctx | arena: arena}}
      else
        {acc, ctx}
      end
    end)
  end
end
