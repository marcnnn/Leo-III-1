defmodule Astraea.Prover do
  @moduledoc """
  Higher-Order THF0 Given-Clause Micro-Prover & OTP Portfolio Runner.

  Implements a discount-style saturation loop over `Astraea.Arena` terms with:
  - Clause Condensation (`condense_clause/2` via `:subst`)
  - Eager Unit-Clause Subsumption Resolution (`unit_simplify/2` via `:subst` + `:resolve`)
  - Demodulation with KBO-ordered unit equations, forward and backward
    (`Astraea.Engine.Demodulator`, via `:subst` + `:paramod`)
  - Equality Resolution (`~(s = t)` via unification + `:refl` + `:resolve`)
  - Positive & Negative Factoring (`:subst`)
  - Positive Functional Extensionality (`:func_ext` xi-rule)
  - Binary Resolution with higher-order pattern/abstraction unification (`:subst` + `:resolve`)
  - KBO-oriented Superposition / Paramodulation (`:subst` + `:paramod`)
  - Higher-Order Predicate Reflexivity Instantiation (`P := ^ [Z]: (Z = u)`)
  - Forward and backward multiset subsumption (`Astraea.Engine.Subsumption`) behind
    a feature-vector index of the active set (`Astraea.Engine.FVIndex`)

  The passive set is an `Astraea.Engine.PassiveQueue` with Leo-III style weighted
  round-robin selection. No clause is dropped unless a limit option asks for it, so
  with the defaults the loop is refutationally complete relative to its inference
  rules; `stats/1` reports `:discarded_clauses` and `:complete` accordingly.

  Every refutation (`SZS status Theorem`) constructs a minimal DAG of primitive inference
  steps and passes it through `Astraea.ProofChecker.verify_refutation/2` before returning.
  Redundancy elimination only removes clauses from the search state, never steps, so
  deleted clauses remain available as proof ancestors.

  With `:cooperate`, the loop periodically hands its current clause set to external
  provers (Leo-III style cooperation, see `Astraea.External`). An external refutation
  is reconstructed by a seeded sub-search on its unsat core whose proof is spliced onto
  the existing derivations of the core clauses, so cooperation never weakens the LCF
  guarantee unless `:trust_external` is set.
  """

  alias Astraea.{Arena, Clausifier, Evaluator, External, ProofChecker, TptpCorpus, TptpLower}

  alias Astraea.Engine.{
    ClauseModel,
    Csr,
    Demodulator,
    DiscriminationTree,
    Fragment,
    FVIndex,
    HeadIndex,
    LemmaTransfer,
    PassiveQueue,
    Subsumption
  }

  alias Astraea.External.Reconstruct
  alias Astraea.Prover.Guided
  alias Astraea.Portfolio.LemmaBus
  alias Astraea.Input.Arith

  alias Astraea.Calculus.{
    AC,
    ArgCong,
    Avatar,
    BoolHoist,
    Disagreement,
    Choice,
    Cnf,
    DomainConstraint,
    EqFact,
    FingerprintIndex,
    Fluid,
    FuncSpec,
    Induction,
    Injectivity,
    Ordering,
    PrimSubst,
    SpecialInstances,
    Terms,
    Unify
  }

  alias Astraea.Engine.CdclSat

  # Below this remaining budget an external call cannot finish in time.
  @min_external_ms 300

  # Rewrite steps per clause simplification; KBO-decreasing rewriting terminates,
  # this only bounds the cost of long chains.
  @max_rewrites 64

  # Default `:max_input_weight`, see `drop_oversized/2`.
  @max_input_weight 20_000

  # Guessing rules a clause descends from (`inherit_guess/3`), bits of `:guess`;
  # `@guess_prim_subst` also covers the reflexivity instances of
  # `try_ho_pred_instantiation/2`.
  @guess_prim_subst 1
  @guess_choice 2
  @guess_special 4
  @guess_func_spec 8
  @guess_domain 16
  @guess_inverse 32

  # Node tags (u8) matching `Astraea.Arena`
  @tag_const 1
  @tag_bvar 2
  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8
  @tag_forall 9
  @tag_skolem 10

  # Node flag matching `Astraea.Arena`
  @flag_has_fvar 0x02

  defstruct arena: nil,
            steps: %{},
            next_step_id: 1,
            next_fvar_id: 100_000,
            active: [],
            active_by_id: %{},
            active_by_head: %{},
            csr?: true,
            csr_by_head: %{},
            csr_reductions: 0,
            active_fvar_ids: MapSet.new(),
            active_index: nil,
            passive: nil,
            passive_index: nil,
            units: DiscriminationTree.new(),
            unit_count: 0,
            rules: DiscriminationTree.new(),
            seen_clauses: MapSet.new(),
            iterations: 0,
            max_iterations: :infinity,
            max_clause_lits: :infinity,
            max_clause_weight: :infinity,
            max_units: :infinity,
            backward_subsumption: true,
            demodulation: true,
            scoring_mode: :goal_directed,
            sine_filtered: false,
            input_incomplete: [],
            discarded_clauses: 0,
            eval_simplify: false,
            start_reductions: nil,
            max_reductions: :infinity,
            forward_subsumed: 0,
            backward_subsumed: 0,
            rewrites: 0,
            backward_rewritten: 0,
            fluid_inferences: 0,
            induction_goals: [],
            induction_inferences: 0,
            lemma_peers: [],
            lemma_keys: MapSet.new(),
            lemmas_sent: 0,
            lemmas_received: 0,
            wide_equations: false,
            arith: false,
            higher_order: false,
            refuted: nil,
            deadline_ms: nil,
            opts: [],
            ord_opts: %{ordered: false, select: :none, term_ordering: :kbo},
            demod_opts: [bool_rules: false, term_ordering: :kbo],
            fingerprints?: true,
            fingerprint_backend: :auto,
            paramod_flex?: false,
            green_targets?: false,
            flex_resolution: :ground,
            constraint_resolution?: true,
            constraint_flex?: false,
            delayed_unification?: true,
            ur_resolution?: false,
            delayed_inferences: 0,
            fluid_sup?: false,
            fluid_max: 8,
            unify_bounds: [max_depth: 2, max_unifiers: 2, max_steps: 24],
            throttled_unify_bounds: [max_depth: 1, max_unifiers: 1, max_steps: 8],
            unify_cutoff_throttle: 96,
            iter_cutoffs: 0,
            lazy_resolvents?: true,
            lazy_min_lits: 5,
            enqueue_subsumption?: false,
            subsumption_method: :matching,
            no_ord_check: [],
            lemma_bus?: false,
            cooperate: [],
            coop_interval: 40,
            coop_max_jobs: 1,
            coop_max_clauses: 400,
            coop_last_dispatch: 0,
            coop_inflight: %{},
            coop_input: [],
            coop_formulas: [],
            coop_log: [],
            unification_cutoffs: 0,
            fp_index: nil,
            choice_done: MapSet.new(),
            choice_axioms: %{},
            avatar: false,
            sat_solver: nil,
            sat_atom_map: %{},
            sat_var_by_atom: %{},
            sat_unit_comps: %{},
            sat_clauses: %{},
            next_sat_var: 1,
            avatar_splits: 0,
            avatar_unchecked: false,
            avatar_model: true,
            avatar_branch: :first,
            sat_model: %{},
            sat_dirty: false,
            avatar_models: 0,
            locked: %{},
            locked_reduced: %{},
            sos: false,
            sos_ids: MapSet.new(),
            goal_ids: nil,
            domains: %{},
            domain_instances: 0,
            inverses: %{},
            despaired: false,
            guided: nil,
            clause_features: false,
            conj_syms: MapSet.new(),
            conj_weight?: false,
            non_conj_weight: 4,
            trace: nil,
            levels: nil,
            guesses: nil,
            guess_ctx: 0,
            demod_dead: {-1, MapSet.new()}

  @type result ::
          {:proved, [ProofChecker.step()], map()}
          | {:saturated, map()}
          | {:resource_out, map()}
          | {:error, term()}

  @doc """
  Loads, lowers, clausifies, and attempts to prove a TPTP THF0 problem file.
  Every discovered refutation is verified by `Astraea.ProofChecker.verify_refutation/2`.
  """
  @spec prove_file(Path.t(), keyword()) :: result()
  def prove_file(path, opts \\ []) do
    case TptpLower.from_file(path, opts) do
      {:ok, lowered} ->
        prove_lowered(lowered, opts)

      {:error, _} = err ->
        err
    end
  end

  @spec prove_string(String.t(), keyword()) :: result()
  def prove_string(source, opts \\ []) do
    case TptpLower.from_string(source, opts) do
      {:ok, lowered} ->
        prove_lowered(lowered, opts)

      {:error, _} = err ->
        err
    end
  end

  @spec prove_lowered(TptpLower.t(), keyword()) :: result()
  def prove_lowered(%TptpLower{} = lowered, opts \\ []) do
    {arena, clauses, info} =
      case Keyword.fetch(opts, :preclausified) do
        {:ok, {arena, clauses, info}} ->
          {arena, clauses, info}

        :error ->
          clausify_opts = clausify_opts(opts)

          clausify_opts =
            if lowered.axiom_counts,
              do: Keyword.put(clausify_opts, :axiom_counts, lowered.axiom_counts),
              else: clausify_opts

          Clausifier.clausify_with_info(lowered, clausify_opts)
      end

    opts =
      opts
      |> Keyword.delete(:preclausified)
      |> Keyword.put(:sine_filtered, info.axioms_dropped > 0)
      |> Keyword.put(:input_incomplete, input_incomplete(lowered, info))

    opts =
      if (Keyword.get(opts, :sos, false) or goal_tracking?(opts)) and
           not Keyword.has_key?(opts, :sos_clauses),
         do: sos_clauses(clauses, info, opts),
         else: opts

    opts =
      if Keyword.get(opts, :cooperate, []) != [] and
           Keyword.get(opts, :cooperate_input, :formulas) == :formulas,
         do: Keyword.put_new(opts, :cooperate_formulas, Map.get(info, :formulas, [])),
         else: opts

    opts =
      if level_weight(opts) > 0 and not Keyword.has_key?(opts, :clause_levels),
        do: Keyword.put(opts, :clause_levels, clause_levels(clauses, info)),
        else: opts

    prove_clauses(arena, clauses, opts)
  end

  # A `:goal` priority in `:pick_ratio` prefers clauses derived from the negated
  # conjecture, which are found like the set of support.
  defp goal_queue?(opts), do: opts |> Keyword.get(:pick_ratio, []) |> Keyword.has_key?(:goal)

  # The learned clause evaluation and its training traces use the goal mark too.
  defp goal_tracking?(opts),
    do: goal_queue?(opts) or clause_model(opts) != nil or Keyword.get(opts, :trace_given, false)

  # `:clause_model` is a model, `false` (none), or unset (`ASTRAEA_CLAUSE_MODEL`).
  defp clause_model(opts) do
    case Keyword.get(opts, :clause_model) do
      nil -> ClauseModel.from_env()
      false -> nil
      model -> ClauseModel.check!(model)
    end
  end

  # With a clause model the `:learned` priority leads the pick ratio, followed by
  # the strategy's own priorities (`:learned_weight` picks per round, default 2 or
  # `ASTRAEA_LEARNED_WEIGHT`).
  defp passive_queue(opts) do
    ratio = Keyword.get(opts, :pick_ratio, score: 3, age: 1)

    ratio =
      if Keyword.has_key?(opts, :clause_levels) and level_weight(opts) > 0,
        do: [{:level, level_weight(opts)} | ratio],
        else: ratio

    case clause_model(opts) do
      nil ->
        PassiveQueue.new(ratio)

      model ->
        scorer = fn item ->
          -ClauseModel.logit(model, ClauseModel.with_goal(item.ml, Map.get(item, :goal, false)))
        end

        weight =
          Keyword.get_lazy(opts, :learned_weight, fn ->
            String.to_integer(System.get_env("ASTRAEA_LEARNED_WEIGHT", "2"))
          end)

        PassiveQueue.new([{:learned, weight} | ratio], scorer)
    end
  end

  # Premise levels (`Astraea.Clausifier`'s `info.clause_levels`, from the premise
  # model's ranking) by input clause index.
  defp clause_levels(clauses, info) do
    levels = Map.get(info, :clause_levels, %{})

    clauses
    |> Enum.with_index()
    |> Enum.flat_map(fn {lits, i} ->
      case Map.fetch(levels, lits) do
        {:ok, level} -> [{i, level}]
        :error -> []
      end
    end)
    |> Map.new()
  end

  # Weight of the `:level` priority (Vampire's SInE-level split queue): clauses
  # whose premises rank low come later. `:level_weight` or `ASTRAEA_LEVEL_WEIGHT`,
  # default 0 (off).
  defp level_weight(opts) do
    Keyword.get_lazy(opts, :level_weight, fn ->
      String.to_integer(System.get_env("ASTRAEA_LEVEL_WEIGHT", "0"))
    end)
  end

  # Constant symbols of the negated-conjecture input clauses (only needed for
  # clause features; oversized clauses are skipped as in `drop_oversized/2`).
  defp conjecture_symbols(arena, clauses, opts) do
    sos = opts |> Keyword.get(:sos_clauses, []) |> MapSet.new()
    limit = Keyword.get(opts, :max_input_weight, @max_input_weight)

    clauses
    |> Enum.with_index()
    |> Enum.filter(fn {lits, i} ->
      MapSet.member?(sos, i) and not oversized_clause?(arena, lits, limit)
    end)
    |> Enum.reduce(MapSet.new(), fn {lits, _i}, acc ->
      Enum.reduce(lits, acc, fn {_pol, id}, a -> ClauseModel.symbols(arena, id, a) end)
    end)
  end

  # Leo-III marks the negated conjecture as set of support (`PropSOS`): the input
  # clauses the clausifier derived from conjectures and `negated_conjecture`
  # formulas (`info.goal_clauses`).
  defp sos_clauses(clauses, info, opts) do
    goal = Map.get(info, :goal_clauses, MapSet.new())

    sos =
      clauses
      |> Enum.with_index()
      |> Enum.filter(fn {lits, _i} -> MapSet.member?(goal, lits) end)
      |> MapSet.new(&elem(&1, 1))

    Keyword.put(opts, :sos_clauses, sos)
  end

  defp oversized_clause?(_arena, _lits, :infinity), do: false

  defp oversized_clause?(arena, lits, limit),
    do: Enum.any?(lits, fn {_pol, id} -> Arena.tree_size_exceeds?(arena, id, limit) end)

  # Fragments whose clause sets are faithful in both directions, so that a model of
  # the clauses is a model of the problem (`$ite`/`$let` are definitional extensions
  # or substitutions, `$distinct` is axiomatized exactly). Proofs found through the
  # other fragments stay valid, but their saturations prove nothing: the modal
  # embedding need not match TPTP's intended semantics (SYO931^1), monomorphization
  # only covers some type instances, and arithmetic beyond ground evaluation, choice,
  # description and tuples are uninterpreted.
  @model_faithful_fragments [:thf, :tff, :fof, :cnf, :ite, :let, :distinct]

  # A truncated CNF lost clauses, so a saturation of it proves nothing.
  defp input_incomplete(%TptpLower{} = lowered, info) do
    truncated = if info.cnf_truncated > 0, do: [:cnf_truncated], else: []

    lowered.incomplete ++
      Enum.reject(lowered.fragments, &(&1 in @model_faithful_fragments)) ++ truncated
  end

  # `Clausifier.clausify_with_info/2` options read from the prover options.
  @clausify_keys [
    :inline_bridges,
    :unfold,
    :max_unfolded_size,
    :lift_lambdas,
    :rename_shared,
    :renaming,
    :renaming_threshold,
    :leibniz_eq,
    :andrews_eq,
    :instantiate_sets,
    :relevance_filter,
    :sine,
    :standard_sine
  ]

  @doc false
  def clausify_opts(opts),
    do: [sine_limit: Keyword.get(opts, :sine_limit, 55)] ++ Keyword.take(opts, @clausify_keys)

  @doc """
  Saturates `input_clauses`. Strategy options:
    * `:timeout_ms` - wall-clock budget (default 2500)
    * `:keep_clauses` - report the active clauses at termination in `stats` as
      `:final_clauses` (with `:arena`; Leo-III `--print-clauses`, default `false`)
    * `:scoring_mode` - clause score for the passive queue (default `:goal_directed`)
    * `:pick_ratio` - passive selection schedule, `{priority, weight}` pairs over
      `:score`, `:age`, `:weight`, `:depth` (default `[score: 3, age: 1]`)
    * `:backward_subsumption`, `:demodulation` - redundancy elimination (default `true`)
    * `:avatar` - AVATAR splitting of unguarded clauses into variable-disjoint
      components (default `false`)
    * `:avatar_model` - with `:avatar`, only clauses whose guards hold in the
      current SAT model take part in the search; the others wait in `locked`
      until a model enables them. `false` keeps every component active
      (default `true`)
    * `:avatar_branch` - the component of a new split the model activates:
      `:first`, `:last` or `{:random, seed}` (default `:first`)
    * `:index_backend` - `Astraea.Engine.FVIndex` backend (default `:auto`)
  Limits, all `:infinity` by default; a clause dropped by `:max_clause_lits` or
  `:max_clause_weight` counts as discarded and makes the run incomplete
  (`stats/1` reports `:complete` and `:incomplete_reasons`):
    * `:max_iterations` - given-clause iterations
    * `:max_clause_lits`, `:max_clause_weight` - generated clauses above both limits
      (weight only for clauses with more than two literals) are discarded
    * `:max_units` - unit clauses kept for unit simplification (no effect on completeness)
  External cooperation:
    * `:cooperate` - external provers to call during search, as names or
      `{name, opts}` (options of `Astraea.External.run/3`, plus `:spec`, `:format`)
    * `:cooperate_interval` - iterations between external calls (default 40)
    * `:cooperate_max_jobs` - calls per external prover running at once (Leo-III
      `--atp-max-jobs`, default 1)
    * `:cooperate_max_clauses` - clauses per call: all input, active and unit
      clauses, then the best-scored passive ones up to this many (default 400)
    * `:cooperate_input` - what stands for the input in every call: `:formulas`
      (default; the preprocessed formulas before the CNF, from `prove_lowered/2`,
      which the external prover clausifies itself, as Leo-III's `initialProblem`)
      or `:clauses` (the input clauses). With `:formulas` the negated conjecture
      has the TPTP role `negated_conjecture`
    * `:cooperate_formulas` - `[{clause, role, cnf}]`, the formulas for `:formulas`
      with their input clauses (set by `prove_lowered/2`; without them the input
      clauses are sent)
    * `:trust_external` - return `{:proved_external, stats}` when an external
      refutation cannot be reconstructed (default `false`)
    * `:announce_unverified` - print a `% Unverified external refutation: ...`
      line when such a refutation is dropped (default `false`)
    * `:seed` - `%{steps:, ids:, next_step_id:, next_fvar_id:}`: the input clauses
      were already derived as steps `ids` of `steps`, so they are not registered as
      axioms and a refutation includes their derivations
    * `:sine_filtered` - the input omits axioms (set by `prove_lowered/2`)
    * `:input_incomplete` - reasons why a model of the input clauses need not be a
      model of the problem (set by `prove_lowered/2`)
    * `:despair_submit` - with `:cooperate`, a run that gives up early (incomplete
      saturation, iteration or reduction limit) hands its clauses to the external
      provers once more and waits for them until the deadline (Leo-III
      `despairSubmit`, default `true`)
  Guided search (Leo-III `--guided`, see `Astraea.Prover.Guided`):
    * `:guided` - ask for commands before every given-clause iteration; the
      deadline no longer ends the run, the other limits do. `kill` ends it with
      `{:resource_out, stats}` where `stats.guided == :killed` (default `false`)
    * `:guided_io` - device the commands are read from and printed to
      (default `:stdio`)
  Leo-III preprocessing and strategy parameters (`RunStrategy`, `Configuration`):
    * `:sos` - set of support (Leo-III `sos`): binary inferences (resolution,
      paramodulation) need a premise descending from the conjecture. The conjecture
      clauses are the indices `:sos_clauses` of `input_clauses` (computed by
      `prove_lowered/2`); without conjecture clauses the option has no effect. The
      run counts as incomplete (default `false`)
    * `:dom_constr` - domain constraints (Leo-III `domConstr`): clauses
      `X = t1 | ... | X = tn` bound the domain of `X`'s type, and clauses with
      variables of that type are also instantiated with the `ti`; at most this
      many instances per clause, `-1` for no bound, `0` off (default `0`)
    * `:injectivity` - derive inverse-function lemmas from injectivity clauses
      (Leo-III `detectInjectivity`, always on there; default `false`)
    * `:ac_simp` - AC normalization by ordered rewriting with a derived
      left-commutativity lemma (Leo-III `acsimp` flag, default `false`)
    * `:instantiate` - special instances for the input clauses only (Leo-III
      `instantiate`, a pre-instantiation level that Leo-III parses but never reads;
      default `false`)
    * `:instantiate_max_depth` - largest derivation depth of a clause that special
      instances apply to (Leo-III `instantiate-maxdepth`, default 2)
  """
  @spec prove_clauses(Arena.t(), [ProofChecker.clause()], keyword()) ::
          result() | {:proved_external, map()}
  def prove_clauses(%Arena{} = arena, input_clauses, opts \\ []) do
    {arena, _} = Arena.mk_const(arena, "$true", :o)
    {arena, _} = Arena.mk_const(arena, "$false", :o)
    arena = if Keyword.get(opts, :native_arena, true), do: Arena.to_native(arena), else: arena

    timeout_ms = Keyword.get(opts, :timeout_ms, 2_500)
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    index_opts = [backend: Keyword.get(opts, :index_backend, :auto)]
    ord_opts = Ordering.opts(opts)
    higher_order = not Fragment.first_order?(arena, input_clauses)
    clause_features = clause_model(opts) != nil or Keyword.get(opts, :trace_given, false)

    {conj_weight?, non_conj_weight} =
      case Keyword.get(opts, :conj_weight, false) do
        false -> {false, 4}
        nil -> {false, 4}
        true -> {true, 4}
        n when is_integer(n) and n >= 1 -> {true, n}
      end

    conj_syms =
      if clause_features or conj_weight?,
        do: conjecture_symbols(arena, input_clauses, opts),
        else: MapSet.new()

    conj_weight? = conj_weight? and MapSet.size(conj_syms) > 0

    if conj_weight? do
      Arena.set_conj_syms(arena, MapSet.to_list(conj_syms), non_conj_weight)
    end

    state = %__MODULE__{
      arena: arena,
      active_index: FVIndex.new(index_opts),
      fp_index: new_fingerprints(opts),
      arith: arithmetic?(arena),
      higher_order: higher_order,
      passive: passive_queue(opts),
      clause_features: clause_features,
      conj_syms: conj_syms,
      conj_weight?: conj_weight?,
      non_conj_weight: non_conj_weight,
      trace: if(Keyword.get(opts, :trace_given, false), do: %{samples: [], alias: %{}}),
      levels: if(Keyword.has_key?(opts, :clause_levels), do: %{}),
      guesses: if(clause_features, do: %{}),
      max_iterations: Keyword.get(opts, :max_iterations, :infinity),
      max_clause_lits: Keyword.get(opts, :max_clause_lits, :infinity),
      max_clause_weight: Keyword.get(opts, :max_clause_weight, :infinity),
      max_units: Keyword.get(opts, :max_units, :infinity),
      backward_subsumption: Keyword.get(opts, :backward_subsumption, true),
      demodulation: Keyword.get(opts, :demodulation, true),
      csr?: Keyword.get(opts, :csr, true),
      ur_resolution?: Keyword.get(opts, :ur_resolution, false),
      scoring_mode: Keyword.get(opts, :scoring_mode, :goal_directed),
      sine_filtered: Keyword.get(opts, :sine_filtered, false),
      input_incomplete: Keyword.get(opts, :input_incomplete, []),
      eval_simplify: Keyword.get(opts, :eval_simplify, false),
      max_reductions: Keyword.get(opts, :max_reductions, :infinity),
      start_reductions: elem(Process.info(self(), :reductions), 1),
      deadline_ms: deadline,
      opts: opts,
      ord_opts: ord_opts,
      demod_opts: [bool_rules: higher_order, term_ordering: ord_opts.term_ordering],
      fingerprints?: Keyword.get(opts, :fingerprints, true),
      fingerprint_backend:
        resolve_fingerprint_backend(Keyword.get(opts, :fingerprint_backend, :auto)),
      paramod_flex?: Keyword.get(opts, :paramod_flex, false),
      green_targets?: Keyword.get(opts, :green_targets, false),
      flex_resolution: Keyword.get(opts, :flex_resolution, :ground),
      constraint_resolution?: Keyword.get(opts, :constraint_resolution, true),
      constraint_flex?: Keyword.get(opts, :constraint_flex, false),
      delayed_unification?: Keyword.get(opts, :delayed_unification, true),
      fluid_sup?: Keyword.get(opts, :fluid_sup, false),
      fluid_max: Keyword.get(opts, :fluid_max, 8),
      unify_bounds: [
        max_depth: Keyword.get(opts, :unify_depth, 2),
        max_unifiers: Keyword.get(opts, :unifier_count, 2),
        max_steps: Keyword.get(opts, :unify_steps, 24)
      ],
      throttled_unify_bounds: [
        max_depth: min(Keyword.get(opts, :unify_depth, 2), 1),
        max_unifiers: min(Keyword.get(opts, :unifier_count, 2), 1),
        max_steps: min(Keyword.get(opts, :unify_steps, 24), 8)
      ],
      unify_cutoff_throttle: Keyword.get(opts, :unify_cutoff_throttle, 96),
      iter_cutoffs: 0,
      lazy_resolvents?: Keyword.get(opts, :lazy_resolvents, true),
      lazy_min_lits: Keyword.get(opts, :lazy_min_lits, 5),
      enqueue_subsumption?: Keyword.get(opts, :enqueue_subsumption, false),
      subsumption_method: Keyword.get(opts, :subsumption, :matching),
      no_ord_check: Keyword.get(opts, :no_ord_check, []),
      lemma_bus?: Keyword.get(opts, :lemma_bus, false),
      cooperate: opts |> Keyword.get(:cooperate, []) |> Enum.map(&normalize_external/1),
      coop_interval: Keyword.get(opts, :cooperate_interval, 40),
      coop_max_jobs: Keyword.get(opts, :cooperate_max_jobs, 1),
      coop_max_clauses: Keyword.get(opts, :cooperate_max_clauses, 400),
      avatar: Keyword.get(opts, :avatar, false),
      avatar_model: Keyword.get(opts, :avatar_model, true),
      avatar_branch: Keyword.get(opts, :avatar_branch, :first),
      sat_solver: if(Keyword.get(opts, :avatar, false), do: CdclSat.new(), else: nil),
      guided:
        if(Keyword.get(opts, :guided, false),
          do: Guided.new(Keyword.get(opts, :guided_io, :stdio)),
          else: nil
        ),
      sos:
        Keyword.get(opts, :sos, false) and
          MapSet.size(Keyword.get(opts, :sos_clauses, MapSet.new())) > 0,
      goal_ids: if(goal_tracking?(opts), do: MapSet.new())
    }

    {state, seed_ids} =
      case Keyword.get(opts, :seed) do
        nil ->
          {state, nil}

        seed ->
          steps_map =
            if is_map(seed.steps),
              do: seed.steps,
              else: Map.new(seed.steps, fn s -> {elem(s, 1), s} end)

          {%{
             state
             | steps: steps_map,
               next_step_id: seed.next_step_id,
               next_fvar_id: max(state.next_fvar_id, seed.next_fvar_id)
           }, seed.ids}
      end

    state =
      if Keyword.get(opts, :induction, false) do
        {arena, goals} = Induction.goals(state.arena, input_clauses)
        %{state | arena: arena, induction_goals: goals}
      else
        state
      end

    case init_clauses(state, input_clauses, seed_ids) do
      {:proved, state, empty_id} ->
        finalize_proof(state, empty_id)

      {:cont, state} ->
        with_gc_tuning(opts, fn -> saturation_loop(state) end)
    end
  end

  # The given-clause loop allocates many short-lived off-heap binaries and NIF
  # resources (NativeArena handles, canonical clause signatures). With the default
  # binary virtual heap (~46k words) every few hundred KB of them force a GC that
  # rescans the whole, large prover heap; on ITP048^1/NUM765^4 that was ~45% of
  # wall time. Raising the thresholds for the loop's lifetime trades a bounded
  # amount of dead-binary memory for far fewer collections.
  @gc_min_bin_vheap 8_000_000
  @gc_min_heap 0

  defp with_gc_tuning(opts, fun) do
    flags =
      [
        min_bin_vheap_size: Keyword.get(opts, :gc_min_bin_vheap, @gc_min_bin_vheap),
        min_heap_size: Keyword.get(opts, :gc_min_heap, @gc_min_heap)
      ]
      |> Enum.filter(fn {_flag, words} -> is_integer(words) and words > 0 end)

    old = Enum.map(flags, fn {flag, words} -> {flag, Process.flag(flag, words)} end)

    try do
      fun.()
    after
      Enum.each(old, fn {flag, words} -> Process.flag(flag, words) end)
    end
  end

  @doc """
  Evaluates a TPTP split (`:smoke` or `:dev`) concurrently using OTP `Task.async_stream/3`.
  Enforces Gate 3: verifies that 0 `CounterSatisfiable` / `Satisfiable` problems are falsely
  proved and 100% of proved `Theorem` problems pass `Astraea.ProofChecker.verify_refutation/2`.
  """
  @spec evaluate_split(:smoke | :dev, keyword()) :: map()
  def evaluate_split(split, opts \\ []) when split in [:smoke, :dev] do
    tptp_root = Keyword.get(opts, :tptp_root, TptpCorpus.default_tptp_root())
    timeout_ms = Keyword.get(opts, :timeout_ms, 2_500)
    max_concurrency = Keyword.get(opts, :max_concurrency, System.schedulers_online())

    entries = TptpCorpus.load_split_entries(split)

    results =
      entries
      |> Task.async_stream(
        fn entry ->
          abs_path = Path.join(tptp_root, entry.rel_path)
          t0 = System.monotonic_time(:microsecond)
          res = prove_file(abs_path, Keyword.put(opts, :tptp_root, tptp_root))
          elapsed_ms = Float.round((System.monotonic_time(:microsecond) - t0) / 1000.0, 2)
          {entry, res, elapsed_ms}
        end,
        max_concurrency: max_concurrency,
        timeout: timeout_ms + 5_000,
        on_timeout: :kill_task
      )
      |> Enum.map(fn
        {:ok, item} -> item
        {:exit, :timeout} -> {:timeout, :resource_out, timeout_ms * 1.0}
      end)

    thm_solved =
      for {entry, {:proved, steps, st}, ms} <- results,
          is_map(entry) and entry.status == "Theorem" do
        {entry.problem, entry.domain, length(steps), st.iterations, ms}
      end

    csa_false_proofs =
      for {entry, {:proved, _steps, _st}, _ms} <- results,
          is_map(entry) and entry.status in ["CounterSatisfiable", "Satisfiable"] do
        entry.problem
      end

    lcf_failures =
      for {entry, {:error, {:lcf_verification_failed, reason, _}}, _ms} <- results,
          is_map(entry) do
        {entry.problem, reason}
      end

    %{
      split: split,
      total: length(entries),
      thm_total: Enum.count(entries, &(&1.status == "Theorem")),
      csa_total: Enum.count(entries, &(&1.status in ["CounterSatisfiable", "Satisfiable"])),
      thm_solved_count: length(thm_solved),
      thm_solved: thm_solved,
      csa_false_proofs: csa_false_proofs,
      lcf_failures: lcf_failures,
      raw_results: results
    }
  end

  # ---------------------------------------------------------------------------
  # Initialization & Saturation Loop
  # ---------------------------------------------------------------------------

  defp init_clauses(%__MODULE__{} = state, clauses, seed_ids) do
    # Pass 1: Register all initial clauses as `:axiom` steps in their original order;
    # seeded clauses keep the ids of their existing derivations instead.
    entries = if seed_ids, do: Enum.zip(clauses, seed_ids), else: Enum.map(clauses, &{&1, nil})

    case try_immediate_reflexive_refutation(state, entries) do
      {:proved, state, empty_id} ->
        {:proved, state, empty_id}

      :none ->
        init_non_reflexive_clauses(state, entries)
    end
  end

  defp init_non_reflexive_clauses(%__MODULE__{} = state, entries) do
    sos_input = state.opts |> Keyword.get(:sos_clauses, []) |> MapSet.new()
    {entries, state} = drop_oversized(state, Enum.with_index(entries))

    {state, axiom_items} =
      entries
      |> Enum.reduce({state, []}, fn {{clause, seed_id}, index}, {st, acc} ->
        {st, c_item} =
          case seed_id do
            nil -> add_step(st, {:axiom, st.next_step_id, clause}, clause, 0)
            id -> {st, clause_item(st, id, clause, 0)}
          end

        {st, c_item} = put_input_level(st, c_item, index)

        st =
          if st.sos and MapSet.member?(sos_input, index),
            do: %{st | sos_ids: MapSet.put(st.sos_ids, c_item.id)},
            else: st

        {st, c_item} =
          if st.goal_ids && MapSet.member?(sos_input, index),
            do:
              {%{st | goal_ids: MapSet.put(st.goal_ids, c_item.id)}, Map.put(c_item, :goal, true)},
            else: {st, c_item}

        st = detect_domain_constraint(st, c_item)

        st =
          if calculus_opt(st, :choice, true) do
            case Choice.detect_axiom(st.arena, c_item.lits) do
              {:ok, info} ->
                info = Map.put(info, :ax_item, c_item)
                %{st | choice_axioms: Map.put(st.choice_axioms, info.choice_head, info)}

              :none ->
                st
            end
          else
            st
          end

        {add_unit(st, c_item), [c_item | acc]}
      end)

    axiom_items = Enum.reverse(axiom_items)
    state = if state.cooperate != [], do: coop_init(state, axiom_items), else: state

    # Leo-III preprocessing lemmas (`detectInjectivity`, `detectAC` + `acSimp`),
    # derived by kernel steps from the input clauses.
    {state, lemma_items} = preprocessing_lemmas(state, axiom_items)

    # Pass 2: Condense, unit-simplify, and equality-resolve initial clauses
    Enum.reduce_while(axiom_items ++ lemma_items, {:cont, state}, fn c_item, {:cont, st} ->
      choice_ax? =
        calculus_opt(st, :choice, true) and
          Enum.any?(st.choice_axioms, fn {_head, info} -> info.ax_item.id == c_item.id end)

      if choice_ax? do
        {:cont, {:cont, st}}
      else
        if MapSet.size(c_item.lits) == 0 do
          {:halt, {:proved, st, c_item.id}}
        else
          {st, cond_item} = condense_clause(st, c_item)

          with {:ok, st1, der_item} <- der_simplify(st, cond_item),
               {:ok, st2, simp_item} <- unit_simplify(st1, der_item) do
            case try_immediate_eq_resolution(st2, simp_item) do
              {:proved, st3, empty_id} ->
                {:halt, {:proved, st3, empty_id}}

              {:cont, st3, derived_items} ->
                st4 = enqueue_passive(st3, [simp_item | derived_items])
                {:cont, {:cont, st4}}
            end
          else
            {:proved, st2, empty_id} -> {:halt, {:proved, st2, empty_id}}
            {:dropped, st2} -> {:cont, {:cont, st2}}
          end
        end
      end
    end)
  end

  # Immediate O(1) refutation for an input unit negative reflexive equation
  # `~(s = s)` before `drop_oversized/2`: avoids dropping large beta-normal
  # identities like Church numeral equalities (`NUM417^1`) and avoids walking
  # their term trees for feature vectors, weights, or signatures.
  defp try_immediate_reflexive_refutation(%__MODULE__{} = state, entries) do
    Enum.find_value(entries, :none, fn {clause, seed_id} ->
      if MapSet.size(clause) == 1 do
        case :maps.next(:maps.iterator(clause.map)) do
          {{:neg, eq_id}, _, _} ->
            case Arena.get_node(state.arena, eq_id) do
              {@tag_eq, _, _, s, s} ->
                {arena, norm_s} = Arena.beta_eta_norm(state.arena, s)

                if norm_s == s do
                  st = %{state | arena: arena}

                  {st, ax_id} =
                    case seed_id do
                      nil ->
                        {st, ax_item} =
                          add_aux_step(st, {:axiom, st.next_step_id, clause}, clause, 0)

                        {st, ax_item.id}

                      id ->
                        {st, id}
                    end

                  {st, refl_item} =
                    add_aux_step(st, {:refl, st.next_step_id, s}, MapSet.new([{:pos, eq_id}]), 0)

                  {st, res_item} =
                    add_aux_step(
                      st,
                      {:resolve, st.next_step_id, refl_item.id, ax_id, {:pos, eq_id}},
                      MapSet.new(),
                      0
                    )

                  {:proved, %{st | refuted: res_item.id}, res_item.id}
                end

              _ ->
                nil
            end

          _ ->
            nil
        end
      end
    end)
  end

  # Input clauses larger than `:max_input_weight` (tree size, default 20_000) stay
  # out of the search. Beta-normal forms of Church numerals reach tens of millions
  # of nodes; the arena shares them, but feature vectors, signatures and KBO walk
  # the tree, so one such clause outlasts any deadline. Dropping input is sound but
  # makes the run incomplete.
  defp drop_oversized(%__MODULE__{} = state, indexed_entries) do
    limit = Keyword.get(state.opts, :max_input_weight, @max_input_weight)

    {kept, dropped} =
      Enum.split_with(indexed_entries, fn {{clause, _seed}, _i} ->
        not oversized_clause?(state.arena, clause, limit)
      end)

    if dropped == [],
      do: {kept, state},
      else: {kept, %{state | input_incomplete: [:oversized_input | state.input_incomplete]}}
  end

  defp saturation_loop(%__MODULE__{refuted: empty_id} = state) when empty_id != nil do
    finish(state, finalize_proof(state, empty_id))
  end

  defp saturation_loop(%__MODULE__{iterations: iters, max_iterations: max_iters} = state)
       when is_integer(max_iters) and iters >= max_iters do
    despair(state, :resource_out)
  end

  defp saturation_loop(%__MODULE__{} = state) do
    {action, state} = state |> sync_model() |> interact()

    cond do
      action == :kill ->
        finish(state, {:resource_out, Map.put(stats(state), :guided, :killed)})

      not is_nil(state.refuted) ->
        finish(state, finalize_proof(state, state.refuted))

      # Before the saturation test: past the deadline, inference generation and
      # enqueueing stop early, which can leave the passive set empty.
      past_deadline?(state) ->
        finish(state, {:resource_out, stats(state)})

      PassiveQueue.empty?(state.passive) ->
        despair(state, :saturated)

      reductions_exceeded?(state) ->
        despair(state, :resource_out)

      true ->
        state = exchange_lemmas(state)

        case cooperate(state) do
          {:done, result, state} -> finish(state, result)
          {:cont, state} -> given_clause_step(state)
        end
    end
  end

  defp reductions_exceeded?(%__MODULE__{max_reductions: max_reds, start_reductions: start_reds})
       when is_integer(max_reds) and is_integer(start_reds) do
    case Process.info(self(), :reductions) do
      {:reductions, r} -> r - start_reds >= max_reds
      _ -> false
    end
  end

  defp reductions_exceeded?(_state), do: false

  # Leo-III `Interaction`: in guided mode, commands between iterations.
  defp interact(%__MODULE__{guided: nil} = state), do: {:cont, state}
  defp interact(%__MODULE__{} = state), do: Guided.interact(state)

  # The next given clause; guided mode may override the queue (`take`).
  defp select_given(%__MODULE__{guided: nil} = state) do
    {given, passive} = PassiveQueue.pop(state.passive)
    {given, passive, nil}
  end

  defp select_given(%__MODULE__{} = state), do: Guided.select(state.guided, state.passive)

  # One iteration of the given-clause loop (Leo-III `SeqLoop`): select, simplify
  # (condensation, unit simplification, demodulation), drop if redundant, else
  # simplify the processed set with it (backward subsumption and demodulation),
  # generate inferences and activate it. A clause with non-atomic literals is only
  # expanded by search-time clausification (`Calculus.Cnf`): its clauses replace it,
  # so it neither simplifies the processed set nor becomes active.
  defp given_clause_step(%__MODULE__{} = state) do
    prev_slot = state.passive.slot
    prev_taken = state.passive.taken
    {given, passive, guided} = select_given(state)

    case given do
      %{lazy: recipe} ->
        materialize_and_step(
          %{state | passive: passive, iter_cutoffs: 0},
          recipe,
          prev_slot,
          prev_taken,
          guided
        )

      _ ->
        process_given(%{state | iter_cutoffs: 0}, given, passive, prev_slot, prev_taken, guided)
    end
  end

  defp materialize_and_step(state, recipe, prev_slot, prev_taken, guided) do
    mat_res =
      case recipe do
        {:resolve, pos_c, pos_atom, neg_c, neg_atom, subst} ->
          do_resolve_with(state, pos_c, pos_atom, neg_c, neg_atom, subst)

        {:paramod, eq_clause, target_disjoint, cand, subst} ->
          do_paramod_with(state, eq_clause, target_disjoint, cand, subst)
      end

    case mat_res do
      {:proved, st, empty_id} ->
        finish(st, finalize_proof(st, empty_id))

      {:cont, st, []} ->
        restore_and_continue(st, prev_slot, prev_taken, guided)

      {:cont, st, [item | extra]} ->
        case enqueue_extra_materialized(st, extra) do
          {:proved, st1, empty_id} ->
            finish(st1, finalize_proof(st1, empty_id))

          {:cont, st1} ->
            case clausify_item(st1, item, []) do
              {:proved, st2, empty_id} ->
                finish(st2, finalize_proof(st2, empty_id))

              {:cont, st2, []} ->
                restore_and_continue(st2, prev_slot, prev_taken, guided)

              {:cont, st2, [single]} ->
                accept_materialized(st2, single, prev_slot, prev_taken, guided)

              {:cont, st2, many} ->
                st3 = enqueue_passive(st2, many)

                if st3.refuted do
                  finish(st3, finalize_proof(st3, st3.refuted))
                else
                  restore_and_continue(st3, prev_slot, prev_taken, guided)
                end
            end
        end
    end
  end

  defp enqueue_extra_materialized(st, []), do: {:cont, st}

  defp enqueue_extra_materialized(st, extra) do
    case clausify_items(st, extra) do
      {:proved, st1, empty_id} ->
        {:proved, st1, empty_id}

      {:cont, st1, clausified} ->
        st2 = enqueue_passive(st1, clausified)

        if st2.refuted do
          {:proved, st2, st2.refuted}
        else
          {:cont, st2}
        end
    end
  end

  defp accept_materialized(st, item, prev_slot, prev_taken, guided) do
    cond do
      MapSet.size(item.lits) == 0 ->
        case handle_empty_clause(st, item) do
          {:proved, st2, empty_id} -> finish(st2, finalize_proof(st2, empty_id))
          {:cont, st2, _} -> restore_and_continue(st2, prev_slot, prev_taken, guided)
        end

      tautology_clause?(st.arena, item.lits) ->
        restore_and_continue(st, prev_slot, prev_taken, guided)

      true ->
        raw_sig_key = clause_sig_key(st.arena, item)

        if MapSet.member?(st.seen_clauses, raw_sig_key) do
          restore_and_continue(st, prev_slot, prev_taken, guided)
        else
          raw_id = item.id
          {st, item} = arith_simplify(st, item)
          {st, item} = eval_simplify(st, item)

          case simplify_forward(st, item) do
            {:proved, st2, empty_id} ->
              finish(st2, finalize_proof(st2, empty_id))

            {:dropped, st2} ->
              restore_and_continue(st2, prev_slot, prev_taken, guided)

            {:ok, st2, item} ->
              num_lits = MapSet.size(item.lits)

              cond do
                num_lits == 0 ->
                  case handle_empty_clause(st2, item) do
                    {:proved, st3, empty_id} -> finish(st3, finalize_proof(st3, empty_id))
                    {:cont, st3, _} -> restore_and_continue(st3, prev_slot, prev_taken, guided)
                  end

                exceeds?(num_lits, st2.max_clause_lits) or
                    (exceeds?(item.weight, st2.max_clause_weight) and num_lits > 2) ->
                  restore_and_continue(
                    %{st2 | discarded_clauses: st2.discarded_clauses + 1},
                    prev_slot,
                    prev_taken,
                    guided
                  )

                item.id != raw_id and tautology_clause?(st2.arena, item.lits) ->
                  restore_and_continue(st2, prev_slot, prev_taken, guided)

                true ->
                  sig_key =
                    if item.id == raw_id, do: raw_sig_key, else: clause_sig_key(st2.arena, item)

                  if item.id != raw_id and MapSet.member?(st2.seen_clauses, sig_key) do
                    restore_and_continue(st2, prev_slot, prev_taken, guided)
                  else
                    st2 = %{st2 | seen_clauses: MapSet.put(st2.seen_clauses, sig_key)}

                    if st2.avatar do
                      {st3, split_items} = maybe_avatar_split(st2, item)

                      cond do
                        st3.refuted ->
                          finish(st3, finalize_proof(st3, st3.refuted))

                        split_items == [item] ->
                          process_given(st3, item, st3.passive, prev_slot, prev_taken, guided)

                        true ->
                          st4 = enqueue_passive(st3, split_items)

                          if st4.refuted do
                            finish(st4, finalize_proof(st4, st4.refuted))
                          else
                            restore_and_continue(st4, prev_slot, prev_taken, guided)
                          end
                      end
                    else
                      process_given(st2, item, st2.passive, prev_slot, prev_taken, guided)
                    end
                  end
              end
          end
        end
    end
  end

  defp restore_and_continue(st, prev_slot, prev_taken, guided) do
    passive =
      if guided == nil,
        do: %{st.passive | slot: prev_slot, taken: prev_taken},
        else: st.passive

    saturation_loop(%{st | passive: passive})
  end

  defp process_given(%__MODULE__{} = state, given, passive, prev_slot, prev_taken, guided) do
    given = ensure_sfv(state, given)

    {subsumed?, state} =
      if guided == nil, do: forward_subsumed(state, given), else: {false, state}

    if subsumed? do
      passive = %{passive | slot: prev_slot, taken: prev_taken}

      saturation_loop(%{
        state
        | passive: passive,
          forward_subsumed: state.forward_subsumed + 1
      })
    else
      state = %{
        state
        | passive: passive,
          guided: guided,
          iterations: state.iterations + 1
      }

      state = trace_given(state, given)
      selected_id = given.id
      {state, given} = condense_clause(state, given)

      {state, given} =
        if MapSet.disjoint?(given.fvar_ids, state.active_fvar_ids),
          do: {state, given},
          else: freshen_clause_item(state, given)

      case simplify(state, given) do
        {:proved, state, empty_id} ->
          finish(state, finalize_proof(state, empty_id))

        {:dropped, state} ->
          passive =
            if guided == nil,
              do: %{state.passive | slot: prev_slot, taken: prev_taken},
              else: state.passive

          saturation_loop(%{state | passive: passive})

        {:ok, state, given} ->
          state = trace_alias(state, given.id, selected_id)

          if tautology_clause?(state.arena, given.lits) do
            passive =
              if guided == nil,
                do: %{state.passive | slot: prev_slot, taken: prev_taken},
                else: state.passive

            saturation_loop(%{state | passive: passive})
          else
            case forward_subsumed(state, given) do
              {true, state} ->
                passive =
                  if guided == nil,
                    do: %{state.passive | slot: prev_slot, taken: prev_taken},
                    else: state.passive

                saturation_loop(%{
                  state
                  | passive: passive,
                    forward_subsumed: state.forward_subsumed + 1
                })

              {false, state} ->
                atomic? = Cnf.atomic?(state.arena, given.lits)

                state =
                  if atomic?,
                    do:
                      state
                      |> backward_subsume(given)
                      |> backward_demodulate(given)
                      |> backward_csr(given),
                    else: state

                if state.refuted do
                  finish(state, finalize_proof(state, state.refuted))
                else
                  given = if atomic?, do: cache_active_data(state, given), else: given

                  case generate_inferences(state, given, atomic?) do
                    {:proved, state, empty_id} ->
                      finish(state, finalize_proof(state, empty_id))

                    {:cont, state, new_items} ->
                      state
                      |> activate(given, atomic?)
                      |> enqueue_passive(new_items)
                      |> saturation_loop()
                  end
                end
            end
          end
      end
    end
  end

  defp activate(%__MODULE__{} = state, _item, false = _atomic?), do: state

  defp activate(%__MODULE__{} = state, item, true = _atomic?) do
    item = state |> ensure_sfv(item) |> then(&ensure_active_cache(state, &1))

    active_by_head =
      Enum.reduce(item.head_keys, state.active_by_head, fn key, by_head ->
        Map.update(by_head, key, MapSet.new([item.id]), &MapSet.put(&1, item.id))
      end)

    csr_by_head =
      if state.csr? and item.csr_head_keys != [] do
        Enum.reduce(item.csr_head_keys, state.csr_by_head, fn key, by_head ->
          Map.update(by_head, key, MapSet.new([item.id]), &MapSet.put(&1, item.id))
        end)
      else
        state.csr_by_head
      end

    state = %{
      state
      | active: [item | state.active],
        active_by_id: Map.put(state.active_by_id, item.id, item),
        active_by_head: active_by_head,
        csr_by_head: csr_by_head,
        active_fvar_ids: MapSet.union(state.active_fvar_ids, item.fvar_ids),
        active_index:
          FVIndex.insert(state.active_index, item.id, Subsumption.subsumption_fv(item))
    }

    state =
      state
      |> add_unit(item)
      |> fingerprint_activate(item)
      |> note_wide_equation(item)
      |> publish_lemma(item)

    if state.demodulation,
      do: %{
        state
        | rules:
            Demodulator.add_rules(
              state.rules,
              state.arena,
              Demodulator.rules(state.arena, item, state.demod_opts)
            )
      },
      else: state
  end

  defp ensure_active_cache(_state, %{eligible: _} = item), do: item
  defp ensure_active_cache(%__MODULE__{} = state, item), do: cache_active_data(state, item)

  # Precomputes invariant per-clause data once when a clause becomes given/active:
  # eligible literals, paramod sides (with types & fps), subterms & skipped flex count,
  # atom fingerprints, and rigid head keys for indexed constraint resolution.
  defp cache_active_data(%__MODULE__{} = state, item) do
    arena = state.arena
    eligible = Ordering.eligible(arena, item.lits, state.ord_opts)
    fp? = state.fingerprints?

    atom_fps =
      if fp? do
        Map.new(item.lits, fn {_pol, atom_id} ->
          {atom_id, compute_atom_fp(arena, atom_id)}
        end)
      else
        %{}
      end

    p_sides =
      if MapSet.size(item.lits) <= 2 do
        paramod_sides(state, item, eligible)
      else
        []
      end

    {subterms_by_atom, skipped_flex_eligible} =
      Enum.reduce(item.lits, {%{}, 0}, fn {_pol, atom_id} = lit, {sub_map, sk_acc} ->
        {subs, skipped} =
          atom_subterms_and_flex(
            arena,
            atom_id,
            state.green_targets?,
            state.paramod_flex?,
            fp?
          )

        sk_acc = if MapSet.member?(eligible, lit), do: sk_acc + skipped, else: sk_acc
        {Map.put(sub_map, atom_id, subs), sk_acc}
      end)

    head_keys =
      if state.higher_order and state.constraint_resolution? do
        for {pol, a} <- eligible,
            (key = HeadIndex.head(arena, a)) != :flex,
            uniq: true,
            do: {pol, key}
      else
        []
      end

    csr_head_keys =
      if state.csr? and Csr.eligible_active?(item) do
        for {pol, a} <- item.lits, uniq: true, do: {pol, HeadIndex.head(arena, a)}
      else
        []
      end

    Map.merge(item, %{
      eligible: eligible,
      atom_fps: atom_fps,
      paramod_sides: p_sides,
      subterms_by_atom: subterms_by_atom,
      skipped_flex_eligible: skipped_flex_eligible,
      head_keys: head_keys,
      csr_head_keys: csr_head_keys
    })
  end

  # Positive equations the calculus cannot fully use: `paramod_directed/3` only
  # paramodulates from clauses of at most two literals, and there is no equality
  # factoring for clauses with two positive equations.
  defp note_wide_equation(%__MODULE__{} = state, item) do
    pos_eqs =
      Enum.count(item.lits, fn {pol, atom} ->
        pol == :pos and match?({@tag_eq, _, _, _, _}, Arena.get_node(state.arena, atom))
      end)

    if pos_eqs >= 2 or (pos_eqs == 1 and MapSet.size(item.lits) > 2),
      do: %{state | wide_equations: true},
      else: state
  end

  defp add_unit(%__MODULE__{} = state, item) do
    if MapSet.size(item.lits) == 1 and below?(state.unit_count, state.max_units) do
      [{pol, atom}] = MapSet.to_list(item.lits)
      entry = Map.put(item, :unit_lit, {pol, atom})
      units = DiscriminationTree.put(state.units, state.arena, pol, atom, entry)

      %{
        state
        | units: units,
          unit_count: DiscriminationTree.size(units),
          active_fvar_ids: MapSet.union(state.active_fvar_ids, item.fvar_ids)
      }
    else
      state
    end
  end

  defp below?(_n, :infinity), do: true
  defp below?(n, limit), do: n < limit

  defp exceeds?(_n, :infinity), do: false
  defp exceeds?(n, limit), do: n > limit

  # Removes processed clauses (e.g. backward-subsumed or rewritten ones) from the
  # search state; their steps stay, so they can still be proof ancestors.
  defp remove_active(%__MODULE__{} = state, []), do: state

  defp remove_active(%__MODULE__{} = state, ids) do
    gone = MapSet.new(ids)
    units = DiscriminationTree.reject(state.units, gone)

    active_by_head =
      Enum.reduce(ids, state.active_by_head, fn id, by_head ->
        case Map.get(state.active_by_id, id) do
          %{head_keys: keys} ->
            Enum.reduce(keys, by_head, fn key, m ->
              case Map.get(m, key) do
                nil ->
                  m

                set ->
                  set2 = MapSet.delete(set, id)
                  if MapSet.size(set2) == 0, do: Map.delete(m, key), else: Map.put(m, key, set2)
              end
            end)

          _ ->
            by_head
        end
      end)

    csr_by_head =
      if map_size(state.csr_by_head) == 0 do
        state.csr_by_head
      else
        Enum.reduce(ids, state.csr_by_head, fn id, by_head ->
          case Map.get(state.active_by_id, id) do
            %{csr_head_keys: keys} when keys != [] ->
              Enum.reduce(keys, by_head, fn key, m ->
                case Map.get(m, key) do
                  nil ->
                    m

                  set ->
                    set2 = MapSet.delete(set, id)
                    if MapSet.size(set2) == 0, do: Map.delete(m, key), else: Map.put(m, key, set2)
                end
              end)

            _ ->
              by_head
          end
        end)
      end

    %{
      state
      | active: Enum.reject(state.active, &MapSet.member?(gone, &1.id)),
        active_by_id: Map.drop(state.active_by_id, ids),
        active_by_head: active_by_head,
        csr_by_head: csr_by_head,
        active_index: FVIndex.delete(state.active_index, ids),
        units: units,
        unit_count: DiscriminationTree.size(units),
        rules: DiscriminationTree.reject(state.rules, gone)
    }
    |> fingerprint_remove(gone)
  end

  # Ground arithmetic evaluation of new clauses (Leo-III `GroundArithmeticEval`),
  # justified by `:arith_eval` steps. Only problems with an arithmetic sort can
  # contain interpreted symbols (search introduces none), so others skip it. A
  # clause evaluated to true is dropped; one evaluated to empty ends the search.
  defp arithmetic?(%Arena{} = arena) do
    Enum.any?(["$int", "$rat", "$real"], &Arena.has_base_type?(arena, &1))
  end

  defp arith_simplify(%__MODULE__{arith: false} = state, item), do: {state, item}

  defp arith_simplify(%__MODULE__{} = state, item) do
    case Arith.simplify_clause(state.arena, item.lits) do
      {arena, :unchanged} ->
        {%{state | arena: arena}, item}

      {arena, :tautology} ->
        {%{state | arena: arena}, :dropped}

      {arena, {:simplified, lits}} ->
        state = %{state | arena: arena}

        {state, evaluated} =
          add_step(
            state,
            {:arith_eval, state.next_step_id, item.id, lits},
            lits,
            item.depth,
            item.guards
          )

        if MapSet.size(lits) == 0 do
          case handle_empty_clause(state, evaluated) do
            {:proved, state, empty_id} -> {%{state | refuted: empty_id}, :dropped}
            {:cont, state, _} -> {state, :dropped}
          end
        else
          {state, evaluated}
        end
    end
  end

  defp eval_simplify(%__MODULE__{} = state, :dropped), do: {state, :dropped}
  defp eval_simplify(%__MODULE__{eval_simplify: false} = state, item), do: {state, item}

  defp eval_simplify(%__MODULE__{} = state, item) do
    case Evaluator.simplify_clause(state.arena, item.lits) do
      {arena, :unchanged} ->
        {%{state | arena: arena}, item}

      {arena, :tautology} ->
        {%{state | arena: arena}, :dropped}

      {arena, {:simplified, lits}} ->
        state = %{state | arena: arena}

        {state, evaluated} =
          add_step(
            state,
            {:eval, state.next_step_id, item.id, lits},
            lits,
            item.depth,
            item.guards
          )

        if MapSet.size(lits) == 0 do
          case handle_empty_clause(state, evaluated) do
            {:proved, state, empty_id} -> {%{state | refuted: empty_id}, :dropped}
            {:cont, state, _} -> {state, :dropped}
          end
        else
          {state, evaluated}
        end
    end
  end

  defp simplify_forward(state, :dropped), do: {:dropped, state}

  defp simplify_forward(%__MODULE__{} = state, item) do
    unit_simplify(state, item)
  end

  # ---------------------------------------------------------------------------
  # AVATAR Clause Splitting & Propositional Refutation
  # ---------------------------------------------------------------------------

  defp maybe_avatar_split(%__MODULE__{avatar: false} = state, item), do: {state, [item]}

  # Only unguarded clauses split: the split clause of `C <- [A]` would need the
  # literal `~[A]`, which neither the SAT clause nor the kernel's `:avatar_split`
  # (components of `C | ~[A]`) provides.
  defp maybe_avatar_split(%__MODULE__{avatar: true} = state, item) do
    num_lits = MapSet.size(item.lits)

    if MapSet.size(item.guards) == 0 and num_lits >= 2 and num_lits <= 8 and
         Avatar.splittable?(state.arena, item.lits) do
      comps = Avatar.components(state.arena, item.lits)

      if length(comps) >= 2 do
        do_avatar_split(state, item, comps)
      else
        {state, [item]}
      end
    else
      {state, [item]}
    end
  end

  defp do_avatar_split(%__MODULE__{} = state, item, comps) do
    # 1. The guard of each component is its universal closure (built as the kernel
    # does, `ProofChecker.avatar_guard/2`); equal components share one SAT variable.
    {comp_data, state} =
      Enum.map_reduce(comps, state, fn comp_lits, st ->
        {arena, guard_atom} = ProofChecker.avatar_guard(st.arena, comp_lits)
        st = %{st | arena: arena}

        case Map.fetch(st.sat_var_by_atom, guard_atom) do
          {:ok, var_id} ->
            {{var_id, guard_atom, comp_lits}, st}

          :error ->
            var_id = st.next_sat_var

            st = %{
              st
              | next_sat_var: var_id + 1,
                sat_atom_map: Map.put(st.sat_atom_map, var_id, guard_atom),
                sat_var_by_atom: Map.put(st.sat_var_by_atom, guard_atom, var_id)
            }

            {{var_id, guard_atom, comp_lits}, st}
        end
      end)

    guard_atoms = Enum.map(comp_data, fn {_v, a, _c} -> a end)
    sat_vars = Enum.map(comp_data, fn {v, _a, _c} -> v end)

    # 2. Record the avatar split step: parent -> (g1 | g2 | ...)
    split_id = state.next_step_id
    split_step = {:avatar_split, split_id, item.id, guard_atoms}

    state = %{
      state
      | steps: Map.put(state.steps, split_id, split_step),
        next_step_id: split_id + 1,
        sat_clauses: Map.put(state.sat_clauses, sat_vars, split_id),
        avatar_splits: state.avatar_splits + 1
    }

    # 3. Add split clause to SAT solver; it is false if every component was refuted
    state =
      case CdclSat.add_clause(state.sat_solver, sat_vars) do
        {:ok, sat_solver} -> extend_model(%{state | sat_solver: sat_solver}, sat_vars)
        {:unsat, sat_solver} -> sat_refuted(%{state | sat_solver: sat_solver})
      end

    # 4. For each component, record {:avatar_comp, ...} and create guarded clause_item
    {comp_items, state} =
      Enum.map_reduce(comp_data, state, fn {var_id, guard_atom, comp_lits}, st ->
        comp_id = st.next_step_id
        comp_step = {:avatar_comp, comp_id, item.id, guard_atom, comp_lits}
        guards = MapSet.put(item.guards, var_id)
        comp_item = clause_item(st, comp_id, comp_lits, item.depth + 1, guards)

        st = %{
          st
          | steps: Map.put(st.steps, comp_id, comp_step),
            next_step_id: comp_id + 1
        }

        st = register_avatar_unit_comp(st, comp_lits, comp_id, var_id)
        {comp_item, st}
      end)

    {state, comp_items}
  end

  defp register_avatar_unit_comp(%__MODULE__{refuted: r} = st, _lits, _id, _var)
       when not is_nil(r),
       do: st

  defp register_avatar_unit_comp(%__MODULE__{} = st, lits, comp_id, var_id) do
    if MapSet.size(lits) == 1 do
      [{pol, atom}] = MapSet.to_list(lits)
      opp_pol = if pol == :pos, do: :neg, else: :pos

      st =
        if Map.has_key?(st.sat_unit_comps, {pol, atom}) do
          st
        else
          %{st | sat_unit_comps: Map.put(st.sat_unit_comps, {pol, atom}, {comp_id, var_id})}
        end

      case Map.fetch(st.sat_unit_comps, {opp_pol, atom}) do
        {:ok, {other_id, other_var}} when other_var != var_id ->
          guards = MapSet.new([var_id, other_var])
          conflict_vars = Enum.map(guards, &(-&1))

          if Map.has_key?(st.sat_clauses, conflict_vars) do
            st
          else
            {pos_id, neg_id} = if pol == :pos, do: {comp_id, other_id}, else: {other_id, comp_id}
            res_id = st.next_step_id
            res_step = {:resolve, res_id, pos_id, neg_id, {:pos, atom}}

            st = %{
              st
              | steps: Map.put(st.steps, res_id, res_step),
                next_step_id: res_id + 1
            }

            empty_item = %{id: res_id, lits: MapSet.new(), guards: guards}

            case handle_empty_clause(st, empty_item) do
              {:proved, st2, _} -> st2
              {:cont, st2, _} -> st2
            end
          end

        _ ->
          st
      end
    else
      st
    end
  end

  defp handle_empty_clause(%__MODULE__{} = state, item) do
    if MapSet.size(item.guards) == 0 do
      {:proved, %{state | refuted: item.id}, item.id}
    else
      conflict_vars = Enum.map(item.guards, &(-&1))
      state = %{state | sat_clauses: Map.put(state.sat_clauses, conflict_vars, item.id)}

      case CdclSat.add_clause(state.sat_solver, conflict_vars) do
        {:unsat, sat_solver} ->
          case sat_refuted(%{state | sat_solver: sat_solver}) do
            %{refuted: nil} = state -> {:cont, state, []}
            state -> {:proved, state, state.refuted}
          end

        # The guards hold in the current model, so the conflict clause is false in it
        {:ok, sat_solver} ->
          {:cont, %{state | sat_solver: sat_solver, sat_dirty: true}, []}
      end
    end
  end

  # The SAT clauses became unsatisfiable: certify the refutation, or else mark the
  # search incomplete, since level-0 values of an unsatisfiable solver mean nothing.
  defp sat_refuted(%__MODULE__{} = state) do
    case reconstruct_avatar_refutation(state) do
      {:ok, state, final_empty_id} -> %{state | refuted: final_empty_id}
      :error -> unlock_all(%{state | avatar_unchecked: true})
    end
  end

  # A clause takes part in the search when all its guards hold in the current model.
  defp enabled?(%__MODULE__{avatar: true, avatar_model: true} = state, item),
    do: Enum.all?(item.guards, &Map.get(state.sat_model, &1, false))

  defp enabled?(%__MODULE__{}, _item), do: true

  # Extends the model to the new split clause `[C1] | ... | [Ck]` without a SAT call:
  # new variables keep a value forced at level 0, the first free one becomes true
  # if the clause is not yet satisfied, the others false. Only a split over known
  # variables that are all false needs a new model.
  defp extend_model(%__MODULE__{avatar_model: false} = state, _vars), do: state

  defp extend_model(%__MODULE__{sat_model: model, sat_solver: solver} = state, vars) do
    new = vars |> Enum.reject(&Map.has_key?(model, &1)) |> branch_order(state.avatar_branch)
    satisfied? = Enum.any?(vars, &(Map.get(model, &1) || Map.get(solver.values, &1) == 1))

    {model, _} =
      Enum.reduce(new, {model, satisfied?}, fn var, {m, sat?} ->
        val =
          case Map.get(solver.values, var) do
            1 -> true
            -1 -> false
            nil -> not sat?
          end

        {Map.put(m, var, val), sat? or val}
      end)

    %{state | sat_model: model, sat_dirty: state.sat_dirty or not Enum.any?(vars, &model[&1])}
  end

  # Which component of a new split the model activates (`:avatar_branch`), so that
  # portfolio workers can follow different models of the same split clauses.
  defp branch_order(vars, :first), do: vars
  defp branch_order(vars, :last), do: Enum.reverse(vars)
  defp branch_order(vars, {:random, seed}), do: Enum.sort_by(vars, &:erlang.phash2({seed, &1}))

  # After a conflict (or a split that is false in the model) the solver picks a new
  # model close to the old one, and clauses move between the search and `locked`.
  defp sync_model(%__MODULE__{avatar_model: true, sat_dirty: true} = state) do
    state = %{state | sat_dirty: false}

    case CdclSat.solve(state.sat_solver, state.sat_model) do
      {:sat, model, solver} ->
        apply_model(%{state | sat_solver: solver, avatar_models: state.avatar_models + 1}, model)

      {:unsat, solver} ->
        sat_refuted(%{state | sat_solver: solver})
    end
  end

  # Without a model, conflicts only surface by propagation; before a saturation
  # can count as a model, a full SAT call checks the split and conflict clauses.
  defp sync_model(%__MODULE__{avatar: true, avatar_model: false, sat_dirty: true} = state) do
    if PassiveQueue.empty?(state.passive) do
      state = %{state | sat_dirty: false}

      case CdclSat.solve(state.sat_solver) do
        {:sat, _model, solver} -> %{state | sat_solver: solver}
        {:unsat, solver} -> sat_refuted(%{state | sat_solver: solver})
      end
    else
      state
    end
  end

  defp sync_model(%__MODULE__{} = state), do: state

  defp apply_model(%__MODULE__{} = state, model) do
    changed = for {var, val} <- model, Map.get(state.sat_model, var) != val, do: var
    changed = MapSet.new(changed)
    state = %{state | sat_model: model}

    disabled? = fn item ->
      not MapSet.disjoint?(item.guards, changed) and not enabled?(state, item)
    end

    off_active = Enum.filter(state.active, disabled?)
    off_passive = state.passive |> PassiveQueue.to_list() |> Enum.filter(disabled?)
    off_passive_ids = Enum.map(off_passive, & &1.id)

    {on, still_locked} =
      state.locked
      |> Map.values()
      |> Enum.reject(&guards_falsified?(state.sat_solver, &1.guards))
      |> Enum.split_with(&enabled?(state, &1))

    {on, still_locked, still_reduced} =
      Enum.reduce(state.locked_reduced, {on, still_locked, %{}}, fn {id, {item, extra_guards}},
                                                                    {on_acc, lk_acc, red_acc} ->
        cond do
          guards_falsified?(state.sat_solver, item.guards) ->
            {on_acc, lk_acc, red_acc}

          Enum.all?(extra_guards, &Map.get(model, &1, false)) ->
            {on_acc, lk_acc, Map.put(red_acc, id, {item, extra_guards})}

          enabled?(state, item) ->
            {[item | on_acc], lk_acc, red_acc}

          true ->
            {on_acc, [item | lk_acc], red_acc}
        end
      end)

    state =
      state
      |> remove_active(Enum.map(off_active, & &1.id))
      |> Map.merge(%{
        passive: PassiveQueue.delete(state.passive, off_passive_ids),
        locked: Map.new(still_locked ++ off_active ++ off_passive, &{&1.id, &1}),
        locked_reduced: still_reduced
      })

    Enum.reduce(on, state, &requeue(&2, &1))
  end

  defp lock_reduced(%__MODULE__{} = state, item, extra_guards) do
    %{state | locked_reduced: Map.put_new(state.locked_reduced, item.id, {item, extra_guards})}
  end

  # Without a trustworthy model every component takes part in the search again.
  defp unlock_all(%__MODULE__{} = state) do
    reduced_items = for {item, _extra} <- Map.values(state.locked_reduced), do: item

    (Map.values(state.locked) ++ reduced_items)
    |> Enum.reduce(
      %{state | avatar_model: false, sat_dirty: false, locked: %{}, locked_reduced: %{}},
      &requeue(&2, &1)
    )
  end

  # Enabled clauses re-enter as unprocessed; their earlier inferences come back as
  # duplicates that `enqueue_passive/2` drops.
  defp requeue(%__MODULE__{} = state, item) do
    %{
      state
      | passive: PassiveQueue.insert(state.passive, put_clause_features(state, item))
    }
  end

  defp reconstruct_avatar_refutation(%__MODULE__{} = state) do
    clauses_map =
      Map.new(state.sat_clauses, fn {sat_clause, step_id} ->
        clause_set =
          MapSet.new(sat_clause, fn lit ->
            var = abs(lit)
            atom_id = Map.fetch!(state.sat_atom_map, var)
            if lit > 0, do: {:pos, atom_id}, else: {:neg, atom_id}
          end)

        {step_id, clause_set}
      end)

    case Avatar.resolve_propositional_unsat(clauses_map, state.next_step_id) do
      {:ok, prop_steps, final_empty_id} ->
        state =
          Enum.reduce(prop_steps, state, fn step, st ->
            id = elem(step, 1)
            %{st | steps: Map.put(st.steps, id, step), next_step_id: max(st.next_step_id, id + 1)}
          end)

        all_steps = extract_proof_dag(state.steps, final_empty_id)
        arena = Arena.sync_meta(state.arena)
        state = %{state | arena: arena}

        case ProofChecker.derive_steps(arena, all_steps) do
          {:ok, _arena, derived} ->
            case Map.get(derived, final_empty_id) do
              empty_clause
              when is_struct(empty_clause, MapSet) and map_size(empty_clause.map) == 0 ->
                {:ok, state, final_empty_id}

              _other ->
                :error
            end

          {:error, _} ->
            :error
        end

      :error ->
        :error
    end
  end

  defp guards_falsified?(nil, _guards), do: false

  defp guards_falsified?(%CdclSat{} = solver, guards) do
    Enum.any?(guards, fn var ->
      Map.get(solver.values, var) == -1 and Map.get(solver.trail_levels, var) == 0
    end)
  end

  defp enqueue_passive(%__MODULE__{} = state, []), do: state

  defp enqueue_passive(%__MODULE__{} = state, items) do
    {lazy_items, eager_items} = Enum.split_with(items, &is_map_key(&1, :lazy))

    state =
      Enum.reduce(lazy_items, state, fn item, st ->
        %{st | passive: PassiveQueue.insert(st.passive, item)}
      end)

    if eager_items == [] do
      state
    else
      do_enqueue_passive(state, eager_items)
    end
  end

  defp do_enqueue_passive(%__MODULE__{} = state, items) do
    {state, items} =
      if state.avatar do
        {st, rev_items} =
          Enum.reduce(items, {state, []}, fn it, {st, acc} ->
            {st2, split_items} = maybe_avatar_split(st, it)
            {st2, Enum.reverse(split_items, acc)}
          end)

        {st, Enum.reverse(rev_items)}
      else
        {state, items}
      end

    {state, fresh} =
      Enum.reduce_while(items, {state, []}, fn item, {st, acc} ->
        cond do
          st.refuted ->
            {:halt, {st, acc}}

          # Forward simplification of a large batch can outlast the deadline; the
          # rest is discarded (the run ends next iteration, but is incomplete).
          past_deadline?(st) ->
            {:halt, {%{st | discarded_clauses: st.discarded_clauses + 1}, acc}}

          st.avatar and guards_falsified?(st.sat_solver, item.guards) ->
            {:cont, {st, acc}}

          not enabled?(st, item) ->
            {:cont, {%{st | locked: Map.put(st.locked, item.id, item)}, acc}}

          MapSet.size(item.lits) == 0 ->
            case handle_empty_clause(st, item) do
              {:proved, st2, empty_id} -> {:halt, {%{st2 | refuted: empty_id}, acc}}
              {:cont, st2, _} -> {:cont, {st2, acc}}
            end

          tautology_clause?(st.arena, item.lits) ->
            {:cont, {st, acc}}

          true ->
            raw_sig_key = clause_sig_key(st.arena, item)

            if MapSet.member?(st.seen_clauses, raw_sig_key) do
              {:cont, {st, acc}}
            else
              raw_id = item.id
              {st, item} = arith_simplify(st, item)
              {st, item} = eval_simplify(st, item)

              case simplify_forward(st, item) do
                {:proved, st2, empty_id} ->
                  {:halt, {%{st2 | refuted: empty_id}, acc}}

                {:dropped, st2} ->
                  {:cont, {st2, acc}}

                {:ok, st2, item} ->
                  num_lits = MapSet.size(item.lits)

                  cond do
                    num_lits == 0 ->
                      case handle_empty_clause(st2, item) do
                        {:proved, st3, empty_id} ->
                          {:halt, {%{st3 | refuted: empty_id}, acc}}

                        {:cont, st3, _} ->
                          {:cont, {st3, acc}}
                      end

                    exceeds?(num_lits, st2.max_clause_lits) or
                        (exceeds?(item.weight, st2.max_clause_weight) and num_lits > 2) ->
                      {:cont, {%{st2 | discarded_clauses: st2.discarded_clauses + 1}, acc}}

                    item.id == raw_id ->
                      {:cont,
                       {%{st2 | seen_clauses: MapSet.put(st2.seen_clauses, raw_sig_key)},
                        [item | acc]}}

                    tautology_clause?(st2.arena, item.lits) ->
                      {:cont, {st2, acc}}

                    true ->
                      sig_key = clause_sig_key(st2.arena, item)

                      if MapSet.member?(st2.seen_clauses, sig_key),
                        do: {:cont, {st2, acc}},
                        else:
                          {:cont,
                           {%{st2 | seen_clauses: MapSet.put(st2.seen_clauses, sig_key)},
                            [item | acc]}}
                  end
              end
            end
        end
      end)

    case fresh do
      [] ->
        state

      _ ->
        fresh = Enum.reverse(fresh)

        if state.enqueue_subsumption? do
          fresh = Enum.map(fresh, &ensure_sfv(state, &1))

          subsumers =
            FVIndex.subsumers_batch(
              state.active_index,
              Enum.map(fresh, &Subsumption.subsumption_fv/1)
            )

          Enum.zip_reduce(fresh, subsumers, state, fn item, candidate_ids, st ->
            if subsumed_by_any?(st, candidate_ids, item) do
              %{st | forward_subsumed: st.forward_subsumed + 1}
            else
              %{
                st
                | passive: PassiveQueue.insert(st.passive, put_clause_features(st, item))
              }
            end
          end)
        else
          Enum.reduce(fresh, state, fn item, st ->
            %{
              st
              | passive: PassiveQueue.insert(st.passive, put_clause_features(st, item))
            }
          end)
        end
    end
  end

  defp ensure_sfv(_state, %{sfv: _} = item), do: item

  defp ensure_sfv(%__MODULE__{arena: arena}, item),
    do: Map.put(item, :sfv, Subsumption.clause_fv(arena, item.lits))

  defp clause_sig_key(arena, item) do
    sig = canonical_clause_sig(arena, item.lits)
    if MapSet.size(item.guards) > 0, do: {sig, item.guards}, else: sig
  end

  # ---------------------------------------------------------------------------
  # Redundancy Elimination (Subsumption & Demodulation)
  # ---------------------------------------------------------------------------

  defp forward_subsumed(%__MODULE__{} = state, item) do
    item = ensure_sfv(state, item)
    cross? = state.avatar and state.avatar_model
    cands = FVIndex.subsumers(state.active_index, Subsumption.subsumption_fv(item))

    case find_subsumer(state, cands, item, cross?) do
      nil ->
        {false, state}

      subsumer ->
        if guards_within?(subsumer, item) do
          {true, state}
        else
          extra = MapSet.difference(subsumer.guards, item.guards)
          {true, lock_reduced(state, item, extra)}
        end
    end
  end

  defp subsumed_by_any?(%__MODULE__{} = state, candidate_ids, item) do
    find_subsumer(state, candidate_ids, item, false) != nil
  end

  defp find_subsumer(%__MODULE__{} = state, candidate_ids, item, cross?) do
    Enum.find_value(candidate_ids, fn id ->
      subsumer = Map.fetch!(state.active_by_id, id)

      if (guards_within?(subsumer, item) or cross?) and
           Subsumption.subsumes?(state.arena, subsumer, item, state.subsumption_method) do
        subsumer
      end
    end)
  end

  # A simplifying premise may only delete or replace a clause that holds under at
  # least its AVATAR guards: once the premise's guards are refuted, the clause
  # would be lost and a saturation could wrongly count as complete.
  defp guards_within?(premise, target), do: MapSet.subset?(premise.guards, target.guards)

  # Discount-loop backward subsumption over the active set only; passive clauses
  # are checked by `forward_subsumed/2` when selected.
  defp backward_subsume(%__MODULE__{backward_subsumption: false} = state, _given), do: state

  defp backward_subsume(%__MODULE__{} = state, given) do
    given = ensure_sfv(state, given)
    fv = Subsumption.subsumption_fv(given)
    cross? = state.avatar and state.avatar_model

    subsumed =
      for id <- FVIndex.subsumed(state.active_index, fv),
          item = Map.fetch!(state.active_by_id, id),
          guards_within?(given, item) or cross?,
          Subsumption.subsumes?(state.arena, given, item, state.subsumption_method),
          do: item

    case subsumed do
      [] ->
        state

      _ ->
        state =
          Enum.reduce(subsumed, state, fn item, st ->
            if guards_within?(given, item) do
              st
            else
              lock_reduced(st, item, MapSet.difference(given.guards, item.guards))
            end
          end)

        active_ids = Enum.map(subsumed, & &1.id)
        state = remove_active(state, active_ids)
        %{state | backward_subsumed: state.backward_subsumed + length(active_ids)}
    end
  end

  # Forward simplification to a fixpoint: unit simplification, CSR, and demodulation.
  defp simplify(%__MODULE__{} = state, item, fuel \\ @max_rewrites) do
    with {:ok, state, item} <- der_simplify(state, item),
         {:ok, state, item} <- unit_simplify(state, item),
         {:ok, state, item} <- csr_simplify(state, item) do
      case demodulate(state, item, fuel) do
        {:proved, state, empty_id} -> {:proved, state, empty_id}
        {:dropped, state} -> {:dropped, state}
        {state, ^item, _fuel} -> {:ok, state, item}
        {state, rewritten, 0} -> {:ok, state, rewritten}
        {state, rewritten, fuel} -> simplify(state, rewritten, fuel)
      end
    end
  end

  # Eager in-place Destructive Equality Resolution (DER):
  # replaces `X != t | C` (where `X` is a free variable not occurring in `t`)
  # with the logically equivalent `C[X := t]` via `:subst` + `:refl` + `:resolve`,
  # and eliminates trivial reflexive disequalities `t != t | C` via `:refl` + `:resolve`.
  defp der_simplify(state, item, fuel \\ 16)
  defp der_simplify(%__MODULE__{} = state, item, 0), do: {:ok, state, item}

  defp der_simplify(%__MODULE__{} = state, item, fuel) do
    case find_der_literal(state.arena, item.lits) do
      nil ->
        {:ok, state, item}

      {:refl, eq_id, t} ->
        {st, refl_item} =
          add_aux_step(state, {:refl, state.next_step_id, t}, MapSet.new([{:pos, eq_id}]), 0)

        resolvent = MapSet.delete(item.lits, {:neg, eq_id})

        {st, res_item} =
          add_step(
            st,
            {:resolve, st.next_step_id, refl_item.id, item.id, {:pos, eq_id}},
            resolvent,
            item.depth,
            item.guards
          )

        if MapSet.size(resolvent) == 0 do
          case handle_empty_clause(st, res_item) do
            {:proved, st2, empty_id} -> {:proved, st2, empty_id}
            {:cont, st2, _} -> {:dropped, st2}
          end
        else
          der_simplify(st, res_item, fuel - 1)
        end

      {:var, var_id, term_id, lhs} ->
        subst = %{var_id => term_id}
        {st, parent_item, u_id} = apply_subst_if_needed(state, item, subst, lhs)
        {arena, eq_uu} = Arena.mk_eq(st.arena, u_id, u_id)
        st = %{st | arena: arena}

        if MapSet.member?(parent_item.lits, {:neg, eq_uu}) do
          {st, refl_item} =
            add_aux_step(st, {:refl, st.next_step_id, u_id}, MapSet.new([{:pos, eq_uu}]), 0)

          resolvent = MapSet.delete(parent_item.lits, {:neg, eq_uu})

          {st, res_item} =
            add_step(
              st,
              {:resolve, st.next_step_id, refl_item.id, parent_item.id, {:pos, eq_uu}},
              resolvent,
              item.depth,
              parent_item.guards
            )

          if MapSet.size(resolvent) == 0 do
            case handle_empty_clause(st, res_item) do
              {:proved, st2, empty_id} -> {:proved, st2, empty_id}
              {:cont, st2, _} -> {:dropped, st2}
            end
          else
            der_simplify(st, res_item, fuel - 1)
          end
        else
          {:ok, state, item}
        end
    end
  end

  defp find_der_literal(arena, lits) do
    Enum.find_value(lits, fn
      {:neg, eq_id} ->
        case Arena.get_node(arena, eq_id) do
          {@tag_eq, _, _, s, s} ->
            {:refl, eq_id, s}

          {@tag_eq, _, _, lhs, rhs} ->
            case {Arena.get_node(arena, lhs), Arena.get_node(arena, rhs)} do
              {{@tag_fvar, _, _, var_id, _}, {_t, r_flags, _, _, _}} ->
                if Bitwise.band(r_flags, 2) == 0 or
                     not MapSet.member?(Arena.free_vars(arena, rhs), var_id) do
                  {:var, var_id, rhs, lhs}
                end

              {{_t, l_flags, _, _, _}, {@tag_fvar, _, _, var_id, _}} ->
                if Bitwise.band(l_flags, 2) == 0 or
                     not MapSet.member?(Arena.free_vars(arena, lhs), var_id) do
                  {:var, var_id, lhs, rhs}
                end

              _ ->
                nil
            end

          _ ->
            nil
        end

      _ ->
        nil
    end)
  end

  # Rewrites `item` with the rules in `rules` (default: all) until no redex is left
  # or `fuel` steps were taken. Each step is a `:subst` instance of the unit
  # equation followed by a `:paramod` replacing the redex in one literal.
  # With the state's own rule index, subterms that no rule rewrites are remembered
  # (`Demodulator.find_redex/4`) until a rule is added: the arena shares subterms,
  # so the clauses of one given clause's inferences repeat most of them.
  @max_dead_terms 200_000

  defp find_redex(%__MODULE__{} = state, nil, item) do
    version = state.rules.next

    dead =
      case state.demod_dead do
        {^version, dead} when map_size(dead.map) < @max_dead_terms -> dead
        _ -> MapSet.new()
      end

    cross? = state.avatar and state.avatar_model

    case Demodulator.find_redex(state.arena, state.rules, item, dead, cross?) do
      {:none, arena, dead} ->
        {:none, %{state | arena: arena, demod_dead: {version, dead}}}

      {:ok, arena, redex, dead} ->
        {:ok, %{state | arena: arena, demod_dead: {version, dead}}, redex}
    end
  end

  defp find_redex(%__MODULE__{} = state, rules, item) do
    cross? = state.avatar and state.avatar_model

    case Demodulator.find_redex(state.arena, rules, item, MapSet.new(), cross?) do
      {:none, arena, _dead} -> {:none, %{state | arena: arena}}
      {:ok, arena, redex, _dead} -> {:ok, %{state | arena: arena}, redex}
    end
  end

  defp demodulate(state, item, fuel, rules \\ nil)

  defp demodulate(%__MODULE__{} = state, item, 0, _rules), do: {state, item, 0}

  defp demodulate(%__MODULE__{} = state, item, fuel, rules) do
    case find_redex(state, rules, item) do
      {:none, state} ->
        {state, item, fuel}

      {:ok, state, redex} ->
        {state, rule_parent, eq_atom} =
          if redex.rule.eq != nil do
            {state, redex.rule.item, redex.rule.eq}
          else
            [{rule_pol, p}] = MapSet.to_list(redex.rule.item.lits)
            truth_name = if rule_pol == :pos, do: "$true", else: "$false"
            {ar, truth_const} = Arena.mk_const(state.arena, truth_name, :o)
            {ar, eq} = Arena.mk_eq(ar, p, truth_const)
            step = {:cnf, state.next_step_id, redex.rule.item.id, {rule_pol, p}, :lift_bool}

            {st, lifted} =
              add_aux_step(
                %{state | arena: ar},
                step,
                MapSet.new([{:pos, eq}]),
                redex.rule.item.depth,
                redex.rule.item.guards
              )

            {st, Map.put(lifted, :fvar_ids, redex.rule.item.fvar_ids), eq}
          end

        {state, rule_inst, eq_inst} =
          apply_subst_if_needed(state, rule_parent, redex.subst, eq_atom)

        {pol, atom} = lit = redex.lit
        {arena, replaced} = replace_subterm(state.arena, atom, redex.from, redex.to)
        {arena, new_atom} = Arena.beta_eta_norm(arena, replaced)
        lits = item.lits |> MapSet.delete(lit) |> MapSet.put({pol, new_atom})
        state = %{state | arena: arena, rewrites: state.rewrites + 1}

        step =
          {:paramod, state.next_step_id, rule_inst.id, item.id, eq_inst, lit, {pol, new_atom}}

        state =
          if guards_within?(redex.rule.item, item) do
            state
          else
            lock_reduced(state, item, MapSet.difference(redex.rule.item.guards, item.guards))
          end

        guards = MapSet.union(item.guards, redex.rule.item.guards)
        {state, rewritten} = add_step(state, step, lits, item.depth, guards)
        {state, rewritten} = eliminate_truth_literals(state, rewritten)

        cond do
          MapSet.size(rewritten.lits) == 0 ->
            case handle_empty_clause(state, rewritten) do
              {:proved, st, empty_id} -> {:proved, st, empty_id}
              {:cont, st, _} -> {:dropped, st}
            end

          tautology_clause?(state.arena, rewritten.lits) ->
            {state, rewritten, 0}

          true ->
            demodulate(state, rewritten, fuel - 1, rules)
        end
    end
  end

  defp eliminate_truth_literals(state, item) do
    false_lit =
      Enum.find(item.lits, fn {pol, atom} ->
        (pol == :pos and Terms.const_named?(state.arena, atom, "$false")) or
          (pol == :neg and Terms.const_named?(state.arena, atom, "$true"))
      end)

    if false_lit do
      step = {:cnf, state.next_step_id, item.id, false_lit, :truth}
      new_lits = MapSet.delete(item.lits, false_lit)
      {state, next_item} = add_step(state, step, new_lits, item.depth, item.guards)
      eliminate_truth_literals(state, next_item)
    else
      {state, item}
    end
  end

  # Leo-III `SimplificationControl.rewritable`: active clauses the new rules of
  # `given` can rewrite leave the active set; their normal forms re-enter the
  # passive set. Candidates are prefiltered with each rule's left-hand side as a
  # feature-vector query (a redex instance is a subterm of the clause).
  defp backward_demodulate(%__MODULE__{demodulation: false} = state, _given), do: state

  defp backward_demodulate(%__MODULE__{} = state, given) do
    case Demodulator.rules(state.arena, given, state.demod_opts) do
      [] ->
        state

      rules ->
        index = Demodulator.add_rules(DiscriminationTree.new(), state.arena, rules)
        queries = Enum.map(rules, &Subsumption.term_query_fv(state.arena, &1.lhs))

        candidates =
          state.active_index
          |> FVIndex.subsumed_batch(queries)
          |> Enum.concat()
          |> Enum.uniq()
          |> Enum.map(&Map.fetch!(state.active_by_id, &1))

        {state, rewritten} =
          Enum.reduce(candidates, {state, []}, fn item, {st, acc} ->
            case demodulate(st, item, @max_rewrites, index) do
              {:proved, st, empty_id} ->
                {%{st | refuted: st.refuted || empty_id}, acc}

              {:dropped, st} ->
                {st, [{item.id, nil} | acc]}

              {st, ^item, _} ->
                {st, acc}

              {st, new_item, _} ->
                {st, [{item.id, new_item} | acc]}
            end
          end)

        state
        |> remove_active(Enum.map(rewritten, &elem(&1, 0)))
        |> Map.update!(:backward_rewritten, &(&1 + length(rewritten)))
        |> enqueue_passive(rewritten |> Enum.map(&elem(&1, 1)) |> Enum.reject(&is_nil/1))
    end
  end

  # Clause Condensation (`condense_clause/2`):
  # If matching two same-polarity literals `{pol, a2}` -> `{pol, a1}` yields a substitution
  # `subst` that maps `clause_item.lits` onto a strict subset of itself, replaces `clause_item`
  # with the condensed clause via an LCF `:subst` step.
  defp condense_clause(%__MODULE__{} = state, clause_item) do
    if MapSet.size(clause_item.fvar_ids) <= 1 or MapSet.size(clause_item.lits) <= 1 do
      {state, clause_item}
    else
      lits = MapSet.to_list(clause_item.lits)

      cond_subst =
        Enum.find_value(lits, fn {pol1, a1} ->
          Enum.find_value(lits, fn {pol2, a2} ->
            if pol1 == pol2 and a1 != a2 do
              case Arena.match_pattern(state.arena, a2, a1) do
                {:ok, subst} when map_size(subst) > 0 ->
                  {arena, cand_lits} =
                    Enum.reduce(clause_item.lits, {state.arena, MapSet.new()}, fn {p, id},
                                                                                  {ar, acc} ->
                      {ar, id2} = Arena.subst_fvar(ar, id, subst)
                      {ar, MapSet.put(acc, {p, id2})}
                    end)

                  if MapSet.size(cand_lits) < MapSet.size(clause_item.lits) and
                       MapSet.subset?(cand_lits, clause_item.lits) do
                    {arena, subst}
                  else
                    nil
                  end

                _ ->
                  nil
              end
            else
              nil
            end
          end)
        end)

      case cond_subst do
        nil ->
          {state, clause_item}

        {arena, subst} ->
          st = %{state | arena: arena}
          {st, condensed_item} = emit_subst_step(st, clause_item, subst, clause_item.depth)
          condense_clause(st, condensed_item)
      end
    end
  end

  # Eager Unit-Clause Subsumption Resolution (`unit_simplify/2`):
  # Strips any literal `{pol, target_atom}` from `clause_item` that is matched by an
  # opposite-polarity 1-literal unit clause in `state.units` via `:subst` + `:resolve`.
  defp unit_simplify(%__MODULE__{unit_count: 0} = state, clause_item),
    do: {:ok, state, clause_item}

  defp unit_simplify(%__MODULE__{} = state, clause_item) do
    match_res =
      Enum.find_value(clause_item.lits, fn {pol, target_atom} ->
        state.units
        |> DiscriminationTree.lookup(state.arena, opposite(pol), target_atom)
        |> Enum.find_value(fn unit_c ->
          {unit_pol, unit_atom} = unit_c.unit_lit

          with true <- unit_c.id != clause_item.id,
               true <-
                 guards_within?(unit_c, clause_item) or (state.avatar and state.avatar_model),
               {:ok, subst} <- Arena.match_pattern(state.arena, unit_atom, target_atom),
               true <- Demodulator.idempotent?(state.arena, subst) do
            {:unit_subst, pol, target_atom, unit_c, unit_pol, unit_atom, subst}
          else
            _ -> nil
          end
        end)
      end) || find_isolated_unit_match(state, clause_item)

    case match_res do
      nil ->
        {:ok, state, clause_item}

      {mode, _pol, target_atom, unit_c, unit_pol, unit_atom, subst} ->
        {st, unit_inst, clause_inst, resolve_target} =
          case mode do
            :unit_subst ->
              {st, ui, _} = apply_subst_if_needed(state, unit_c, subst, unit_atom)
              {st, ui, clause_item, target_atom}

            :clause_subst ->
              {st, ci, ta} = apply_subst_if_needed(state, clause_item, subst, target_atom)
              {st, unit_c, ci, ta}
          end

        {pos_inst, neg_inst} =
          if unit_pol == :pos do
            {unit_inst, clause_inst}
          else
            {clause_inst, unit_inst}
          end

        case find_resolvable_atom(st.arena, pos_inst.lits, neg_inst.lits, resolve_target) do
          {:ok, arena, resolve_atom, pos_lit, neg_lit} ->
            st = %{st | arena: arena}

            st =
              if guards_within?(unit_c, clause_item) do
                st
              else
                extra = MapSet.difference(unit_c.guards, clause_item.guards)
                lock_reduced(st, clause_item, extra)
              end

            resolvent =
              MapSet.union(
                MapSet.delete(pos_inst.lits, pos_lit),
                MapSet.delete(neg_inst.lits, neg_lit)
              )

            depth = max(clause_item.depth, unit_c.depth)
            guards = MapSet.union(clause_item.guards, unit_c.guards)

            {st, res_item} =
              add_step(
                st,
                {:resolve, st.next_step_id, pos_inst.id, neg_inst.id, {:pos, resolve_atom}},
                resolvent,
                depth,
                guards
              )

            if MapSet.size(resolvent) == 0 do
              case handle_empty_clause(st, res_item) do
                {:proved, st2, empty_id} -> {:proved, st2, empty_id}
                {:cont, st2, _} -> {:dropped, st2}
              end
            else
              unit_simplify(st, res_item)
            end

          :error ->
            {:ok, state, clause_item}
        end
    end
  end

  # Reverse unit simplification for variable-isolated literals: if `clause_item`
  # has `>= 2` literals and literal `{pol, target_atom}` contains free variables
  # that do NOT occur in any other literal of `clause_item` (e.g. `~a(X, Y) | C`),
  # then any opposite-polarity unit `unit_c` that is an instance of `target_atom`
  # strictly eliminates `{pol, target_atom}` via `:subst` on `clause_item` + `:resolve`,
  # leaving every remaining literal unchanged.
  defp find_isolated_unit_match(%__MODULE__{fp_index: fp} = state, clause_item)
       when fp != nil do
    if MapSet.size(clause_item.lits) < 2 or MapSet.size(clause_item.fvar_ids) == 0 do
      nil
    else
      lit_fvs =
        Enum.map(clause_item.lits, fn {pol, atom} ->
          {pol, atom, MapSet.new(Arena.fvar_ids(state.arena, atom))}
        end)

      isolated =
        Enum.filter(lit_fvs, fn {_pol, atom, fvs} ->
          MapSet.size(fvs) > 0 and
            Enum.all?(lit_fvs, fn {_p2, a2, fvs2} ->
              a2 == atom or MapSet.disjoint?(fvs, fvs2)
            end)
        end)

      Enum.find_value(isolated, fn {pol, target_atom, _fvs} ->
        opp = opposite(pol)

        fps =
          case get_atom_fp(state.arena, clause_item, target_atom) do
            {:eq, {q0, q1, q2, q3, q4, q5, q6, q7} = fp_v, _l, _r} ->
              [fp_v, {q0, q2, q1, q3, q6, q7, q4, q5}]

            {:other, fp_v} ->
              [fp_v]
          end

        state.fp_index.atoms
        |> FingerprintIndex.query(fps, :unify, fp_query_opts(state, state.fp_index.atoms))
        |> Enum.find_value(fn hits ->
          Enum.find_value(hits, fn
            {uid, ^opp} ->
              case Map.get(state.active_by_id, uid) do
                %{unit_lit: {unit_pol, unit_atom}} = unit_c ->
                  with true <- unit_c.id != clause_item.id,
                       true <-
                         guards_within?(unit_c, clause_item) or
                           (state.avatar and state.avatar_model),
                       true <- MapSet.disjoint?(clause_item.fvar_ids, unit_c.fvar_ids),
                       {:ok, subst} <- Arena.match_pattern(state.arena, target_atom, unit_atom),
                       true <- Demodulator.idempotent?(state.arena, subst) do
                    {:clause_subst, pol, target_atom, unit_c, unit_pol, unit_atom, subst}
                  else
                    _ -> nil
                  end

                _ ->
                  nil
              end

            _ ->
              nil
          end)
        end)
      end)
    end
  end

  defp find_isolated_unit_match(_state, _clause_item), do: nil

  # Non-Unit Contextual Simplify-Reflect (`Astraea.Engine.Csr`):
  # Strips a literal from `item` when an active clause `D` (2..5 literals, guards
  # within `item`) matches that literal with opposite polarity and all remaining
  # literals of `D` into `item` via `:subst` + `:resolve`.
  defp csr_simplify(%__MODULE__{csr?: false} = state, item), do: {:ok, state, item}

  defp csr_simplify(%__MODULE__{csr_by_head: csr_by_head} = state, item)
       when map_size(csr_by_head) == 0,
       do: {:ok, state, item}

  defp csr_simplify(%__MODULE__{} = state, item) do
    item_size = MapSet.size(item.lits)

    if item_size < 2 do
      {:ok, state, item}
    else
      cand_ids =
        Enum.reduce(item.lits, MapSet.new(), fn {pol, atom}, acc ->
          opp = opposite(pol)
          head = HeadIndex.head(state.arena, atom)

          acc =
            case Map.get(state.csr_by_head, {opp, head}) do
              nil -> acc
              ids -> MapSet.union(acc, ids)
            end

          if head == :flex do
            acc
          else
            case Map.get(state.csr_by_head, {opp, :flex}) do
              nil -> acc
              ids -> MapSet.union(acc, ids)
            end
          end
        end)

      if MapSet.size(cand_ids) == 0 do
        {:ok, state, item}
      else
        candidates =
          Enum.reduce(cand_ids, [], fn id, acc ->
            case Map.get(state.active_by_id, id) do
              nil ->
                acc

              c ->
                if MapSet.size(c.lits) <= item_size and
                     (guards_within?(c, item) or (state.avatar and state.avatar_model)),
                   do: [c | acc],
                   else: acc
            end
          end)

        case Csr.find_reduction(state.arena, item, candidates) do
          :none ->
            {:ok, state, item}

          {:ok,
           %{
             active: active_c,
             active_lit: {a_pol, a_atom},
             target_lit: {_t_pol, t_atom},
             subst: subst
           }} ->
            {st, active_inst, _} = apply_subst_if_needed(state, active_c, subst, a_atom)

            {pos_inst, neg_inst} =
              if a_pol == :pos do
                {active_inst, item}
              else
                {item, active_inst}
              end

            case find_resolvable_atom(st.arena, pos_inst.lits, neg_inst.lits, t_atom) do
              {:ok, arena, resolve_atom, pos_lit, neg_lit} ->
                resolvent =
                  MapSet.union(
                    MapSet.delete(pos_inst.lits, pos_lit),
                    MapSet.delete(neg_inst.lits, neg_lit)
                  )

                if MapSet.size(resolvent) >= item_size do
                  {:ok, state, item}
                else
                  st = %{st | arena: arena, csr_reductions: st.csr_reductions + 1}

                  st =
                    if guards_within?(active_c, item) do
                      st
                    else
                      extra = MapSet.difference(active_c.guards, item.guards)
                      lock_reduced(st, item, extra)
                    end

                  depth = max(item.depth, active_c.depth)
                  guards = MapSet.union(item.guards, active_c.guards)

                  {st, res_item} =
                    add_step(
                      st,
                      {:resolve, st.next_step_id, pos_inst.id, neg_inst.id, {:pos, resolve_atom}},
                      resolvent,
                      depth,
                      guards
                    )

                  if MapSet.size(resolvent) == 0 do
                    case handle_empty_clause(st, res_item) do
                      {:proved, st2, empty_id} -> {:proved, st2, empty_id}
                      {:cont, st2, _} -> {:dropped, st2}
                    end
                  else
                    csr_simplify(st, res_item)
                  end
                end

              :error ->
                {:ok, state, item}
            end
        end
      end
    end
  end

  @max_backward_csr_candidates 64

  # Backward Non-Unit Contextual Simplify-Reflect: active clauses (2..5 literals)
  # whose AVATAR guards include `given`'s guards and that `given` reduces leave the
  # active set and re-enter passive with the reduced clause.
  defp backward_csr(%__MODULE__{csr?: false} = state, _given), do: state
  defp backward_csr(%__MODULE__{refuted: id} = state, _given) when id != nil, do: state

  defp backward_csr(%__MODULE__{csr_by_head: csr_by_head} = state, _given)
       when map_size(csr_by_head) == 0,
       do: state

  defp backward_csr(%__MODULE__{} = state, given) do
    if not Csr.eligible_active?(given) do
      state
    else
      given_size = MapSet.size(given.lits)

      cand_ids =
        Enum.reduce(given.lits, MapSet.new(), fn {pol, atom}, acc ->
          opp = opposite(pol)
          head = HeadIndex.head(state.arena, atom)

          acc =
            case Map.get(state.csr_by_head, {opp, head}) do
              nil -> acc
              ids -> MapSet.union(acc, ids)
            end

          if head == :flex do
            acc
          else
            case Map.get(state.csr_by_head, {opp, :flex}) do
              nil -> acc
              ids -> MapSet.union(acc, ids)
            end
          end
        end)

      if MapSet.size(cand_ids) == 0 do
        state
      else
        {candidates, _count} =
          Enum.reduce_while(cand_ids, {[], 0}, fn id, {acc, count} ->
            if count >= @max_backward_csr_candidates do
              {:halt, {acc, count}}
            else
              case Map.get(state.active_by_id, id) do
                nil ->
                  {:cont, {acc, count}}

                cand ->
                  if id != given.id and MapSet.size(cand.lits) >= given_size and
                       guards_within?(given, cand) do
                    {:cont, {[cand | acc], count + 1}}
                  else
                    {:cont, {acc, count}}
                  end
              end
            end
          end)

        if candidates == [] do
          state
        else
          {state, rewritten} =
            Enum.reduce_while(candidates, {state, []}, fn active_c, {st, acc} ->
              case Csr.reduce_clause(st.arena, active_c, given) do
                :none ->
                  {:cont, {st, acc}}

                {:ok,
                 %{
                   active: ^given,
                   active_lit: {a_pol, a_atom},
                   target_lit: {_t_pol, t_atom},
                   subst: subst
                 }} ->
                  {st_sub, given_inst, _} = apply_subst_if_needed(st, given, subst, a_atom)

                  {pos_inst, neg_inst} =
                    if a_pol == :pos do
                      {given_inst, active_c}
                    else
                      {active_c, given_inst}
                    end

                  case find_resolvable_atom(st_sub.arena, pos_inst.lits, neg_inst.lits, t_atom) do
                    {:ok, arena, resolve_atom, pos_lit, neg_lit} ->
                      resolvent =
                        MapSet.union(
                          MapSet.delete(pos_inst.lits, pos_lit),
                          MapSet.delete(neg_inst.lits, neg_lit)
                        )

                      if MapSet.size(resolvent) >= MapSet.size(active_c.lits) do
                        {:cont, {st, acc}}
                      else
                        st_next = %{
                          st_sub
                          | arena: arena,
                            csr_reductions: st_sub.csr_reductions + 1
                        }

                        depth = max(active_c.depth, given.depth)
                        guards = MapSet.union(active_c.guards, given.guards)

                        {st_next, res_item} =
                          add_step(
                            st_next,
                            {:resolve, st_next.next_step_id, pos_inst.id, neg_inst.id,
                             {:pos, resolve_atom}},
                            resolvent,
                            depth,
                            guards
                          )

                        if MapSet.size(resolvent) == 0 do
                          case handle_empty_clause(st_next, res_item) do
                            {:proved, st2, empty_id} ->
                              {:halt,
                               {%{st2 | refuted: st2.refuted || empty_id},
                                [{active_c.id, nil} | acc]}}

                            {:cont, st2, _} ->
                              {:cont, {st2, [{active_c.id, nil} | acc]}}
                          end
                        else
                          {:cont, {st_next, [{active_c.id, res_item} | acc]}}
                        end
                      end

                    :error ->
                      {:cont, {st, acc}}
                  end
              end
            end)

          if rewritten == [] do
            state
          else
            state
            |> remove_active(Enum.map(rewritten, &elem(&1, 0)))
            |> enqueue_passive(rewritten |> Enum.map(&elem(&1, 1)) |> Enum.reject(&is_nil/1))
          end
        end
      end
    end
  end

  # ---------------------------------------------------------------------------
  # Inference Generation over the higher-order calculus (`Astraea.Calculus.*`):
  # EqRes, Factoring, HO Instantiation, Resolution, Paramod, PrimSubst,
  # Extensionality, Choice, followed by search-time clausification.
  #
  # Strategy options (read from `state.opts`):
  #   :unify_depth (2), :unifier_count (2), :unify_steps (24) - pre-unification bounds
  #   :prim_subst (1, level 0-3), :prim_subst_depth (2) - primitive substitution
  #   :ext_inferences (true) - BoolExt / FuncExt on given clauses
  #   :choice (true) - Hilbert choice instances
  #   :choice_flex (true) - instantiate applied choice-typed variables with choice operators
  #   :bool_hoist (true) - case split on formulas in argument positions (`Calculus.BoolHoist`)
  #   :constraint_resolution (true) - resolve atoms that differ at function or Boolean
  #     type, keeping the differences as negative equations (`Calculus.Disagreement`)
  #   :constraint_flex (false) - constraint resolution also keeps applied-variable
  #     differences as constraints (delayed unification)
  #   :ordered (false), :literal_selection (:none | :neg_max) - see `Calculus.Ordering`
  #   :fingerprints (true), :fingerprint_backend (:auto) - partner retrieval
  #   :paramod_flex (false) - also paramodulate into flex-headed subterms
  #   :green_targets (false) - paramodulate only into green subterms
  #   :fluid_sup (false), :fluid_max (8) - FluidSup into applied variables (`Calculus.Fluid`)
  #   :induction (false) - goal instances of stated induction principles (`Calculus.Induction`)
  #   :flex_resolution (:ground | :all) - a flex-headed literal atom with arguments
  #     (never a pattern at the top level) is resolved and factored only against
  #     ground atoms or atoms containing one of its arguments under `:ground`, since
  #     by imitation it unifies with any atom
  # ---------------------------------------------------------------------------

  @eq_res_unifiers 2

  defp generate_inferences(%__MODULE__{} = state, given, true = _atomic?) do
    with {:cont, state, items0} <- try_func_ext_unit(state, given),
         {:cont, state, items1} <- try_immediate_eq_resolution(state, given),
         {:cont, state, items2} <- try_factoring(state, given),
         {:cont, state, items2b} <- try_eq_fact(state, given),
         {:cont, state, items3} <-
           guessing(state, @guess_prim_subst, &try_ho_pred_instantiation(&1, given)),
         {:cont, state, items4} <- try_binary_resolution(state, given),
         {:cont, state, items5} <- try_superposition(state, given),
         {:cont, state, items5b} <- try_arg_cong(state, given),
         {:cont, state, items6} <-
           guessing(state, @guess_prim_subst, &try_prim_subst(&1, given)),
         {:cont, state, items7} <- try_extensionality(state, given),
         {:cont, state, items8} <- guessing(state, @guess_func_spec, &try_func_spec(&1, given)),
         {:cont, state, items9} <-
           guessing(state, @guess_special, &try_special_instances(&1, given)),
         {:cont, state, items10} <- guessing(state, @guess_choice, &try_choice(&1, given)),
         {:cont, state, items11} <- try_induction(state, given),
         {:cont, state, items12} <-
           guessing(state, @guess_domain, &try_domain_instances(&1, given)),
         {:cont, state, items13} <-
           guessing(state, @guess_inverse, &try_inverse_instances(&1, given)),
         {:cont, state, items14} <- try_bool_hoist(state, given),
         {:cont, state, items15} <- try_constraint_resolution(state, given),
         {:cont, state, items16} <- try_decompose_negative(state, given) do
      clausify_items(
        state,
        items0 ++
          items1 ++
          items2 ++
          items2b ++
          items3 ++
          items4 ++
          items5 ++
          items5b ++
          items6 ++
          items7 ++
          items8 ++
          items9 ++
          items10 ++
          items11 ++
          items12 ++
          items13 ++
          items14 ++
          items15 ++
          items16
      )
    end
  end

  defp generate_inferences(%__MODULE__{} = state, given, false = _atomic?) do
    clausify_items(state, [given])
  end

  defp calculus_opt(%__MODULE__{} = state, key, default),
    do: Keyword.get(state.opts, key, default)

  defp cutoff(%__MODULE__{} = state, n \\ 1),
    do: %{
      state
      | unification_cutoffs: state.unification_cutoffs + n,
        iter_cutoffs: state.iter_cutoffs + n
    }

  # Threads `fun` over `enum`, collecting derived items until one call proves `$false`.
  # Past the deadline it stops early: a single given clause can have thousands of
  # inferences, and the loop only checks the deadline between given clauses.
  defp each_inference(%__MODULE__{} = state, [], _fun), do: {:cont, state, []}

  defp each_inference(%__MODULE__{} = state, list, fun) when is_list(list) do
    each_inference_list(list, state, fun, [], 0)
  end

  defp each_inference(%__MODULE__{} = state, enum, fun) do
    Enum.reduce_while(enum, {:cont, state, []}, fn x, {:cont, st, acc} ->
      if past_deadline?(st) do
        {:halt, {:cont, %{st | discarded_clauses: st.discarded_clauses + 1}, acc}}
      else
        case fun.(st, x) do
          {:proved, _, _} = proved -> {:halt, proved}
          {:cont, st, []} -> {:cont, {:cont, st, acc}}
          {:cont, st, [one]} -> {:cont, {:cont, st, [one | acc]}}
          {:cont, st, items} -> {:cont, {:cont, st, items ++ acc}}
        end
      end
    end)
  end

  defp each_inference_list([], st, _fun, acc, _n), do: {:cont, st, acc}

  defp each_inference_list([x | rest], st, fun, acc, n) do
    if Bitwise.band(n, 15) == 0 and past_deadline?(st) do
      {:cont, %{st | discarded_clauses: st.discarded_clauses + 1}, acc}
    else
      case fun.(st, x) do
        {:proved, _, _} = proved ->
          proved

        {:cont, st2, []} ->
          each_inference_list(rest, st2, fun, acc, n + 1)

        {:cont, st2, [one]} ->
          each_inference_list(rest, st2, fun, [one | acc], n + 1)

        {:cont, st2, items} ->
          each_inference_list(rest, st2, fun, items ++ acc, n + 1)
      end
    end
  end

  defp past_deadline?(%__MODULE__{guided: nil, deadline_ms: deadline}) when is_integer(deadline),
    do: System.monotonic_time(:millisecond) >= deadline

  defp past_deadline?(_state), do: false

  @compile {:inline, effective_unify_bounds: 1}
  defp effective_unify_bounds(%__MODULE__{} = state) do
    if state.iter_cutoffs >= state.unify_cutoff_throttle do
      state.throttled_unify_bounds
    else
      state.unify_bounds
    end
  end

  # Pre-unifiers of `pairs` (`Calculus.Unify`), bounded by the strategy options.
  defp unifiers(%__MODULE__{} = state, pairs), do: unifiers(state, pairs, [])

  defp unifiers(%__MODULE__{} = state, pairs, []) do
    {arena, next_fvar, substs, cut} =
      Unify.unifiers(state.arena, pairs, state.next_fvar_id, effective_unify_bounds(state))

    {cutoff(%{state | arena: arena, next_fvar_id: next_fvar}, cut), substs}
  end

  defp unifiers(%__MODULE__{} = state, pairs, opts) do
    bounds = Keyword.merge(effective_unify_bounds(state), opts)

    {arena, next_fvar, substs, cut} =
      Unify.unifiers(state.arena, pairs, state.next_fvar_id, bounds)

    {cutoff(%{state | arena: arena, next_fvar_id: next_fvar}, cut), substs}
  end

  # Bounds of one delayed-unification step. The keys are disjoint from the unify
  # bounds, so appending equals `Keyword.merge/2` without its per-call filtering.
  @delayed_bounds [max_constraints: 1, max_constrained: 1]

  defp unifiers_with_constraints(%__MODULE__{} = state, pairs, opts) do
    bounds =
      if opts == :delayed,
        do: effective_unify_bounds(state) ++ @delayed_bounds,
        else: Keyword.merge(effective_unify_bounds(state), opts)

    {arena, next_fvar, substs, constraints, cut} =
      Unify.unifiers_with_constraints(state.arena, pairs, state.next_fvar_id, bounds)

    {cutoff(%{state | arena: arena, next_fvar_id: next_fvar}, cut), substs, constraints}
  end

  # True iff `lits` has at most one negative equation (the delayed-unification
  # condition). Walks the MapSet's key map directly and stops at the second one.
  defp few_neg_eqs?(arena, %MapSet{map: lits_map}),
    do: few_neg_eqs?(arena, :maps.next(:maps.iterator(lits_map)), 0)

  defp few_neg_eqs?(_arena, :none, _seen), do: true

  defp few_neg_eqs?(arena, {{:neg, atom_id}, _, iter}, seen) do
    case Arena.get_node(arena, atom_id) do
      {@tag_eq, _, _, _, _} when seen >= 1 -> false
      {@tag_eq, _, _, _, _} -> few_neg_eqs?(arena, :maps.next(iter), seen + 1)
      _ -> few_neg_eqs?(arena, :maps.next(iter), seen)
    end
  end

  defp few_neg_eqs?(arena, {_lit, _, iter}, seen), do: few_neg_eqs?(arena, :maps.next(iter), seen)

  defp atom_unifiers_with_constraints(%__MODULE__{} = state, a1, a2, orient, opts) do
    problems =
      case {Arena.get_node(state.arena, a1), Arena.get_node(state.arena, a2)} do
        {{@tag_eq, _, _, l1, r1}, {@tag_eq, _, _, l2, r2}} ->
          case orient do
            :direct ->
              [[{l1, l2}, {r1, r2}]]

            :swapped ->
              [[{l1, r2}, {r1, l2}]]

            _ ->
              if l1 == r1 or l2 == r2,
                do: [[{l1, l2}, {r1, r2}]],
                else: [[{l1, l2}, {r1, r2}], [{l1, r2}, {r1, l2}]]
          end

        _ ->
          [[{a1, a2}]]
      end

    case problems do
      [pairs] ->
        unifiers_with_constraints(state, pairs, opts)

      [p1, p2] ->
        {st1, s1, c1} = unifiers_with_constraints(state, p1, opts)
        {st2, s2, c2} = unifiers_with_constraints(st1, p2, opts)

        substs =
          cond do
            s1 == [] -> s2
            s2 == [] -> s1
            true -> Enum.uniq(s1 ++ s2)
          end

        max_constrained =
          if opts == :delayed,
            do: @delayed_bounds[:max_constrained],
            else: Keyword.get(opts, :max_constrained, 1)

        constraints =
          case {c1, c2} do
            {[], []} -> []
            {[], _} -> Enum.take(c2, max_constrained)
            {_, []} -> Enum.take(c1, max_constrained)
            _ -> Enum.uniq(c1 ++ c2) |> Enum.take(max_constrained)
          end

        {st2, substs, constraints}
    end
  end

  # Unifiers of two literal atoms, modulo the symmetry of a top-level equation.
  # `orient` (`:single | :direct | :swapped | :both`) avoids attempting an
  # equation orientation already rejected by fingerprint compatibility.
  defp atom_unifiers(%__MODULE__{} = state, a1, a2, orient) do
    problems =
      case {Arena.get_node(state.arena, a1), Arena.get_node(state.arena, a2)} do
        {{@tag_eq, _, _, l1, r1}, {@tag_eq, _, _, l2, r2}} ->
          case orient do
            :direct ->
              [[{l1, l2}, {r1, r2}]]

            :swapped ->
              [[{l1, r2}, {r1, l2}]]

            _ ->
              if l1 == r1 or l2 == r2,
                do: [[{l1, l2}, {r1, r2}]],
                else: [[{l1, l2}, {r1, r2}], [{l1, r2}, {r1, l2}]]
          end

        _ ->
          [[{a1, a2}]]
      end

    case problems do
      [pairs] ->
        unifiers(state, pairs)

      [p1, p2] ->
        {st1, s1} = unifiers(state, p1)
        {st2, s2} = unifiers(st1, p2)

        cond do
          s1 == [] -> {st2, s2}
          s2 == [] -> {st2, s1}
          true -> {st2, Enum.uniq(s1 ++ s2)}
        end
    end
  end

  # Search-time clausification (`Calculus.Cnf`) of derived clauses via `:cnf` steps.
  defp clausify_items(%__MODULE__{} = state, items) do
    each_inference(state, items, &clausify_item(&1, &2, []))
  end

  defp clausify_item(%__MODULE__{} = state, %{lazy: _} = item, _opts), do: {:cont, state, [item]}

  defp clausify_item(%__MODULE__{} = state, item, opts) do
    if Cnf.atomic?(state.arena, item.lits, opts) do
      {:cont, state, [item]}
    else
      {arena, next_fvar, tree, cut} = Cnf.expand(state.arena, item.lits, state.next_fvar_id, opts)
      state = cutoff(%{state | arena: arena, next_fvar_id: next_fvar}, cut)
      replay_cnf(state, item, tree)
    end
  end

  defp replay_cnf(%__MODULE__{} = state, item, :atomic) do
    if MapSet.size(item.lits) == 0 do
      case handle_empty_clause(state, item) do
        {:proved, st, id} -> {:proved, st, id}
        {:cont, st, _} -> {:cont, st, []}
      end
    else
      {:cont, state, [item]}
    end
  end

  defp replay_cnf(%__MODULE__{} = state, _item, :tautology), do: {:cont, state, []}

  defp replay_cnf(%__MODULE__{} = state, item, {:expand, lit, branches}) do
    each_inference(state, branches, fn st, {rule, lits, sub} ->
      {st, child} =
        add_step(st, {:cnf, st.next_step_id, item.id, lit, rule}, lits, item.depth, item.guards)

      replay_cnf(st, child, sub)
    end)
  end

  # 0. Positive Functional Extensionality (xi-rule) on 1-variable unit equations:
  # `u(X) = v(X) |- (^ [X]: u(X)) = (^ [X]: v(X))` (e.g., `f @ X = X |- f = (^ [X]: X)`)
  defp try_func_ext_unit(%__MODULE__{} = state, clause_item) do
    with [{:pos, eq_id}] <- MapSet.to_list(clause_item.lits),
         true <- MapSet.size(clause_item.fvar_ids) == 1,
         {@tag_eq, _, _, lhs, rhs} <- Arena.get_node(state.arena, eq_id),
         [{fvar_id, var_ty}] <- MapSet.to_list(clause_fvars(state.arena, clause_item.lits)) do
      {arena, fv_node} = Arena.mk_fvar(state.arena, fvar_id, var_ty)
      {arena, abs_l} = Arena.abstract_subterm(arena, lhs, fv_node, 0)
      {arena, abs_r} = Arena.abstract_subterm(arena, rhs, fv_node, 0)
      {arena, lam_l} = Arena.mk_lam(arena, var_ty, abs_l)
      {arena, lam_r} = Arena.mk_lam(arena, var_ty, abs_r)
      {arena, norm_l} = Arena.beta_eta_norm(arena, lam_l)
      {arena, norm_r} = Arena.beta_eta_norm(arena, lam_r)
      {arena, new_eq} = Arena.mk_eq(arena, norm_l, norm_r)
      st = %{state | arena: arena}
      step = {:func_ext, st.next_step_id, clause_item.id, fvar_id, var_ty}

      {st, ext_item} =
        add_step(
          st,
          step,
          MapSet.new([{:pos, new_eq}]),
          clause_item.depth + 1,
          clause_item.guards
        )

      {:cont, st, [ext_item]}
    else
      _ -> {:cont, state, []}
    end
  end

  # 1. Equality Resolution: `C \/ ~(s = t)` for every pre-unifier of `s` and `t`
  defp try_immediate_eq_resolution(%__MODULE__{} = state, clause_item) do
    case collect_neg_eqs(:maps.next(:maps.iterator(clause_item.lits.map)), state.arena, []) do
      [] ->
        {:cont, state, []}

      neg_eqs ->
        each_inference(state, neg_eqs, fn st, {:neg, eq_id} ->
          {@tag_eq, _, _, lhs, rhs} = Arena.get_node(st.arena, eq_id)

          if fast_unifiable?(st.arena, lhs, rhs, 2) do
            {st, substs} = unifiers(st, [{lhs, rhs}], max_unifiers: @eq_res_unifiers)
            each_inference(st, substs, &eq_resolve(&1, clause_item, lhs, &2))
          else
            {:cont, st, []}
          end
        end)
    end
  end

  # Zero-allocation, sound syntactic over-approximation of `Unify.unifiers(arena, [{s, t}], ...)`.
  # Only returns `false` on definite rigid-rigid head/arity clashes (which always fail at depth 0
  # with 0 cutoffs); flexible heads, lambdas, combinators, bound variables, and deeper subterms
  # conservatively return `true`.
  defp fast_unifiable?(_arena, s, s, _depth), do: true

  defp fast_unifiable?(arena, s, t, depth) do
    {ts, _fs, _ty_s, ls, rs} = Arena.get_node(arena, s)
    {tt, _ft, _ty_t, lt, rt} = Arena.get_node(arena, t)

    case {ts, tt} do
      {tag, _} when tag in [@tag_fvar, @tag_lam, @tag_bvar] or tag > @tag_skolem ->
        true

      {_, tag} when tag in [@tag_fvar, @tag_lam, @tag_bvar] or tag > @tag_skolem ->
        true

      {@tag_app, @tag_app} ->
        fast_unifiable_spine?(arena, ls, rs, lt, rt, depth) != :clash

      {@tag_app, _} ->
        not rigid_app_head?(arena, ls)

      {_, @tag_app} ->
        not rigid_app_head?(arena, lt)

      {tag1, tag2} when tag1 != tag2 ->
        false

      {@tag_const, @tag_const} ->
        false

      {@tag_skolem, @tag_skolem} ->
        false

      {@tag_not, @tag_not} ->
        depth == 0 or fast_unifiable?(arena, ls, lt, depth - 1)

      {@tag_or, @tag_or} ->
        depth == 0 or
          (fast_unifiable?(arena, ls, lt, depth - 1) and
             fast_unifiable?(arena, rs, rt, depth - 1))

      {@tag_eq, @tag_eq} ->
        Arena.type_of(arena, ls) == Arena.type_of(arena, lt) and
          (depth == 0 or
             (fast_unifiable?(arena, ls, lt, depth - 1) and
                fast_unifiable?(arena, rs, rt, depth - 1)))

      {@tag_forall, @tag_forall} ->
        ls == lt
    end
  end

  defp fast_unifiable_spine?(arena, fun1, arg1, fun2, arg2, depth) do
    case fast_unifiable_heads(arena, fun1, fun2, depth) do
      :same_rigid when depth > 0 ->
        if fast_unifiable?(arena, arg1, arg2, depth - 1), do: :same_rigid, else: :clash

      other ->
        other
    end
  end

  defp fast_unifiable_heads(arena, t1, t2, depth) do
    n1 = Arena.get_node(arena, t1)
    n2 = Arena.get_node(arena, t2)

    case {n1, n2} do
      {{@tag_app, _, _, f1, a1}, {@tag_app, _, _, f2, a2}} ->
        case fast_unifiable_heads(arena, f1, f2, depth) do
          :same_rigid when depth > 0 ->
            if fast_unifiable?(arena, a1, a2, depth - 1), do: :same_rigid, else: :clash

          other ->
            other
        end

      {{@tag_app, _, _, f1, _}, {tag2, _, _, _, _}} ->
        if rigid_app_head?(arena, f1) and rigid_head_tag?(tag2), do: :clash, else: :flex

      {{tag1, _, _, _, _}, {@tag_app, _, _, f2, _}} ->
        if rigid_head_tag?(tag1) and rigid_app_head?(arena, f2), do: :clash, else: :flex

      {{tag1, _, _, _, _}, {tag2, _, _, _, _}} ->
        cond do
          not rigid_head_tag?(tag1) or not rigid_head_tag?(tag2) -> :flex
          t1 == t2 -> :same_rigid
          true -> :clash
        end
    end
  end

  defp rigid_app_head?(arena, term_id) do
    case Arena.get_node(arena, term_id) do
      {@tag_app, _, _, fun, _arg} -> rigid_app_head?(arena, fun)
      {tag, _, _, _, _} -> rigid_head_tag?(tag)
    end
  end

  defp rigid_head_tag?(tag), do: tag in [@tag_const, @tag_skolem]

  defp collect_neg_eqs(:none, _arena, []), do: []
  defp collect_neg_eqs(:none, _arena, [_] = acc), do: acc
  defp collect_neg_eqs(:none, _arena, acc), do: :lists.reverse(acc)

  defp collect_neg_eqs({{:neg, id} = lit, _, iter}, arena, acc) do
    acc =
      case Arena.get_node(arena, id) do
        {@tag_eq, _, _, _, _} -> [lit | acc]
        _ -> acc
      end

    collect_neg_eqs(:maps.next(iter), arena, acc)
  end

  defp collect_neg_eqs({_lit, _, iter}, arena, acc) do
    collect_neg_eqs(:maps.next(iter), arena, acc)
  end

  defp eq_resolve(%__MODULE__{} = st, clause_item, lhs, subst) do
    {st, parent_item, u_id} = apply_subst_if_needed(st, clause_item, subst, lhs)
    {arena, eq_uu} = Arena.mk_eq(st.arena, u_id, u_id)
    st = %{st | arena: arena}

    if MapSet.member?(parent_item.lits, {:neg, eq_uu}) do
      {st, refl_item} =
        add_aux_step(st, {:refl, st.next_step_id, u_id}, MapSet.new([{:pos, eq_uu}]), 0)

      resolvent = MapSet.delete(parent_item.lits, {:neg, eq_uu})

      {st, res_item} =
        add_step(
          st,
          {:resolve, st.next_step_id, refl_item.id, parent_item.id, {:pos, eq_uu}},
          resolvent,
          clause_item.depth + 1,
          parent_item.guards
        )

      if MapSet.size(resolvent) == 0 do
        handle_empty_clause(st, res_item)
      else
        case try_immediate_eq_resolution(st, res_item) do
          {:proved, _, _} = proved -> proved
          {:cont, st2, more} -> {:cont, st2, [res_item | more]}
        end
      end
    else
      {:cont, st, []}
    end
  end

  # 2. Factoring: unify two literals of the same polarity in `given`, one of them eligible
  defp try_factoring(%__MODULE__{} = state, clause_item) do
    eligible = item_eligible(state.arena, clause_item, state.ord_opts)
    indexed = Enum.with_index(clause_item.lits)

    pairs =
      for {{pol1, a1} = l1, idx1} <- indexed,
          {{pol2, a2} = l2, idx2} <- indexed,
          idx1 < idx2 and pol1 == pol2,
          MapSet.member?(eligible, l1) or MapSet.member?(eligible, l2),
          (orient = atoms_compat_orient(state, clause_item, a1, clause_item, a2)) != :none,
          do: {a1, a2, orient}

    {state, pairs} = flex_filter(state, pairs, fn {a1, a2, _} -> {a1, a2} end)

    each_inference(state, pairs, fn st, {a1, a2, orient} ->
      {st, substs} = atom_unifiers(st, a1, a2, orient)

      each_inference(st, Enum.filter(substs, &(map_size(&1) > 0)), fn st, subst ->
        {st, sub_item} = emit_subst_step(st, clause_item, subst, clause_item.depth + 1)

        case try_immediate_eq_resolution(st, sub_item) do
          {:proved, _, _} = proved ->
            proved

          {:cont, st2, eq_items} ->
            {:cont, st2, [sub_item | eq_items]}
        end
      end)
    end)
  end

  # 3. Higher-Order Predicate Reflexivity Instantiation (`P := ^ [Z]: (Z = u)`)
  defp try_ho_pred_instantiation(%__MODULE__{} = state, clause_item) do
    candidates =
      Enum.flat_map(clause_item.lits, fn
        {:neg, atom_id} ->
          case Arena.get_node(state.arena, atom_id) do
            {@tag_app, _, _, fun_id, arg_id} ->
              case Arena.get_node(state.arena, fun_id) do
                {@tag_fvar, _, f_ty, fvar_id, _} ->
                  case Arena.type_def(state.arena, f_ty) do
                    {:arrow, dom_ty, 0} ->
                      if Arena.occurs_fvar?(state.arena, arg_id, fvar_id) do
                        []
                      else
                        [{fvar_id, dom_ty, arg_id}]
                      end

                    _ ->
                      []
                  end

                _ ->
                  []
              end

            _ ->
              []
          end

        _ ->
          []
      end)

    each_inference(state, candidates, fn st, {fvar_id, dom_ty, arg_id} ->
      {arena, arg_s} = Arena.shift(st.arena, arg_id, 1, 0)
      {arena, z0} = Arena.mk_bvar(arena, 0, dom_ty)
      {arena, eq_z_arg} = Arena.mk_eq(arena, z0, arg_s)
      {arena, lam_id} = Arena.mk_lam(arena, dom_ty, eq_z_arg)
      st = %{st | arena: arena}

      {st, sub_item} =
        emit_subst_step(st, clause_item, %{fvar_id => lam_id}, clause_item.depth + 1)

      case try_immediate_eq_resolution(st, sub_item) do
        {:proved, _, _} = proved -> proved
        {:cont, st2, eq_items} -> {:cont, st2, eq_items ++ [sub_item]}
      end
    end)
  end

  # 4. Binary Resolution between `given` and the fingerprint-retrieved `active` partners
  defp try_binary_resolution(%__MODULE__{} = state, given) do
    {state, partners} = resolution_partners(state, given)

    partner_clauses =
      case partners do
        :all ->
          Enum.filter(state.active, &sos_partner?(state, given, &1))

        %MapSet{} ->
          if MapSet.size(partners) == 0 do
            []
          else
            partners
            |> MapSet.to_list()
            |> Enum.sort(:asc)
            |> Enum.reduce([], fn id, acc ->
              case Map.get(state.active_by_id, id) do
                nil -> acc
                c -> if sos_partner?(state, given, c), do: [c | acc], else: acc
              end
            end)
          end
      end

    each_inference(state, partner_clauses, &resolve_clause_pair(&1, given, &2))
  end

  defp resolve_clause_pair(%__MODULE__{} = state, c1, c2) do
    if exceeds?(MapSet.size(c1.lits) + MapSet.size(c2.lits) - 2, state.max_clause_lits) do
      {:cont, state, []}
    else
      # Fingerprints are invariant under renaming: compute pairs once using cached fps.
      pairs = resolvable_pairs(state, c1, c2)

      if pairs == [] do
        {:cont, state, []}
      else
        {state, lit_pairs} =
          if MapSet.disjoint?(c1.fvar_ids, c2.fvar_ids) do
            {state, pairs}
          else
            {state, c2_disjoint} = freshen_clause_item(state, c2)
            {state, resolvable_pairs(state, c1, c2_disjoint)}
          end

        {state, lit_pairs} =
          flex_filter(state, lit_pairs, fn {_, a1, _, a2, _} -> {a1, a2} end)

        resolve_lit_pairs(state, lit_pairs)
      end
    end
  end

  defp resolvable_pairs(%__MODULE__{} = state, c1, c2) do
    ur? =
      state.ur_resolution? and
        ((MapSet.size(c1.lits) == 1 and MapSet.size(c2.lits) == 2) or
           (MapSet.size(c1.lits) == 2 and MapSet.size(c2.lits) == 1))

    el1 = if ur?, do: c1.lits, else: item_eligible(state.arena, c1, state.ord_opts)
    el2 = if ur?, do: c2.lits, else: item_eligible(state.arena, c2, state.ord_opts)

    for {pol1, a1} <- el1,
        {pol2, a2} <- el2,
        pol1 != pol2,
        (orient = atoms_compat_orient(state, c1, a1, c2, a2)) != :none do
      if pol1 == :pos, do: {c1, a1, c2, a2, orient}, else: {c2, a2, c1, a1, orient}
    end
  end

  defp item_eligible(_arena, %{eligible: eligible}, _ord), do: eligible
  defp item_eligible(arena, item, ord), do: Ordering.eligible(arena, item.lits, ord)

  defp resolve_lit_pairs(%__MODULE__{} = state, lit_pairs) do
    each_inference(state, lit_pairs, fn st, {pos_c, pos_atom, neg_c, neg_atom, orient} ->
      can_delay? =
        st.higher_order and st.delayed_unification? and
          few_neg_eqs?(st.arena, pos_c.lits) and
          few_neg_eqs?(st.arena, neg_c.lits)

      if can_delay? do
        {st, substs, constraints} =
          atom_unifiers_with_constraints(st, pos_atom, neg_atom, orient, :delayed)

        with {:cont, st, items1} <-
               each_inference(st, substs, &resolve_with(&1, pos_c, pos_atom, neg_c, neg_atom, &2)),
             {:cont, st, items2} <-
               if(constraints == [],
                 do: {:cont, st, []},
                 else:
                   each_inference(st, constraints, fn st, {partial_subst, cpairs} ->
                     if exceeds?(
                          MapSet.size(pos_c.lits) + MapSet.size(neg_c.lits) - 2 + length(cpairs),
                          st.max_clause_lits
                        ) do
                       {:cont, st, []}
                     else
                       {st, pos_inst, pos_atom_inst} =
                         apply_subst_if_needed(st, pos_c, partial_subst, pos_atom)

                       {st, neg_inst, neg_atom_inst} =
                         apply_subst_if_needed(st, neg_c, partial_subst, neg_atom)

                       case resolve_with_constraints(
                              st,
                              {pos_inst, pos_atom_inst, neg_inst, neg_atom_inst, cpairs}
                            ) do
                         {:cont, st2, [_ | _] = items} ->
                           {:cont,
                            %{st2 | delayed_inferences: st2.delayed_inferences + length(items)},
                            items}

                         other ->
                           other
                       end
                     end
                   end)
               ) do
          {:cont, st, items2 ++ items1}
        end
      else
        {st, substs} = atom_unifiers(st, pos_atom, neg_atom, orient)
        each_inference(st, substs, &resolve_with(&1, pos_c, pos_atom, neg_c, neg_atom, &2))
      end
    end)
  end

  defp resolve_with(%__MODULE__{} = st, pos_c, pos_atom, neg_c, neg_atom, subst) do
    est_lits = MapSet.size(pos_c.lits) + MapSet.size(neg_c.lits) - 2

    if st.lazy_resolvents? and not st.avatar and not st.clause_features and st.guided == nil and
         st.passive.scorer == nil and est_lits >= st.lazy_min_lits and
         MapSet.size(pos_c.guards) == 0 and MapSet.size(neg_c.guards) == 0 do
      arena = st.arena
      w_pa = elem(Arena.term_weight_and_vars(arena, pos_atom), 0)
      w_na = elem(Arena.term_weight_and_vars(arena, neg_atom), 0)
      subst_w = subst_extra_weight(arena, subst)
      est_w = max(pos_c.weight + neg_c.weight - w_pa - w_na + subst_w, est_lits)

      est_fvars =
        max(MapSet.size(pos_c.fvar_ids) + MapSet.size(neg_c.fvar_ids) - map_size(subst), 0)

      depth = max(pos_c.depth, neg_c.depth) + 1

      {st, lazy_item} =
        make_lazy_item(
          st,
          {:resolve, pos_c, pos_atom, neg_c, neg_atom, subst},
          pos_c,
          neg_c,
          est_lits,
          est_w,
          est_fvars,
          depth
        )

      {:cont, st, [lazy_item]}
    else
      do_resolve_with(st, pos_c, pos_atom, neg_c, neg_atom, subst)
    end
  end

  defp do_resolve_with(%__MODULE__{} = st, pos_c, pos_atom, neg_c, neg_atom, subst) do
    pos_rel = relevant_subst(pos_c.fvar_ids, subst)
    neg_rel = relevant_subst(neg_c.fvar_ids, subst)

    {arena, pos_lits, pos_atom_inst} =
      cond do
        map_size(pos_rel) == 0 ->
          {st.arena, pos_c.lits, pos_atom}

        MapSet.size(pos_c.lits) == 1 ->
          {ar, pa_inst} = Arena.subst_fvar(st.arena, pos_atom, pos_rel)
          {ar, MapSet.new([{:pos, pa_inst}]), pa_inst}

        true ->
          {ar, pa_inst} = Arena.subst_fvar(st.arena, pos_atom, pos_rel)
          {ar, pl} = subst_clause_lits(ar, pos_c.lits, pos_rel, pos_atom, pa_inst)
          {ar, pl, pa_inst}
      end

    {arena, neg_lits} =
      cond do
        map_size(neg_rel) == 0 ->
          {arena, neg_c.lits}

        MapSet.size(neg_c.lits) == 1 ->
          {ar, na_inst} = Arena.subst_fvar(arena, neg_atom, neg_rel)
          {ar, MapSet.new([{:neg, na_inst}])}

        true ->
          Enum.reduce(neg_c.lits, {arena, MapSet.new()}, fn {pol, id}, {ar, acc} ->
            {ar, id2} = Arena.subst_fvar(ar, id, neg_rel)
            {ar, MapSet.put(acc, {pol, id2})}
          end)
      end

    case find_resolvable_atom(arena, pos_lits, neg_lits, pos_atom_inst) do
      {:ok, arena, resolve_atom, pos_lit, neg_lit} ->
        resolvent =
          cond do
            MapSet.size(pos_lits) == 1 ->
              MapSet.delete(neg_lits, neg_lit)

            MapSet.size(neg_lits) == 1 ->
              MapSet.delete(pos_lits, pos_lit)

            true ->
              MapSet.union(
                MapSet.delete(pos_lits, pos_lit),
                MapSet.delete(neg_lits, neg_lit)
              )
          end

        if MapSet.size(resolvent) > 0 and tautology_clause?(arena, resolvent) do
          {:cont, %{st | arena: arena}, []}
        else
          depth = max(pos_c.depth, neg_c.depth) + 1
          st = %{st | arena: arena}
          {st, pos_inst} = commit_aux_subst(st, pos_c, pos_rel, pos_lits)
          {st, neg_inst} = commit_aux_subst(st, neg_c, neg_rel, neg_lits)
          guards = MapSet.union(pos_inst.guards, neg_inst.guards)

          {st, res_item} =
            add_step(
              st,
              {:resolve, st.next_step_id, pos_inst.id, neg_inst.id, {:pos, resolve_atom}},
              resolvent,
              depth,
              guards
            )

          if MapSet.size(resolvent) == 0 do
            handle_empty_clause(st, res_item)
          else
            case try_immediate_eq_resolution(st, res_item) do
              {:proved, _, _} = proved ->
                proved

              {:cont, st2, eq_items} ->
                {:cont, st2, [res_item | eq_items]}
            end
          end
        end

      :error ->
        {:cont, %{st | arena: arena}, []}
    end
  end

  defp find_resolvable_atom(%Arena{} = arena, pos_lits, neg_lits, atom_id) do
    cond do
      MapSet.member?(pos_lits, {:pos, atom_id}) and MapSet.member?(neg_lits, {:neg, atom_id}) ->
        {:ok, arena, atom_id, {:pos, atom_id}, {:neg, atom_id}}

      true ->
        case Arena.get_node(arena, atom_id) do
          {@tag_eq, _, _, l, r} ->
            {arena, sym_id} = Arena.mk_eq(arena, r, l)

            cond do
              MapSet.member?(pos_lits, {:pos, atom_id}) and
                  MapSet.member?(neg_lits, {:neg, sym_id}) ->
                {:ok, arena, atom_id, {:pos, atom_id}, {:neg, sym_id}}

              MapSet.member?(pos_lits, {:pos, sym_id}) and
                  MapSet.member?(neg_lits, {:neg, atom_id}) ->
                {:ok, arena, sym_id, {:pos, sym_id}, {:neg, atom_id}}

              true ->
                :error
            end

          _ ->
            :error
        end
    end
  end

  # 5. KBO-Oriented Superposition / Paramodulation with fingerprint-retrieved partners
  defp try_superposition(%__MODULE__{} = state, given) do
    {state, into_active, from_active} = paramod_partners(state, given)

    partner_clauses =
      case {into_active, from_active} do
        {a, b} when a == :all or b == :all ->
          Enum.filter(state.active, &sos_partner?(state, given, &1))

        {%MapSet{} = into, %MapSet{} = from} ->
          all_ids = MapSet.union(into, from)

          if MapSet.size(all_ids) == 0 do
            []
          else
            all_ids
            |> MapSet.to_list()
            |> Enum.sort(:asc)
            |> Enum.reduce([], fn id, acc ->
              case Map.get(state.active_by_id, id) do
                nil -> acc
                c -> if sos_partner?(state, given, c), do: [c | acc], else: acc
              end
            end)
          end
      end

    each_inference(state, partner_clauses, fn st, active_c ->
      with {:cont, st, items1} <-
             maybe_paramod(st, partner?(into_active, active_c), given, active_c),
           {:cont, st, items2} <-
             maybe_paramod(st, partner?(from_active, active_c), active_c, given) do
        {:cont, st, items1 ++ items2}
      end
    end)
  end

  defp maybe_paramod(%__MODULE__{} = st, false, _eq_clause, _target_clause), do: {:cont, st, []}

  defp maybe_paramod(%__MODULE__{} = st, true, eq_clause, target_clause),
    do: paramod_directed(st, eq_clause, target_clause)

  defp paramod_directed(%__MODULE__{} = state, eq_clause, target_clause) do
    if MapSet.size(eq_clause.lits) > 2 or
         exceeds?(
           MapSet.size(eq_clause.lits) + MapSet.size(target_clause.lits) - 1,
           state.max_clause_lits
         ) do
      {:cont, state, []}
    else
      sides = item_paramod_sides(state, eq_clause)

      if sides == [] do
        {:cont, state, []}
      else
        {state, target_disjoint} = ensure_disjoint_fvars(state, eq_clause, target_clause)
        target_eligible = item_eligible(state.arena, target_disjoint, state.ord_opts)
        fp? = state.fingerprints?

        {state, target_subs_list} =
          case target_disjoint do
            %{subterms_by_atom: sub_map, skipped_flex_eligible: skipped} ->
              {cutoff(state, skipped),
               for(
                 {pol, target_atom} <- target_eligible,
                 do: {pol, target_atom, Map.fetch!(sub_map, target_atom)}
               )}

            _ ->
              {subs_list, skipped} =
                Enum.reduce(target_eligible, {[], 0}, fn {pol, target_atom}, {acc, sk} ->
                  {subs, s} =
                    atom_subterms_and_flex(
                      state.arena,
                      target_atom,
                      state.green_targets?,
                      state.paramod_flex?,
                      fp?
                    )

                  {[{pol, target_atom, subs} | acc], sk + s}
                end)

              {cutoff(state, skipped), subs_list}
          end

        candidates =
          for {eq_id, from_term, to_term, from_ty, from_fp} <- sides,
              {pol, target_atom, subs} <- target_subs_list,
              {subterm_id, sub_ty, sub_fp} <- subs,
              sub_ty == from_ty,
              not fp? or FingerprintIndex.compatible?(:unify, from_fp, sub_fp) do
            {eq_id, from_term, to_term, pol, target_atom, subterm_id}
          end

        can_delay? =
          state.higher_order and state.delayed_unification? and
            few_neg_eqs?(state.arena, eq_clause.lits) and
            few_neg_eqs?(state.arena, target_disjoint.lits)

        with {:cont, state, items} <-
               each_inference(state, candidates, fn st,
                                                    {_eq, from_term, _to, _pol, _ta, subterm_id} =
                                                      cand ->
                 if can_delay? do
                   {st, substs, constraints} =
                     unifiers_with_constraints(st, [{from_term, subterm_id}], :delayed)

                   with {:cont, st, items1} <-
                          each_inference(
                            st,
                            substs,
                            &paramod_with(&1, eq_clause, target_disjoint, cand, &2)
                          ),
                        {:cont, st, items2} <-
                          if(constraints == [],
                            do: {:cont, st, []},
                            else:
                              each_inference(
                                st,
                                constraints,
                                &paramod_with_constraints(
                                  &1,
                                  eq_clause,
                                  target_disjoint,
                                  cand,
                                  &2
                                )
                              )
                          ) do
                     {:cont, st, items2 ++ items1}
                   end
                 else
                   {st, substs} = unifiers(st, [{from_term, subterm_id}])

                   each_inference(
                     st,
                     substs,
                     &paramod_with(&1, eq_clause, target_disjoint, cand, &2)
                   )
                 end
               end),
             {:cont, state, fluid_items} <-
               fluid_sup(state, eq_clause, target_disjoint, sides, target_eligible) do
          {:cont, state, fluid_items ++ items}
        end
      end
    end
  end

  defp item_paramod_sides(_state, %{paramod_sides: sides}), do: sides

  defp item_paramod_sides(%__MODULE__{} = state, eq_clause) do
    eq_eligible = item_eligible(state.arena, eq_clause, state.ord_opts)
    paramod_sides(state, eq_clause, eq_eligible)
  end

  # FluidSup (`Calculus.Fluid`): rewrites inside applied free variables `Y us` by
  # binding `Y` so that the instance contains the rewritten side.
  defp fluid_sup(%__MODULE__{fluid_sup?: false} = state, _eq, _target, _sides, _el),
    do: {:cont, state, []}

  defp fluid_sup(%__MODULE__{} = state, eq_clause, target_disjoint, sides, target_eligible) do
    candidates =
      for {eq_id, from_term, to_term, _ty, _fp} <- sides,
          {pol, target_atom} <- target_eligible,
          subterm_id <- collect_subterms(state.arena, target_atom, MapSet.new()),
          Fluid.fluid?(state.arena, subterm_id) do
        {eq_id, from_term, to_term, pol, target_atom, subterm_id}
      end

    candidates
    |> Enum.take(state.fluid_max)
    |> then(
      &each_inference(state, &1, fn st, {_eq, from_term, _, _, _, subterm_id} = cand ->
        case Fluid.binding(st.arena, st.next_fvar_id, subterm_id, from_term) do
          {:ok, arena, next_fvar, subst} ->
            st = %{
              st
              | arena: arena,
                next_fvar_id: next_fvar,
                fluid_inferences: st.fluid_inferences + 1
            }

            paramod_with(st, eq_clause, target_disjoint, cand, subst)

          :error ->
            {:cont, st, []}
        end
      end)
    )
  end

  defp paramod_with(%__MODULE__{} = st, eq_clause, target_disjoint, cand, subst) do
    est_lits = MapSet.size(eq_clause.lits) + MapSet.size(target_disjoint.lits) - 1

    if st.lazy_resolvents? and not st.avatar and not st.clause_features and st.guided == nil and
         st.passive.scorer == nil and est_lits >= st.lazy_min_lits and
         MapSet.size(eq_clause.guards) == 0 and MapSet.size(target_disjoint.guards) == 0 do
      {eq_id, from_term, to_term, _pol, _target_atom, _subterm_id} = cand
      arena = st.arena
      w_eq = elem(Arena.term_weight_and_vars(arena, eq_id), 0)
      w_from = elem(Arena.term_weight_and_vars(arena, from_term), 0)
      w_to = elem(Arena.term_weight_and_vars(arena, to_term), 0)
      subst_w = subst_extra_weight(arena, subst)

      est_w =
        max(
          eq_clause.weight + target_disjoint.weight - w_eq + (w_to - w_from) + subst_w,
          est_lits
        )

      est_fvars =
        max(
          MapSet.size(eq_clause.fvar_ids) + MapSet.size(target_disjoint.fvar_ids) -
            map_size(subst),
          0
        )

      depth = max(eq_clause.depth, target_disjoint.depth) + 1

      {st, lazy_item} =
        make_lazy_item(
          st,
          {:paramod, eq_clause, target_disjoint, cand, subst},
          eq_clause,
          target_disjoint,
          est_lits,
          est_w,
          est_fvars,
          depth
        )

      {:cont, st, [lazy_item]}
    else
      do_paramod_with(st, eq_clause, target_disjoint, cand, subst)
    end
  end

  defp do_paramod_with(%__MODULE__{} = st, eq_clause, target_disjoint, cand, subst) do
    {eq_id, from_term, to_term, pol, target_atom, _subterm_id} = cand
    eq_rel = relevant_subst(eq_clause.fvar_ids, subst)

    {arena, from_inst, to_inst} =
      if map_size(eq_rel) == 0 do
        {st.arena, from_term, to_term}
      else
        {ar, fi} = Arena.subst_fvar(st.arena, from_term, eq_rel)
        {ar, ti} = Arena.subst_fvar(ar, to_term, eq_rel)
        {ar, fi, ti}
      end

    # Early ordering check #1 before instantiating the remaining literals or rewriting.
    if st.ord_opts.ordered and 1 not in st.no_ord_check and
         Ordering.compare_terms(arena, to_inst, from_inst, st.ord_opts) == :gt do
      {:cont, %{st | arena: arena}, []}
    else
      target_rel = relevant_subst(target_disjoint.fvar_ids, subst)

      {arena, target_atom_inst} =
        if map_size(target_rel) == 0,
          do: {arena, target_atom},
          else: Arena.subst_fvar(arena, target_atom, target_rel)

      {arena, rep_raw} = replace_subterm(arena, target_atom_inst, from_inst, to_inst)
      {arena, rewritten_atom} = Arena.beta_eta_norm(arena, rep_raw)

      if rewritten_atom == target_atom_inst do
        {:cont, %{st | arena: arena}, []}
      else
        {arena, eq_lits, eq_atom_inst} =
          if map_size(eq_rel) == 0 do
            {arena, eq_clause.lits, eq_id}
          else
            {ar, ea_inst} =
              cond do
                eq_id == from_term ->
                  {arena, from_inst}

                from_inst == from_term and to_inst == to_term ->
                  {arena, eq_id}

                true ->
                  {@tag_eq, _, _, lhs, _rhs} = Arena.get_node(arena, eq_id)

                  {l_i, r_i} =
                    if lhs == from_term, do: {from_inst, to_inst}, else: {to_inst, from_inst}

                  {ar2, l_n} = Arena.beta_eta_norm(arena, l_i)
                  {ar2, r_n} = Arena.beta_eta_norm(ar2, r_i)
                  Arena.mk_eq(ar2, l_n, r_n)
              end

            {ar, el} =
              if MapSet.size(eq_clause.lits) == 1 do
                {ar, MapSet.new([{:pos, ea_inst}])}
              else
                subst_clause_lits(ar, eq_clause.lits, eq_rel, eq_id, ea_inst)
              end

            {ar, el, ea_inst}
          end

        {arena, target_lits} =
          cond do
            map_size(target_rel) == 0 ->
              {arena, target_disjoint.lits}

            MapSet.size(target_disjoint.lits) == 1 ->
              {arena, MapSet.new([{pol, target_atom_inst}])}

            true ->
              subst_clause_lits(
                arena,
                target_disjoint.lits,
                target_rel,
                target_atom,
                target_atom_inst
              )
          end

        if MapSet.member?(eq_lits, {:pos, eq_atom_inst}) and
             MapSet.member?(target_lits, {pol, target_atom_inst}) and
             paramod_ordered_lits?(
               st,
               arena,
               eq_lits,
               eq_atom_inst,
               target_lits,
               {pol, target_atom_inst}
             ) do
          new_lits =
            cond do
              MapSet.size(eq_lits) == 1 and MapSet.size(target_lits) == 1 ->
                MapSet.new([{pol, rewritten_atom}])

              MapSet.size(eq_lits) == 1 ->
                target_lits
                |> MapSet.delete({pol, target_atom_inst})
                |> MapSet.put({pol, rewritten_atom})

              MapSet.size(target_lits) == 1 ->
                eq_lits
                |> MapSet.delete({:pos, eq_atom_inst})
                |> MapSet.put({pol, rewritten_atom})

              true ->
                MapSet.union(
                  MapSet.delete(eq_lits, {:pos, eq_atom_inst}),
                  MapSet.delete(target_lits, {pol, target_atom_inst})
                )
                |> MapSet.put({pol, rewritten_atom})
            end

          if (MapSet.size(new_lits) > 0 and tautology_clause?(arena, new_lits)) or
               exceeds?(MapSet.size(new_lits), st.max_clause_lits) do
            {:cont, %{st | arena: arena}, []}
          else
            depth = max(eq_clause.depth, target_disjoint.depth) + 1
            is_bool_eq = elem(Arena.get_node(arena, eq_atom_inst), 0) != @tag_eq
            st = %{st | arena: arena}
            {st, eq_inst} = commit_aux_subst(st, eq_clause, eq_rel, eq_lits)
            {st, target_inst} = commit_aux_subst(st, target_disjoint, target_rel, target_lits)

            {st, eq_parent_inst, eq_atom_for_paramod} =
              if is_bool_eq do
                {arena, true_const} = Arena.mk_const(st.arena, "$true", :o)
                {arena, eq} = Arena.mk_eq(arena, eq_atom_inst, true_const)
                step = {:cnf, st.next_step_id, eq_inst.id, {:pos, eq_atom_inst}, :lift_bool}

                {st, lifted} =
                  add_aux_step(
                    %{st | arena: arena},
                    step,
                    MapSet.new([{:pos, eq}]),
                    eq_clause.depth,
                    eq_inst.guards
                  )

                {st, lifted, eq}
              else
                {st, eq_inst, eq_atom_inst}
              end

            step =
              {:paramod, st.next_step_id, eq_parent_inst.id, target_inst.id, eq_atom_for_paramod,
               {pol, target_atom_inst}, {pol, rewritten_atom}}

            guards = MapSet.union(eq_parent_inst.guards, target_inst.guards)
            {st, para_item} = add_step(st, step, new_lits, depth, guards)
            {st, para_item} = eliminate_truth_literals(st, para_item)

            cond do
              MapSet.size(para_item.lits) == 0 ->
                handle_empty_clause(st, para_item)

              tautology_clause?(st.arena, para_item.lits) ->
                {:cont, st, []}

              true ->
                case try_immediate_eq_resolution(st, para_item) do
                  {:proved, _, _} = proved ->
                    proved

                  {:cont, st2, eq_items} ->
                    {:cont, st2, [para_item | eq_items]}
                end
            end
          end
        else
          {:cont, %{st | arena: arena}, []}
        end
      end
    end
  end

  defp paramod_with_constraints(
         %__MODULE__{} = st,
         eq_clause,
         target_disjoint,
         {eq_id, from_term, _to_term, pol, target_atom, subterm_id},
         {partial_subst, cpairs}
       ) do
    if exceeds?(
         MapSet.size(eq_clause.lits) + MapSet.size(target_disjoint.lits) - 1 + length(cpairs),
         st.max_clause_lits
       ) do
      {:cont, st, []}
    else
      eq_rel = relevant_subst(eq_clause.fvar_ids, partial_subst)
      target_rel = relevant_subst(target_disjoint.fvar_ids, partial_subst)

      {st, eq_inst, eq_atom_inst, from_inst} =
        if map_size(eq_rel) == 0 do
          {st, eq_clause, eq_id, from_term}
        else
          {ar, fi} = Arena.subst_fvar(st.arena, from_term, eq_rel)

          {ar, ea_inst} =
            if eq_id == from_term, do: {ar, fi}, else: Arena.subst_fvar(ar, eq_id, eq_rel)

          {ar, el} = subst_clause_lits(ar, eq_clause.lits, eq_rel, eq_id, ea_inst)
          {st, eq_i} = commit_aux_subst(%{st | arena: ar}, eq_clause, eq_rel, el)
          {st, eq_i, ea_inst, fi}
        end

      {st, target_inst, target_atom_inst, subterm_inst} =
        if map_size(target_rel) == 0 do
          {st, target_disjoint, target_atom, subterm_id}
        else
          {ar, ta_inst} = Arena.subst_fvar(st.arena, target_atom, target_rel)

          {ar, sub_inst} =
            if subterm_id == target_atom,
              do: {ar, ta_inst},
              else: Arena.subst_fvar(ar, subterm_id, target_rel)

          {ar, tl} = subst_clause_lits(ar, target_disjoint.lits, target_rel, target_atom, ta_inst)
          {st, tgt_i} = commit_aux_subst(%{st | arena: ar}, target_disjoint, target_rel, tl)
          {st, tgt_i, ta_inst, sub_inst}
        end

      if MapSet.member?(eq_inst.lits, {:pos, eq_atom_inst}) and
           MapSet.member?(target_inst.lits, {pol, target_atom_inst}) do
        eq_lifted =
          case Arena.get_node(st.arena, eq_atom_inst) do
            {@tag_eq, _, _, lhs, rhs} ->
              cond do
                lhs == from_inst -> {:ok, st, eq_inst, eq_atom_inst, :lhs}
                rhs == from_inst -> {:ok, st, eq_inst, eq_atom_inst, :rhs}
                true -> :error
              end

            _ ->
              {ar, true_const} = Arena.mk_const(st.arena, "$true", :o)
              {ar, lifted_eq} = Arena.mk_eq(ar, eq_atom_inst, true_const)
              step = {:cnf, st.next_step_id, eq_inst.id, {:pos, eq_atom_inst}, :lift_bool}

              {st, lifted} =
                add_aux_step(
                  %{st | arena: ar},
                  step,
                  MapSet.new([{:pos, lifted_eq}]),
                  eq_clause.depth,
                  eq_inst.guards
                )

              {:ok, st, lifted, lifted_eq, :lhs}
          end

        case eq_lifted do
          :error ->
            {:cont, st, []}

          {:ok, st, eq_inst, eq_atom_inst, side} ->
            depth = max(eq_clause.depth, target_disjoint.depth) + 1
            guards = MapSet.union(eq_inst.guards, target_inst.guards)

            {st, {eq_cur, eq_atom_cur}, {tgt_cur, tgt_atom_cur}, subterm_cur} =
              Enum.reduce(
                cpairs,
                {st, {eq_inst, eq_atom_inst}, {target_inst, target_atom_inst}, subterm_inst},
                fn {s0, t0}, {st, eq_pair, tgt_pair, sub_cur} ->
                  {s, t} =
                    if Terms.subterm?(st.arena, t0, s0) and not Terms.subterm?(st.arena, s0, t0),
                      do: {t0, s0},
                      else: {s0, t0}

                  {arena, eq} = Arena.mk_eq(st.arena, s, t)
                  {arena, eq_eq} = Arena.mk_eq(arena, eq, eq)
                  refl_step = {:refl, st.next_step_id, eq}

                  {st, refl} =
                    add_aux_step(%{st | arena: arena}, refl_step, MapSet.new([{:pos, eq_eq}]), 0)

                  taut_step = {:cnf, st.next_step_id, refl.id, {:pos, eq_eq}, {:bool_eq, :left}}

                  {st, taut} =
                    add_aux_step(st, taut_step, MapSet.new([{:neg, eq}, {:pos, eq}]), 0)

                  {st, eq_pair} =
                    rewrite_constraint_side(st, taut, eq, s, t, :pos, eq_pair, depth, guards)

                  {st, tgt_pair} =
                    rewrite_constraint_side(st, taut, eq, s, t, pol, tgt_pair, depth, guards)

                  {arena, sub_rep} = replace_subterm(st.arena, sub_cur, s, t)
                  {arena, sub_next} = Arena.beta_eta_norm(arena, sub_rep)
                  {%{st | arena: arena}, eq_pair, tgt_pair, sub_next}
                end
              )

            with true <- MapSet.member?(eq_cur.lits, {:pos, eq_atom_cur}),
                 true <- MapSet.member?(tgt_cur.lits, {pol, tgt_atom_cur}),
                 {@tag_eq, _, _, lhs_after, rhs_after} <- Arena.get_node(st.arena, eq_atom_cur),
                 {from_after, to_after} =
                   if(side == :lhs, do: {lhs_after, rhs_after}, else: {rhs_after, lhs_after}),
                 true <- from_after == subterm_cur do
              {arena, rep_raw} =
                replace_subterm(st.arena, tgt_atom_cur, from_after, to_after)

              {arena, rewritten_atom} = Arena.beta_eta_norm(arena, rep_raw)
              st = %{st | arena: arena}

              if rewritten_atom == tgt_atom_cur do
                {:cont, st, []}
              else
                new_lits =
                  MapSet.union(
                    MapSet.delete(eq_cur.lits, {:pos, eq_atom_cur}),
                    MapSet.delete(tgt_cur.lits, {pol, tgt_atom_cur})
                  )
                  |> MapSet.put({pol, rewritten_atom})

                if (MapSet.size(new_lits) > 0 and tautology_clause?(st.arena, new_lits)) or
                     exceeds?(MapSet.size(new_lits), st.max_clause_lits) do
                  {:cont, st, []}
                else
                  step =
                    {:paramod, st.next_step_id, eq_cur.id, tgt_cur.id, eq_atom_cur,
                     {pol, tgt_atom_cur}, {pol, rewritten_atom}}

                  {st, para_item} = add_step(st, step, new_lits, depth, guards)
                  {st, para_item} = eliminate_truth_literals(st, para_item)
                  st = %{st | delayed_inferences: st.delayed_inferences + 1}

                  cond do
                    MapSet.size(para_item.lits) == 0 ->
                      handle_empty_clause(st, para_item)

                    tautology_clause?(st.arena, para_item.lits) ->
                      {:cont, st, []}

                    true ->
                      {:cont, st, [para_item]}
                  end
                end
              end
            else
              _ -> {:cont, st, []}
            end
        end
      else
        {:cont, st, []}
      end
    end
  end

  # Leo-III's ordering restrictions after unification (`Control.scala` paramodulation):
  # (1) the instance of the rewritten side must not be smaller than its replacement
  # (checked early in `paramod_with/5`),
  # (2) a positive target literal and (3) the equation literal must stay maximal in
  # their instantiated clauses. Only with `:ordered`; `no_ord_check: [1, 2, 3]`
  # (Leo-III `--noOrdCheck1` ... `--noOrdCheck3`) skips single checks. The kernel
  # does not depend on them, they only prune the search.
  defp paramod_ordered_lits?(
         %__MODULE__{ord_opts: %{ordered: false}},
         _arena,
         _eq_lits,
         _eq_lit_atom,
         _target_lits,
         _lit
       ),
       do: true

  defp paramod_ordered_lits?(
         %__MODULE__{ord_opts: ord, no_ord_check: skip},
         arena,
         eq_lits,
         eq_lit_atom,
         target_lits,
         lit
       ) do
    (2 in skip or elem(lit, 0) == :neg or maximal_lit?(arena, target_lits, lit, ord)) and
      (3 in skip or maximal_lit?(arena, eq_lits, {:pos, eq_lit_atom}, ord))
  end

  defp maximal_lit?(arena, lits, lit, ord) do
    MapSet.size(lits) <= 1 or
      not Enum.any?(lits, &(Ordering.compare(arena, &1, lit, ord.term_ordering) == :gt))
  end

  # Oriented rewrite sides `{eq_atom, from, to, from_ty, from_fp}` of the eligible positive equations.
  defp paramod_sides(%__MODULE__{} = state, eq_clause, eligible) do
    arena = state.arena
    fp? = state.fingerprints?

    eq_sides =
      for {:pos, eq_id} = lit <- eq_clause.lits,
          MapSet.member?(eligible, lit),
          {@tag_eq, _, _, lhs, rhs} <- [Arena.get_node(arena, eq_id)],
          {from_term, to_term} <- orient_equation(state, lhs, rhs),
          not fvar_node?(arena, from_term) do
        fp = if fp?, do: FingerprintIndex.fingerprint(arena, from_term), else: nil
        {eq_id, from_term, to_term, Arena.type_of(arena, from_term), fp}
      end

    bool_sides =
      if state.higher_order and MapSet.size(eq_clause.lits) == 1 do
        case hd(MapSet.to_list(eq_clause.lits)) do
          {:pos, atom_id} = lit ->
            if MapSet.member?(eligible, lit) and
                 Arena.type_of(arena, atom_id) == Arena.ty_o() and
                 elem(Arena.get_node(arena, atom_id), 0) != @tag_eq and
                 not fvar_node?(arena, atom_id) do
              true_const = Arena.lookup_const(arena, "$true", :o)

              if true_const do
                fp = if fp?, do: FingerprintIndex.fingerprint(arena, atom_id), else: nil
                [{atom_id, atom_id, true_const, Arena.ty_o(), fp}]
              else
                []
              end
            else
              []
            end

          _ ->
            []
        end
      else
        []
      end

    eq_sides ++ bool_sides
  end

  defp orient_equation(%__MODULE__{} = state, lhs, rhs) do
    case Ordering.compare_terms(state.arena, lhs, rhs, state.ord_opts) do
      :gt -> [{lhs, rhs}]
      :lt -> [{rhs, lhs}]
      :eq -> []
      :inc -> [{lhs, rhs}, {rhs, lhs}]
    end
  end

  defp fvar_node?(%Arena{} = arena, term_id) do
    match?({@tag_fvar, _, _, _, _}, Arena.get_node(arena, term_id))
  end

  # Single-pass closed subterm collection + flex target counting + optional fingerprints.
  # With `green?: true` collects only green subterms (lambda-superposition): no partial
  # applications, nothing below a binder or inside the arguments of a variable head.
  defp replace_subterm(%Arena{native: ref} = arena, term_id, from_id, to_id)
       when not is_nil(ref) do
    {arena, Astraea.Native.nif_arena_replace_subterm(ref, term_id, from_id, to_id)}
  end

  defp replace_subterm(arena, term_id, from_id, to_id) do
    ProofChecker.replace_subterm(arena, term_id, from_id, to_id)
  end

  defp atom_subterms_and_flex(%Arena{native: ref}, atom_id, green?, paramod_flex?, fp?)
       when not is_nil(ref) do
    Astraea.Native.nif_arena_atom_subterms_and_flex(ref, atom_id, green?, paramod_flex?, fp?)
  end

  defp atom_subterms_and_flex(%Arena{} = arena, atom_id, false = _green?, paramod_flex?, fp?) do
    check_loose? = Arena.has_loose_bvar?(arena, atom_id, 0)

    {subs, skipped, _seen} =
      do_collect_subterms_and_flex(
        arena,
        atom_id,
        check_loose?,
        paramod_flex?,
        fp?,
        [],
        0,
        MapSet.new()
      )

    {subs, skipped}
  end

  defp atom_subterms_and_flex(%Arena{} = arena, atom_id, true = _green?, paramod_flex?, fp?) do
    check_loose? = Arena.has_loose_bvar?(arena, atom_id, 0)
    {green, _seen} = do_green_subterms(arena, atom_id, check_loose?, [], MapSet.new())

    subs =
      Enum.reduce(green, [], fn term_id, acc ->
        if paramod_flex? or not Terms.flex?(arena, term_id) do
          fp = if fp?, do: FingerprintIndex.fingerprint(arena, term_id), else: nil
          [{term_id, Arena.type_of(arena, term_id), fp} | acc]
        else
          acc
        end
      end)

    skipped =
      if paramod_flex? do
        0
      else
        arena
        |> collect_subterms(atom_id, MapSet.new())
        |> Enum.count(&Terms.flex?(arena, &1))
      end

    {subs, skipped}
  end

  defp do_collect_subterms_and_flex(
         arena,
         term_id,
         check_loose?,
         paramod_flex?,
         fp?,
         subs,
         skipped,
         seen
       ) do
    if MapSet.member?(seen, term_id) do
      {subs, skipped, seen}
    else
      seen = MapSet.put(seen, term_id)
      {tag, _flags, ty, left, right} = Arena.get_node(arena, term_id)
      loose? = check_loose? and Arena.has_loose_bvar?(arena, term_id, 0)

      {subs, skipped} =
        if tag not in [@tag_bvar, @tag_fvar] and not loose? do
          if paramod_flex? do
            fp = if fp?, do: FingerprintIndex.fingerprint(arena, term_id), else: nil
            {[{term_id, ty, fp} | subs], skipped}
          else
            if Terms.flex?(arena, term_id) do
              {subs, skipped + 1}
            else
              fp = if fp?, do: FingerprintIndex.fingerprint(arena, term_id), else: nil
              {[{term_id, ty, fp} | subs], skipped}
            end
          end
        else
          {subs, skipped}
        end

      case tag do
        @tag_not ->
          do_collect_subterms_and_flex(
            arena,
            left,
            loose?,
            paramod_flex?,
            fp?,
            subs,
            skipped,
            seen
          )

        t when t in [@tag_app, @tag_eq, @tag_or] ->
          {subs, skipped, seen} =
            do_collect_subterms_and_flex(
              arena,
              left,
              loose?,
              paramod_flex?,
              fp?,
              subs,
              skipped,
              seen
            )

          do_collect_subterms_and_flex(
            arena,
            right,
            loose?,
            paramod_flex?,
            fp?,
            subs,
            skipped,
            seen
          )

        @tag_lam ->
          do_collect_subterms_and_flex(
            arena,
            right,
            true,
            paramod_flex?,
            fp?,
            subs,
            skipped,
            seen
          )

        _ ->
          {subs, skipped, seen}
      end
    end
  end

  defp do_green_subterms(%Arena{} = arena, term_id, check_loose?, acc, seen) do
    if MapSet.member?(seen, term_id) do
      {acc, seen}
    else
      seen = MapSet.put(seen, term_id)
      loose? = check_loose? and Arena.has_loose_bvar?(arena, term_id, 0)

      acc =
        if Terms.fvar?(arena, term_id) or Terms.bvar?(arena, term_id) or loose?,
          do: acc,
          else: [term_id | acc]

      case Terms.view(arena, term_id) do
        {:rigid, _head, args} ->
          Enum.reduce(args, {acc, seen}, fn
            {arg, 0}, {a, s} -> do_green_subterms(arena, arg, loose?, a, s)
            _below_binder, pair -> pair
          end)

        _ ->
          {acc, seen}
      end
    end
  end

  defp collect_subterms(%Arena{} = arena, term_id, acc) do
    check_loose? = Arena.has_loose_bvar?(arena, term_id, 0)
    {acc, _seen} = do_collect_subterms(arena, term_id, check_loose?, acc, MapSet.new())
    acc
  end

  defp do_collect_subterms(%Arena{} = arena, term_id, check_loose?, acc, seen) do
    if MapSet.member?(seen, term_id) do
      {acc, seen}
    else
      seen = MapSet.put(seen, term_id)
      {tag, _flags, _ty, left, right} = Arena.get_node(arena, term_id)
      loose? = check_loose? and Arena.has_loose_bvar?(arena, term_id, 0)

      acc =
        if tag not in [@tag_bvar, @tag_fvar] and not loose? do
          MapSet.put(acc, term_id)
        else
          acc
        end

      case tag do
        @tag_not ->
          do_collect_subterms(arena, left, loose?, acc, seen)

        t when t in [@tag_app, @tag_eq, @tag_or] ->
          {acc, seen} = do_collect_subterms(arena, left, loose?, acc, seen)
          do_collect_subterms(arena, right, loose?, acc, seen)

        @tag_lam ->
          do_collect_subterms(arena, right, true, acc, seen)

        _ ->
          {acc, seen}
      end
    end
  end

  # 6. Primitive Substitution (Leo-III `PrimSubst`) on flexible literal heads
  defp try_prim_subst(%__MODULE__{} = state, given) do
    level = calculus_opt(state, :prim_subst, 1)

    cond do
      PrimSubst.head_vars(state.arena, given.lits) == [] ->
        {:cont, state, []}

      level == 0 or given.depth >= calculus_opt(state, :prim_subst_depth, 2) ->
        {:cont, cutoff(state), []}

      true ->
        {arena, next_fvar, substs} =
          PrimSubst.substitutions(state.arena, given.lits, state.next_fvar_id, level)

        state = %{state | arena: arena, next_fvar_id: next_fvar}

        substs =
          if calculus_opt(state, :prim_subst_filter, true) and state.unit_count > 0 do
            unit_items = DiscriminationTree.values(state.units)
            PrimSubst.filter_by_unit_examples(state.arena, substs, unit_items)
          else
            substs
          end

        each_inference(state, substs, fn st, subst ->
          {st, item} = emit_subst_step(st, given, subst, given.depth + 1)
          {:cont, st, [item]}
        end)
    end
  end

  # 7. Boolean and functional extensionality on the given clause (Leo-III `BoolExt`, `FuncExt`)
  defp try_extensionality(%__MODULE__{} = state, given) do
    opts = [bool_ext: true, func_ext: true]

    if calculus_opt(state, :ext_inferences, true) and
         not Cnf.atomic?(state.arena, given.lits, opts) do
      with {:cont, state, bool_dom_items} <- try_bool_domain_ext(state, given),
           {:cont, state, ext_items} <- clausify_item(state, given, opts) do
        {:cont, state, bool_dom_items ++ ext_items}
      end
    else
      {:cont, state, []}
    end
  end

  # For a negative equation `f != g` whose domain is `$o` (finite domain of size 2),
  # derive `C | (f @ $true != g @ $true) | (f @ $false != g @ $false)` via
  # `:cnf :ext` (introducing Skolem `sk : $o`), `BoolHoist` on `sk`, and `:resolve`
  # on `sk`, then expand Boolean equalities with `bool_ext: true` so ground
  # `$o > $o` pigeonhole/extensionality problems go straight to AVATAR CDCL.
  defp try_bool_domain_ext(%__MODULE__{} = state, given) do
    bool_dom_eqs =
      for {:neg, eq_id} = lit <- given.lits,
          match?({@tag_eq, _, _, _, _}, Arena.get_node(state.arena, eq_id)),
          {@tag_eq, _, _, l, _r} = Arena.get_node(state.arena, eq_id),
          Terms.arrow_domain(state.arena, Arena.type_of(state.arena, l)) == Arena.ty_o(),
          do: lit

    if bool_dom_eqs == [] or MapSet.size(given.lits) > 2 do
      {:cont, state, []}
    else
      each_inference(state, bool_dom_eqs, fn st, lit ->
        st = %{st | arena: Arena.sync_meta(st.arena)}

        case ProofChecker.expand_literal(st.arena, lit, :ext) do
          {:ok, arena, [{:neg, _fa_id} = fa_lit]} ->
            fa_lits = given.lits |> MapSet.delete(lit) |> MapSet.put(fa_lit)
            fa_step = {:cnf, st.next_step_id, given.id, lit, :ext}

            {st, fa_item} =
              add_aux_step(%{st | arena: arena}, fa_step, fa_lits, given.depth + 1, given.guards)

            st = %{st | arena: Arena.sync_meta(st.arena)}

            case ProofChecker.expand_literal(st.arena, fa_lit, :skolem) do
              {:ok, arena, [{:neg, ext_eq} = ext_lit]} ->
                case Arena.get_node(arena, ext_eq) do
                  {@tag_eq, _, _, ext_l, _ext_r} ->
                    {_fun, args} = Terms.spine(arena, ext_l)
                    sk = List.last(args)

                    if sk != nil and Arena.type_of(arena, sk) == Arena.ty_o() do
                      ext_lits = fa_item.lits |> MapSet.delete(fa_lit) |> MapSet.put(ext_lit)
                      ext_step = {:cnf, st.next_step_id, fa_item.id, fa_lit, :skolem}

                      {st, ext_item} =
                        add_aux_step(
                          %{st | arena: arena},
                          ext_step,
                          ext_lits,
                          given.depth + 1,
                          given.guards
                        )

                      {arena, sk_eq} = Arena.mk_eq(st.arena, sk, sk)

                      {st, refl} =
                        add_aux_step(
                          %{st | arena: arena},
                          {:refl, st.next_step_id, sk},
                          MapSet.new([{:pos, sk_eq}]),
                          0
                        )

                      taut_lits = MapSet.new([{:neg, sk}, {:pos, sk}])

                      {st, taut} =
                        add_aux_step(
                          st,
                          {:cnf, st.next_step_id, refl.id, {:pos, sk_eq}, {:bool_eq, :left}},
                          taut_lits,
                          0
                        )

                      {:cont, st, [item_false, item_true]} =
                        Enum.reduce(
                          [{:pos, "$true"}, {:neg, "$false"}],
                          {:cont, st, []},
                          fn {case_pol, truth}, {:cont, st, acc} ->
                            {arena, truth_const} = Arena.mk_const(st.arena, truth, :o)
                            {arena, case_eq} = Arena.mk_eq(arena, sk, truth_const)

                            lifted_lits =
                              taut.lits
                              |> MapSet.delete({case_pol, sk})
                              |> MapSet.put({:pos, case_eq})

                            lstep = {:cnf, st.next_step_id, taut.id, {case_pol, sk}, :lift_bool}

                            {st, lifted} =
                              add_aux_step(%{st | arena: arena}, lstep, lifted_lits, 0)

                            {arena, replaced} = replace_subterm(st.arena, ext_eq, sk, truth_const)
                            {arena, new_atom} = Arena.beta_eta_norm(arena, replaced)

                            lits =
                              ext_item.lits
                              |> MapSet.delete(ext_lit)
                              |> MapSet.put({:neg, new_atom})
                              |> MapSet.union(MapSet.delete(lifted.lits, {:pos, case_eq}))

                            pstep =
                              {:paramod, st.next_step_id, lifted.id, ext_item.id, case_eq,
                               ext_lit, {:neg, new_atom}}

                            {st, item} =
                              add_aux_step(
                                %{st | arena: arena},
                                pstep,
                                lits,
                                given.depth + 1,
                                given.guards
                              )

                            {:cont, st, [item | acc]}
                          end
                        )

                      if MapSet.member?(item_false.lits, {:pos, sk}) and
                           MapSet.member?(item_true.lits, {:neg, sk}) do
                        elim_lits =
                          MapSet.union(
                            MapSet.delete(item_false.lits, {:pos, sk}),
                            MapSet.delete(item_true.lits, {:neg, sk})
                          )

                        rstep =
                          {:resolve, st.next_step_id, item_false.id, item_true.id, {:pos, sk}}

                        {st, elim_item} =
                          add_step(st, rstep, elim_lits, given.depth + 1, given.guards)

                        clausify_item(st, elim_item, bool_ext: true)
                      else
                        {:cont, st, []}
                      end
                    else
                      {:cont, %{st | arena: arena}, []}
                    end

                  _ ->
                    {:cont, %{st | arena: arena}, []}
                end

              _ ->
                {:cont, st, []}
            end

          _ ->
            {:cont, st, []}
        end
      end)
    end
  end

  # 8. Hilbert choice instances for `$choice @ P` or user choice `F @ P` occurring in the given clause
  defp try_choice(%__MODULE__{} = state, given) do
    choice_heads = Map.keys(state.choice_axioms)

    targets =
      if calculus_opt(state, :choice, true),
        do:
          state.arena
          |> Choice.predicates(given.lits, choice_heads)
          |> Enum.reject(&MapSet.member?(state.choice_done, &1)),
        else: []

    with {:cont, state, items} <- each_inference(state, targets, &choice_instance(&1, given, &2)),
         {:cont, state, flex_items} <- try_choice_flex(state, given),
         {:cont, state, bin_items} <- try_choice_binary_flex(state, given),
         {:cont, state, func_items} <- try_choice_func_flex(state, given) do
      {:cont, state, items ++ flex_items ++ bin_items ++ func_items}
    end
  end

  defp choice_instance(st, given, {op, pred}) do
    st = %{st | choice_done: MapSet.put(st.choice_done, {op, pred})}

    case op do
      :builtin ->
        fvar = st.next_fvar_id
        st = %{st | next_fvar_id: fvar + 1, arena: Arena.sync_meta(st.arena)}

        case ProofChecker.choice_instance(st.arena, pred, fvar) do
          {:ok, arena, clause} ->
            {st, item} =
              add_step(
                %{st | arena: arena},
                {:choice, st.next_step_id, pred, fvar},
                clause,
                given.depth
              )

            {:cont, st, [item]}

          :error ->
            {:cont, st, []}
        end

      user_head ->
        case Map.fetch(st.choice_axioms, user_head) do
          {:ok, info} ->
            {arena, fresh_witness} = Arena.mk_fvar(st.arena, st.next_fvar_id, info.dom_ty)
            subst = %{info.pred_fvar_id => pred, info.witness_fvar_id => fresh_witness}
            st = %{st | arena: arena, next_fvar_id: st.next_fvar_id + 1}
            {st, item} = emit_subst_step(st, info.ax_item, subst, given.depth)
            {:cont, st, [item]}

          :error ->
            {:cont, st, []}
        end
    end
  end

  # Applied free variables of a choice type `(T > $o) > T` are instantiated with
  # `$choice` and every detected user choice function of that type, and the instance
  # is resolved with the choice instance of each of its negative `P @ (eps @ P)`
  # literals (E `choice_inst`). The bare instance would be subsumed by its parent.
  defp try_choice_flex(%__MODULE__{} = state, given) do
    targets =
      if calculus_opt(state, :choice, true) and calculus_opt(state, :choice_flex, true),
        do: Choice.flex_vars(state.arena, given.lits),
        else: []

    each_inference(state, targets, fn st, {var_id, ty} ->
      {arena, eps} = Arena.mk_const(st.arena, Choice.name(), ty)
      users = Enum.filter(Map.keys(st.choice_axioms), &(Arena.type_of(arena, &1) == ty))

      Enum.reduce(
        [{:builtin, eps} | Enum.map(users, &{&1, &1})],
        {:cont, %{st | arena: arena}, []},
        fn
          {op, op_term}, {:cont, st, acc} ->
            {st, inst} = emit_subst_step(st, given, %{var_id => op_term}, given.depth + 1)

            heads = if op == :builtin, do: [], else: [op]

            preds =
              for {^op, _} = target <- Choice.predicates(st.arena, inst.lits, heads),
                  do: target

            {st, items} = Enum.reduce(preds, {st, []}, &resolve_choice_instance(&2, inst, &1))
            {:cont, st, [inst | items] ++ acc}
        end
      )
    end)
  end

  defp try_choice_binary_flex(%__MODULE__{} = state, given) do
    targets =
      if calculus_opt(state, :choice, true) and calculus_opt(state, :choice_flex, true) and
           given.depth <= 2,
         do: Choice.binary_flex_vars(state.arena, given.lits),
         else: []

    each_inference(state, targets, fn st, {var_id, t1, t2, pos} ->
      positions =
        case pos do
          :both -> [:first, :second]
          other -> [other]
        end

      Enum.reduce(positions, {:cont, st, []}, fn p, {:cont, st, acc} ->
        {arena, witness} = Choice.binary_witness(st.arena, t1, t2, p)

        {st, inst} =
          emit_subst_step(%{st | arena: arena}, given, %{var_id => witness}, given.depth + 1)

        {:cont, st, [inst | acc]}
      end)
    end)
  end

  defp try_choice_func_flex(%__MODULE__{} = state, given) do
    {arena, targets} =
      if calculus_opt(state, :choice, true) and calculus_opt(state, :choice_flex, true) and
           given.depth <= 2 do
        Choice.skolem_func_witnesses(state.arena, given.lits)
      else
        {state.arena, []}
      end

    each_inference(%{state | arena: arena}, targets, fn st, {var_id, witness} ->
      {st, inst} = emit_subst_step(st, given, %{var_id => witness}, given.depth + 1)

      preds =
        for {:builtin, _} = target <- Choice.predicates(st.arena, inst.lits, []),
            do: target

      {st, items} = Enum.reduce(preds, {st, []}, &resolve_choice_instance(&2, inst, &1))
      {:cont, st, [inst | items]}
    end)
  end

  defp resolve_choice_instance({st, acc}, inst, target) do
    with {:cont, st, [choice_item]} <- choice_instance(st, inst, target),
         [{:pos, atom}] <- Enum.filter(choice_item.lits, &match?({:pos, _}, &1)),
         {:ok, arena, atom, pos_lit, neg_lit} <-
           find_resolvable_atom(st.arena, choice_item.lits, inst.lits, atom) do
      lits =
        MapSet.union(MapSet.delete(choice_item.lits, pos_lit), MapSet.delete(inst.lits, neg_lit))

      {st, item} =
        add_step(
          %{st | arena: arena},
          {:resolve, st.next_step_id, choice_item.id, inst.id, {:pos, atom}},
          lits,
          inst.depth,
          MapSet.union(choice_item.guards, inst.guards)
        )

      {st, [item, choice_item | acc]}
    else
      {:cont, st, items} -> {st, items ++ acc}
      _ -> {st, acc}
    end
  end

  @max_disagreements 2

  # Resolution up to extensionality (`Calculus.Disagreement`): `C | p(s)` and
  # `D | ~p(t)` yield `C | D | s != t`, via `:paramod` with the tautology
  # `~(s = t) | s = t` and `:resolve`.
  defp try_constraint_resolution(%__MODULE__{higher_order: false} = state, _given),
    do: {:cont, state, []}

  defp try_constraint_resolution(%__MODULE__{constraint_resolution?: false} = state, _given),
    do: {:cont, state, []}

  defp try_constraint_resolution(%__MODULE__{} = state, given) do
    given_eligible = item_eligible(state.arena, given, state.ord_opts)

    given_el_heads =
      for {pol, a} <- given_eligible,
          (key = HeadIndex.head(state.arena, a)) != :flex,
          do: {pol, a, key}

    if given_el_heads == [] do
      {:cont, state, []}
    else
      partner_ids =
        Enum.reduce(given_el_heads, MapSet.new(), fn {pol, _a, key}, acc ->
          case Map.get(state.active_by_head, {opposite(pol), key}) do
            nil -> acc
            ids -> MapSet.union(acc, ids)
          end
        end)

      if MapSet.size(partner_ids) == 0 do
        {:cont, state, []}
      else
        partners =
          partner_ids
          |> MapSet.to_list()
          |> Enum.sort(:asc)
          |> Enum.reduce([], fn id, acc ->
            case Map.get(state.active_by_id, id) do
              nil -> acc
              c -> if sos_partner?(state, given, c), do: [c | acc], else: acc
            end
          end)

        flex_opt = [flex: state.constraint_flex?]

        each_inference(state, partners, fn st, partner ->
          {st, partner_d} = ensure_disjoint_fvars(st, given, partner)
          partner_eligible = item_eligible(st.arena, partner_d, st.ord_opts)

          targets =
            for {pol1, a1, h1} <- given_el_heads,
                {pol2, a2} <- partner_eligible,
                pol1 != pol2,
                HeadIndex.head(st.arena, a2) == h1,
                {pos_c, pos_atom, neg_c, neg_atom} =
                  if(pol1 == :pos,
                    do: {given, a1, partner_d, a2},
                    else: {partner_d, a2, given, a1}
                  ),
                {:ok, pairs} <- [
                  Disagreement.pairs(st.arena, pos_atom, neg_atom, @max_disagreements, flex_opt)
                ],
                do: {pos_c, pos_atom, neg_c, neg_atom, pairs}

          each_inference(st, targets, &resolve_with_constraints/2)
        end)
      end
    end
  end

  # Every pair `{s, t}` rewrites `s` to `t` in both atoms (a `:paramod` with the
  # tautology `~(s = t) | s = t` on each side it occurs in), so that crossed pairs
  # such as `{a, b}`, `{b, a}` also meet; the atoms are resolved if they end up equal.
  defp resolve_with_constraints(st, {pos_c, pos_atom, neg_c, neg_atom, pairs}) do
    depth = max(pos_c.depth, neg_c.depth) + 1
    guards = MapSet.union(pos_c.guards, neg_c.guards)

    {st, pos, neg} =
      Enum.reduce_while(pairs, {st, {pos_c, pos_atom}, {neg_c, neg_atom}}, fn {s0, t0},
                                                                              {st, {_, pa} = pos,
                                                                               {_, na} = neg} ->
        if pa == na do
          {:halt, {st, pos, neg}}
        else
          {s, t} =
            if Terms.subterm?(st.arena, t0, s0) and not Terms.subterm?(st.arena, s0, t0),
              do: {t0, s0},
              else: {s0, t0}

          {arena, eq} = Arena.mk_eq(st.arena, s, t)
          {arena, eq_eq} = Arena.mk_eq(arena, eq, eq)
          refl_step = {:refl, st.next_step_id, eq}

          {st, refl} =
            add_aux_step(%{st | arena: arena}, refl_step, MapSet.new([{:pos, eq_eq}]), 0)

          taut_step = {:cnf, st.next_step_id, refl.id, {:pos, eq_eq}, {:bool_eq, :left}}
          {st, taut} = add_aux_step(st, taut_step, MapSet.new([{:neg, eq}, {:pos, eq}]), 0)

          {st, pos} = rewrite_constraint_side(st, taut, eq, s, t, :pos, pos, depth, guards)
          {st, neg} = rewrite_constraint_side(st, taut, eq, s, t, :neg, neg, depth, guards)
          {:cont, {st, pos, neg}}
        end
      end)

    {cur, atom} = pos
    {neg_cur, neg_final} = neg

    case find_resolvable_atom(st.arena, cur.lits, neg_cur.lits, atom) do
      {:ok, arena, resolve_atom, pos_lit, neg_lit} when neg_lit == {:neg, neg_final} ->
        st = %{st | arena: arena}

        resolvent =
          MapSet.union(
            MapSet.delete(cur.lits, pos_lit),
            MapSet.delete(neg_cur.lits, neg_lit)
          )

        if MapSet.size(resolvent) > 0 and tautology_clause?(st.arena, resolvent) do
          {:cont, st, []}
        else
          step = {:resolve, st.next_step_id, cur.id, neg_cur.id, {:pos, resolve_atom}}
          {st, item} = add_step(st, step, resolvent, depth, guards)
          {:cont, st, [item]}
        end

      _ ->
        {:cont, st, []}
    end
  end

  defp rewrite_constraint_side(st, taut, eq, s, t, pol, {clause, atom}, depth, guards) do
    {arena, replaced} = replace_subterm(st.arena, atom, s, t)
    {arena, new_atom} = Arena.beta_eta_norm(arena, replaced)
    st = %{st | arena: arena}

    if new_atom == atom do
      {st, {clause, atom}}
    else
      lits =
        clause.lits
        |> MapSet.delete({pol, atom})
        |> MapSet.put({pol, new_atom})
        |> MapSet.put({:neg, eq})

      step = {:paramod, st.next_step_id, taut.id, clause.id, eq, {pol, atom}, {pol, new_atom}}
      {st, next} = add_aux_step(st, step, lits, depth, guards)
      {st, {next, new_atom}}
    end
  end

  @max_decompose_pairs 3

  # Leo-III `detUniInferences` (Decomp): a negative literal `f(a1..an) != f(b1..bn)`
  # with a rigid head `f` also yields `C | a1 != b1 | ... | an != bn`, besides the
  # clause itself (COM024^5 needs `sk1 A != A` from `cTM (sk1 A) != cTM A`). Each
  # differing pair `{ai, bi}` is a `:paramod` with the tautology `~(ai = bi) | ai = bi`
  # that rewrites `ai` to `bi`; the trivial literal `~(u = u)` left at the end is
  # resolved with `:refl`.
  defp try_decompose_negative(%__MODULE__{} = state, given) do
    targets =
      if state.higher_order and calculus_opt(state, :decompose_negative, true) do
        for {:neg, atom} = lit <- given.lits,
            {:ok, pairs} <- [decomposition(state.arena, atom)],
            do: {lit, pairs}
      else
        []
      end

    each_inference(state, targets, fn st, {{:neg, atom}, pairs} ->
      depth = given.depth + 1

      {st, {cur, atom}} =
        Enum.reduce(pairs, {st, {given, atom}}, fn {s, t}, {st, cur} ->
          {arena, eq} = Arena.mk_eq(st.arena, s, t)
          {arena, eq_eq} = Arena.mk_eq(arena, eq, eq)
          refl_step = {:refl, st.next_step_id, eq}

          {st, refl} =
            add_aux_step(%{st | arena: arena}, refl_step, MapSet.new([{:pos, eq_eq}]), 0)

          taut_step = {:cnf, st.next_step_id, refl.id, {:pos, eq_eq}, {:bool_eq, :left}}
          {st, taut} = add_aux_step(st, taut_step, MapSet.new([{:neg, eq}, {:pos, eq}]), 0)
          rewrite_constraint_side(st, taut, eq, s, t, :neg, cur, depth, given.guards)
        end)

      {@tag_eq, _, _, l, r} = Arena.get_node(st.arena, atom)

      if l == r and MapSet.member?(cur.lits, {:neg, atom}) do
        {st, refl} = add_aux_step(st, {:refl, st.next_step_id, l}, MapSet.new([{:pos, atom}]), 0)
        lits = MapSet.delete(cur.lits, {:neg, atom})
        step = {:resolve, st.next_step_id, refl.id, cur.id, {:pos, atom}}
        {st, item} = add_step(st, step, lits, depth, given.guards)
        if MapSet.size(lits) == 0, do: handle_empty_clause(st, item), else: {:cont, st, [item]}
      else
        {:cont, st, []}
      end
    end)
  end

  # The differing argument pairs of an equation between two applications of the
  # same symbol (closed sides, so no loose bound variables).
  defp decomposition(arena, atom) do
    with {@tag_eq, _, _, l, r} <- Arena.get_node(arena, atom),
         true <- l != r,
         {:rigid, {:sym, h}, largs} <- Terms.view(arena, l),
         {:rigid, {:sym, ^h}, rargs} <- Terms.view(arena, r),
         true <- Terms.symbol?(arena, h) and length(largs) == length(rargs),
         pairs = differing_args(arena, largs, rargs),
         true <- pairs != [] and length(pairs) <= @max_decompose_pairs do
      {:ok, pairs}
    else
      _ -> :error
    end
  end

  # Rewriting `a` to `b` everywhere must not reach into `b`.
  defp differing_args(arena, largs, rargs) do
    for {{a, 0}, {b, 0}} <- Enum.zip(largs, rargs), a != b do
      if Terms.subterm?(arena, b, a), do: {b, a}, else: {a, b}
    end
  end

  # Boolean hoisting (`Calculus.BoolHoist`): `C | L[phi]` yields `C | L[$true] | ~phi`
  # and `C | L[$false] | phi`, each a `:paramod` with a lifted instance of the
  # tautology `~phi | phi`.
  defp try_bool_hoist(%__MODULE__{} = state, given) do
    targets =
      if state.higher_order and calculus_opt(state, :bool_hoist, true),
        do: BoolHoist.candidates(state.arena, given.lits),
        else: []

    each_inference(state, targets, fn st, {{pol, atom} = lit, phi} ->
      {arena, phi_eq} = Arena.mk_eq(st.arena, phi, phi)

      {st, refl} =
        add_aux_step(
          %{st | arena: arena},
          {:refl, st.next_step_id, phi},
          MapSet.new([{:pos, phi_eq}]),
          0
        )

      taut = MapSet.new([{:neg, phi}, {:pos, phi}])

      {st, taut} =
        add_aux_step(
          st,
          {:cnf, st.next_step_id, refl.id, {:pos, phi_eq}, {:bool_eq, :left}},
          taut,
          0
        )

      {:cont, st, [item_false, item_true]} =
        Enum.reduce([{:pos, "$true"}, {:neg, "$false"}], {:cont, st, []}, fn {case_pol, truth},
                                                                             {:cont, st, acc} ->
          {arena, truth_const} = Arena.mk_const(st.arena, truth, :o)
          {arena, case_eq} = Arena.mk_eq(arena, phi, truth_const)
          lifted_lits = taut.lits |> MapSet.delete({case_pol, phi}) |> MapSet.put({:pos, case_eq})
          step = {:cnf, st.next_step_id, taut.id, {case_pol, phi}, :lift_bool}
          {st, lifted} = add_aux_step(%{st | arena: arena}, step, lifted_lits, 0)

          {arena, replaced} = replace_subterm(st.arena, atom, phi, truth_const)
          {arena, new_atom} = Arena.beta_eta_norm(arena, replaced)

          lits =
            given.lits
            |> MapSet.delete(lit)
            |> MapSet.put({pol, new_atom})
            |> MapSet.union(MapSet.delete(lifted.lits, {:pos, case_eq}))

          step = {:paramod, st.next_step_id, lifted.id, given.id, case_eq, lit, {pol, new_atom}}
          {st, item} = add_step(%{st | arena: arena}, step, lits, given.depth + 1, given.guards)
          {:cont, st, [item | acc]}
        end)

      # When `phi` is a ground Boolean constant/Skolem in a unit clause (e.g. from `$o > T`
      # functional extensionality `a @ sk != b @ sk`), resolving `item_false` (carrying `+phi`)
      # and `item_true` (carrying `-phi`) eliminates `phi` directly into `L[$true] | L[$false]`,
      # allowing unguarded BoolExt + AVATAR CDCL refutation without splitting on `phi`.
      if MapSet.size(given.lits) == 1 and MapSet.size(given.guards) == 0 and
           MapSet.member?(item_false.lits, {:pos, phi}) and
           MapSet.member?(item_true.lits, {:neg, phi}) do
        elim_lits =
          MapSet.union(
            MapSet.delete(item_false.lits, {:pos, phi}),
            MapSet.delete(item_true.lits, {:neg, phi})
          )

        step = {:resolve, st.next_step_id, item_false.id, item_true.id, {:pos, phi}}
        {st, elim_item} = add_step(st, step, elim_lits, given.depth + 1, given.guards)

        case clausify_item(st, elim_item, bool_ext: true) do
          {:proved, _, _} = proved ->
            proved

          {:cont, st2, expanded} ->
            {:cont, st2, expanded ++ [item_false, item_true]}
        end
      else
        {:cont, st, [item_false, item_true]}
      end
    end)
  end

  # 9. Function synthesis via choice (`Calculus.FuncSpec`)
  defp try_func_spec(%__MODULE__{} = state, given) do
    if calculus_opt(state, :funcspec, false) do
      choice_heads = Map.keys(state.choice_axioms)
      {arena, candidates} = FuncSpec.candidates(state.arena, given, choice_heads)
      state = %{state | arena: arena}

      each_inference(state, candidates, fn st, {var_id, synthesized_term} ->
        {st, item} = emit_subst_step(st, given, %{var_id => synthesized_term}, given.depth + 1)
        {:cont, st, [item]}
      end)
    else
      {:cont, state, []}
    end
  end

  # 11. Higher-Order Superposition: Argument Congruence (`Calculus.ArgCong`)
  defp try_arg_cong(%__MODULE__{} = state, given) do
    if state.higher_order and given.depth <= calculus_opt(state, :arg_cong_depth, 2) do
      candidates = ArgCong.candidates(state.arena, given)

      each_inference(state, candidates, fn st, {eq_id, lhs, rhs, dom_ty} ->
        next_fvar = st.next_fvar_id
        {arena, x_var} = Arena.mk_fvar(st.arena, next_fvar, dom_ty)
        {arena, fa} = Arena.mk_app(arena, lhs, x_var)
        {arena, ga} = Arena.mk_app(arena, rhs, x_var)
        {arena, fa_norm} = Arena.beta_eta_norm(arena, fa)
        {arena, ga_norm} = Arena.beta_eta_norm(arena, ga)
        {arena, new_eq} = Arena.mk_eq(arena, fa_norm, ga_norm)

        new_lits =
          given.lits
          |> MapSet.delete({:pos, eq_id})
          |> MapSet.put({:pos, new_eq})

        st = %{st | arena: arena, next_fvar_id: next_fvar + 1}
        step = {:cong, st.next_step_id, given.id, eq_id, x_var}
        {st, item} = add_step(st, step, new_lits, given.depth + 1, given.guards)
        {:cont, st, [item]}
      end)
    else
      {:cont, state, []}
    end
  end

  # 12. Higher-Order Superposition: Equality Factoring (`Calculus.EqFact`)
  defp try_eq_fact(%__MODULE__{} = state, given) do
    if MapSet.size(given.lits) >= 2 and given.depth <= calculus_opt(state, :eq_fact_depth, 3) do
      pairs = EqFact.candidate_pairs(state.arena, given)

      each_inference(state, pairs, fn st, {eq1_id, eq2_id, side1, side2, _rem1, _rem2} ->
        {st, substs} = unifiers(st, [{side1, side2}])

        each_inference(st, substs, fn s, subst ->
          {s, sub_item, {eq1_sub, eq2_sub}} =
            apply_subst_to_pair(s, given, subst, eq1_id, eq2_id)

          if eq1_sub != eq2_sub and MapSet.member?(sub_item.lits, {:pos, eq1_sub}) and
               MapSet.member?(sub_item.lits, {:pos, eq2_sub}) do
            {@tag_eq, _, _, l1, r1} = Arena.get_node(s.arena, eq1_sub)
            {@tag_eq, _, _, l2, r2} = Arena.get_node(s.arena, eq2_sub)

            case ProofChecker.match_eq_sides(l1, r1, l2, r2) do
              {_common, rem_a, rem_b} ->
                {arena, neg_eq} = Arena.mk_eq(s.arena, rem_a, rem_b)
                s = %{s | arena: arena}

                new_lits =
                  sub_item.lits
                  |> MapSet.delete({:pos, eq1_sub})
                  |> MapSet.put({:neg, neg_eq})

                step = {:eq_fact, s.next_step_id, sub_item.id, eq1_sub, eq2_sub}
                {s, fact_item} = add_step(s, step, new_lits, sub_item.depth + 1, sub_item.guards)

                case try_immediate_eq_resolution(s, fact_item) do
                  {:proved, _, _} = proved ->
                    proved

                  {:cont, s2, eq_items} ->
                    {:cont, s2, [fact_item | eq_items]}
                end

              nil ->
                {:cont, s, []}
            end
          else
            {:cont, s, []}
          end
        end)
      end)
    else
      {:cont, state, []}
    end
  end

  defp apply_subst_to_pair(%__MODULE__{} = state, clause_item, subst, term1, term2) do
    rel = relevant_subst(clause_item.fvar_ids, subst)

    if map_size(rel) == 0 do
      {state, clause_item, {term1, term2}}
    else
      {arena, t1_inst} = Arena.subst_fvar(state.arena, term1, rel)

      {arena, t2_inst} =
        if term2 == term1, do: {arena, t1_inst}, else: Arena.subst_fvar(arena, term2, rel)

      {arena, new_lits} =
        Enum.reduce(clause_item.lits, {arena, MapSet.new()}, fn {pol, id}, {ar, acc} ->
          cond do
            id == term1 ->
              {ar, MapSet.put(acc, {pol, t1_inst})}

            id == term2 ->
              {ar, MapSet.put(acc, {pol, t2_inst})}

            true ->
              {ar, id2} = Arena.subst_fvar(ar, id, rel)
              {ar, MapSet.put(acc, {pol, id2})}
          end
        end)

      {state, sub_item} = commit_aux_subst(%{state | arena: arena}, clause_item, rel, new_lits)
      {state, sub_item, {t1_inst, t2_inst}}
    end
  end

  # 10. Quantifier instantiation with canonical terms (`Calculus.SpecialInstances`)
  defp try_special_instances(%__MODULE__{} = state, given) do
    spec? = level_on?(calculus_opt(state, :special_instances, false))
    pre? = level_on?(calculus_opt(state, :instantiate, false))
    max_depth = if spec?, do: calculus_opt(state, :instantiate_max_depth, 2), else: 0

    if (spec? or pre?) and given.depth <= max_depth and MapSet.size(given.fvar_ids) > 0 do
      choice_heads = Map.keys(state.choice_axioms)
      given_with_fvars = Map.put(given, :fvars, clause_fvars(state.arena, given.lits))

      {arena, candidates} =
        SpecialInstances.candidates(state.arena, given_with_fvars, choice_heads)

      state = %{state | arena: arena}

      each_inference(state, candidates, fn st, {var_id, terms} ->
        Enum.reduce_while(terms, {:cont, st, []}, fn term, {:cont, s, acc} ->
          {s, item} = emit_subst_step(s, given, %{var_id => term}, given.depth + 1)
          {:cont, {:cont, s, [item | acc]}}
        end)
      end)
    else
      {:cont, state, []}
    end
  end

  # Leo-III instance levels are bit sets (`Enumeration.REPLACE_*`); `-1` is
  # `REPLACE_ALL`, `0` is `NO_REPLACE`.
  defp level_on?(level), do: level == true or (is_integer(level) and level != 0)

  # 11. Domain constraint instances (Leo-III `instanciateDomain`, `Calculus.DomainConstraint`)
  defp try_domain_instances(%__MODULE__{domains: domains} = state, _given)
       when map_size(domains) == 0,
       do: {:cont, state, []}

  defp try_domain_instances(%__MODULE__{} = state, given) do
    if MapSet.size(given.fvar_ids) == 0 do
      {:cont, state, []}
    else
      substs =
        DomainConstraint.substitutions(
          clause_fvars(state.arena, given.lits),
          state.domains,
          calculus_opt(state, :dom_constr, 0)
        )

      each_inference(state, substs, fn st, subst ->
        {st, item} = emit_subst_step(st, given, subst, given.depth + 1)
        {:cont, %{st | domain_instances: st.domain_instances + 1}, [item]}
      end)
    end
  end

  defp detect_domain_constraint(%__MODULE__{} = state, item) do
    with true <- calculus_opt(state, :dom_constr, 0) != 0,
         {:ok, ty, terms} <- DomainConstraint.detect(state.arena, item.lits) do
      %{state | domains: DomainConstraint.add(state.domains, ty, terms)}
    else
      _ -> state
    end
  end

  # Inverse-function lemmas (`Calculus.Injectivity`) and the AC left-commutativity
  # lemma (`Calculus.AC`) of the input clauses.
  defp preprocessing_lemmas(%__MODULE__{} = state, items) do
    {state, inverses} =
      if calculus_opt(state, :injectivity, false) do
        items
        |> Enum.flat_map(fn item ->
          case Injectivity.detect(state.arena, item.lits) do
            {:ok, info} -> [{item, info}]
            :none -> []
          end
        end)
        |> Enum.uniq_by(fn {_item, info} -> {info.head, info.index} end)
        |> Enum.reduce({state, []}, fn {item, info}, {st, acc} ->
          case inverse_lemma(st, item, info) do
            {:ok, st, lemma} -> {add_inverse(st, info), [lemma | acc]}
            :error -> {st, acc}
          end
        end)
      else
        {state, []}
      end

    {state, ac_lemmas} =
      if calculus_opt(state, :ac_simp, false), do: ac_lemmas(state, items), else: {state, []}

    {state, Enum.reverse(inverses) ++ ac_lemmas}
  end

  defp add_inverse(%__MODULE__{} = state, info) do
    {arena, inv} = Injectivity.inverse_term(state.arena, info)
    ty = Arena.type_of(arena, inv)
    %{state | arena: arena, inverses: Map.update(state.inverses, ty, [inv], &[inv | &1])}
  end

  # The inverse functions stand in for Leo-III's Skolem `G`: variables of their type
  # in shallow clauses are also instantiated with them.
  defp try_inverse_instances(%__MODULE__{inverses: inverses} = state, _given)
       when map_size(inverses) == 0,
       do: {:cont, state, []}

  defp try_inverse_instances(%__MODULE__{} = state, given) do
    substs =
      if given.depth <= 2 and MapSet.size(given.fvar_ids) > 0,
        do:
          for(
            {var, ty} <- clause_fvars(state.arena, given.lits),
            inv <- Map.get(state.inverses, ty, []),
            do: %{var => inv}
          ),
        else: []

    each_inference(state, substs, fn st, subst ->
      {st, item} = emit_subst_step(st, given, subst, given.depth + 1)
      {:cont, st, [item]}
    end)
  end

  defp inverse_lemma(%__MODULE__{} = state, inj_item, info) do
    {arena, next_fvar, zs} =
      Enum.reduce(info.left_args, {state.arena, state.next_fvar_id, []}, fn arg, {ar, nf, acc} ->
        {ar, z} = Arena.mk_fvar(ar, nf, Arena.type_of(ar, arg))
        {ar, nf + 1, [z | acc]}
      end)

    zs = Enum.reverse(zs)
    state = %{state | arena: arena, next_fvar_id: next_fvar}
    {_, _, _, zi_id, _} = Arena.get_node(state.arena, Enum.at(zs, info.index))

    with {:ok, arena, parts} <- Injectivity.inverse_parts(state.arena, info, zs),
         arena = Arena.sync_meta(arena),
         {:ok, arena, choice_clause} <- ProofChecker.choice_instance(arena, parts.pred, zi_id),
         {arena, fz_norm} = Arena.beta_eta_norm(arena, parts.fz),
         {arena, refl_eq} = Arena.mk_eq(arena, fz_norm, fz_norm),
         [{:neg, ^refl_eq}] <- choice_clause |> Enum.filter(&match?({:neg, _}, &1)),
         [{:pos, image_atom}] <- choice_clause |> Enum.filter(&match?({:pos, _}, &1)) do
      state = %{state | arena: arena}

      {state, choice_item} =
        add_aux_step(state, {:choice, state.next_step_id, parts.pred, zi_id}, choice_clause, 1)

      {state, refl_item} =
        add_aux_step(
          state,
          {:refl, state.next_step_id, parts.fz},
          MapSet.new([{:pos, refl_eq}]),
          1
        )

      {state, image_item} =
        add_aux_step(
          state,
          {:resolve, state.next_step_id, refl_item.id, choice_item.id, {:pos, refl_eq}},
          MapSet.new([{:pos, image_atom}]),
          1
        )

      {state, inj_inst} = emit_aux_subst_step(state, inj_item, parts.subst, 1)

      case find_resolvable_atom(state.arena, image_item.lits, inj_inst.lits, image_atom) do
        {:ok, arena, atom, pos_lit, neg_lit} ->
          lits =
            MapSet.union(
              MapSet.delete(image_item.lits, pos_lit),
              MapSet.delete(inj_inst.lits, neg_lit)
            )

          {state, lemma} =
            add_step(
              %{state | arena: arena},
              {:resolve, state.next_step_id, image_item.id, inj_inst.id, {:pos, atom}},
              lits,
              1
            )

          {:ok, state, lemma}

        :error ->
          :error
      end
    else
      _ -> :error
    end
  end

  defp ac_lemmas(%__MODULE__{} = state, items) do
    specs =
      Enum.flat_map(items, fn item ->
        case AC.detect(state.arena, item.lits) do
          {kind, f, info} -> [{{kind, f}, {item, info}}]
          :none -> []
        end
      end)
      |> Enum.reverse()
      |> Map.new()

    for({{:assoc, f}, a} <- specs, c = Map.get(specs, {:comm, f}), c != nil, do: {a, c})
    |> Enum.reduce({state, []}, fn {a, c}, {st, acc} ->
      case left_commutativity(st, a, c) do
        {:ok, st, lemma} -> {st, [lemma | acc]}
        :error -> {st, acc}
      end
    end)
  end

  # `f x (f y z) = f y (f x z)` from A and C, see `Calculus.AC`.
  defp left_commutativity(%__MODULE__{} = state, {a_item, a}, {c_item, c}) do
    a_fvars = clause_fvars(state.arena, a_item.lits)
    c_fvars = clause_fvars(state.arena, c_item.lits)

    ty =
      Enum.find_value(a_fvars, fn {var, ty} -> if var == a.x, do: ty end)

    {arena, [x, y, z]} =
      Enum.reduce(0..2, {state.arena, []}, fn i, {ar, acc} ->
        {ar, v} = Arena.mk_fvar(ar, state.next_fvar_id + i, ty)
        {ar, acc ++ [v]}
      end)

    state = %{state | arena: arena, next_fvar_id: state.next_fvar_id + 3}

    if Enum.any?(c_fvars, fn {var, cty} -> var == c.a and cty != ty end) do
      :error
    else
      # A[x, y, z] as `f x (f y z) = f (f x y) z`, A[y, x, z] as `f (f y x) z = f y (f x z)`.
      {state, s1} =
        oriented_instance(state, a_item, %{a.x => x, a.y => y, a.z => z}, not a.flipped)

      {state, a2} = oriented_instance(state, a_item, %{a.x => y, a.y => x, a.z => z}, a.flipped)
      {state, c1} = emit_subst_step(state, c_item, %{c.a => x, c.b => y}, 1)

      with {:ok, state, s2} <- rewrite_unit(state, c1, s1),
           {:ok, state, lc} <- rewrite_unit(state, a2, s2) do
        {:ok, state, lc}
      end
    end
  end

  # The instance of a unit equation under `subst`, flipped by `:symm` if `flip?`.
  defp oriented_instance(state, item, subst, flip?) do
    {state, inst} = emit_subst_step(state, item, subst, 1)

    if flip? do
      [{:pos, eq}] = MapSet.to_list(inst.lits)
      {@tag_eq, _, _, l, r} = Arena.get_node(state.arena, eq)
      {arena, sym} = Arena.mk_eq(state.arena, r, l)

      add_step(
        %{state | arena: arena},
        {:symm, state.next_step_id, inst.id},
        MapSet.new([{:pos, sym}]),
        1
      )
    else
      {state, inst}
    end
  end

  # Paramodulation of the unit equation `eq_item` (left to right) into the unit `target`.
  defp rewrite_unit(state, eq_item, target) do
    [{:pos, eq}] = MapSet.to_list(eq_item.lits)
    [{pol, atom} = lit] = MapSet.to_list(target.lits)
    {@tag_eq, _, _, l, r} = Arena.get_node(state.arena, eq)
    {arena, replaced} = replace_subterm(state.arena, atom, l, r)
    {arena, new_atom} = Arena.beta_eta_norm(arena, replaced)

    if new_atom == atom do
      :error
    else
      step = {:paramod, state.next_step_id, eq_item.id, target.id, eq, lit, {pol, new_atom}}
      {state, item} = add_step(%{state | arena: arena}, step, MapSet.new([{pol, new_atom}]), 1)
      {:ok, state, item}
    end
  end

  # Goal instances of stated induction principles (`Calculus.Induction`).
  defp try_induction(%__MODULE__{induction_goals: []} = state, _given), do: {:cont, state, []}

  defp try_induction(%__MODULE__{} = state, given) do
    if given.depth <= 2 and MapSet.size(given.fvar_ids) > 0 do
      given_with_fvars = Map.put(given, :fvars, clause_fvars(state.arena, given.lits))

      each_inference(
        state,
        Induction.instances(state.arena, given_with_fvars, state.induction_goals),
        fn st, {var_id, goal} ->
          {st, item} = emit_subst_step(st, given, %{var_id => goal}, given.depth + 1)
          {:cont, %{st | induction_inferences: st.induction_inferences + 1}, [item]}
        end
      )
    else
      {:cont, state, []}
    end
  end

  # ---------------------------------------------------------------------------
  # Fingerprint-Indexed Partner Retrieval (`Calculus.FingerprintIndex`)
  # ---------------------------------------------------------------------------

  # The three indexes (literal atoms, paramodulation targets, rewrite sides) follow
  # the active set: the loop indexes a clause when it becomes active
  # (`fingerprint_activate/2`) and tombstones it when redundancy elimination removes
  # it (`fingerprint_remove/2`).
  defp resolve_fingerprint_backend(:auto) do
    cond do
      FingerprintIndex.native_available?() -> :native
      FingerprintIndex.nx_available?() -> :nx
      true -> :elixir
    end
  end

  defp resolve_fingerprint_backend(other), do: other

  defp fp_query_opts(%__MODULE__{fingerprint_backend: :auto}, index) do
    if index.size >= 1024, do: [backend: :nx], else: [backend: :elixir]
  end

  defp fp_query_opts(%__MODULE__{fingerprint_backend: backend}, _index),
    do: [backend: backend]

  defp new_fingerprints(opts) do
    if Keyword.get(opts, :fingerprints, true) do
      %{
        atoms: FingerprintIndex.new(),
        subterms: FingerprintIndex.new(),
        sides: FingerprintIndex.new(),
        ids: MapSet.new()
      }
    end
  end

  defp fingerprint_activate(%__MODULE__{fp_index: nil} = state, _item), do: state

  defp fingerprint_activate(%__MODULE__{} = state, item),
    do: %{state | fp_index: index_clause(state, state.fp_index, item)}

  defp fingerprint_remove(%__MODULE__{fp_index: nil} = state, _ids), do: state

  defp fingerprint_remove(%__MODULE__{} = state, ids),
    do: %{state | fp_index: drop_indexed(state.fp_index, ids)}

  defp drop_indexed(fp, removed) do
    gone? = fn
      {id, _pol} -> MapSet.member?(removed, id)
      id -> MapSet.member?(removed, id)
    end

    %{
      fp
      | atoms: FingerprintIndex.delete_where(fp.atoms, gone?),
        subterms: FingerprintIndex.delete_where(fp.subterms, gone?),
        sides: FingerprintIndex.delete_where(fp.sides, gone?),
        ids: MapSet.difference(fp.ids, removed)
    }
  end

  defp index_clause(%__MODULE__{} = state, fp, item) do
    insert = fn index, term, payload ->
      elem(FingerprintIndex.insert(index, state.arena, term, payload), 0)
    end

    sides =
      case item do
        %{paramod_sides: s} -> s
        _ -> if MapSet.size(item.lits) <= 2, do: paramod_sides(state, item, item.lits), else: []
      end

    subterms_index =
      case item do
        %{subterms_by_atom: sub_map} ->
          {idx, _seen} =
            Enum.reduce(sub_map, {fp.subterms, MapSet.new()}, fn {_atom, subs}, acc ->
              Enum.reduce(subs, acc, fn {s, _ty, _fp}, {idx, seen} ->
                if MapSet.member?(seen, s),
                  do: {idx, seen},
                  else: {insert.(idx, s, item.id), MapSet.put(seen, s)}
              end)
            end)

          idx

        _ ->
          Enum.reduce(item.lits, fp.subterms, fn {_pol, a}, idx ->
            {subs, _} =
              atom_subterms_and_flex(
                state.arena,
                a,
                state.green_targets?,
                state.paramod_flex?,
                false
              )

            Enum.reduce(subs, idx, fn {s, _ty, _fp}, i -> insert.(i, s, item.id) end)
          end)
      end

    %{
      fp
      | atoms:
          Enum.reduce(item.lits, fp.atoms, fn {pol, a}, idx -> insert.(idx, a, {item.id, pol}) end),
        subterms: subterms_index,
        sides:
          Enum.reduce(sides, fp.sides, fn {_eq, from, _to, _ty, _fp}, idx ->
            insert.(idx, from, item.id)
          end),
        ids: MapSet.put(fp.ids, item.id)
    }
  end

  defp partner?(:all, _clause), do: true
  defp partner?(ids, clause), do: MapSet.member?(ids, clause.id)

  # Active clauses with a literal of opposite polarity whose atom may unify with a
  # literal of `given` (top-level equations are also queried swapped).
  defp resolution_partners(%__MODULE__{fp_index: nil} = state, _given), do: {state, :all}

  defp resolution_partners(%__MODULE__{} = state, given) do
    {pols, fps} =
      Enum.reduce(given.lits, {[], []}, fn {pol, atom}, {ps, fs} ->
        case get_atom_fp(state.arena, given, atom) do
          {:eq, {q0, q1, q2, q3, q4, q5, q6, q7} = fp, _l, _r} ->
            swapped = {q0, q2, q1, q3, q6, q7, q4, q5}
            {[pol, pol | ps], [swapped, fp | fs]}

          {:other, fp} ->
            {[pol | ps], [fp | fs]}
        end
      end)

    rows =
      FingerprintIndex.query(
        state.fp_index.atoms,
        fps,
        :unify,
        fp_query_opts(state, state.fp_index.atoms)
      )

    partners =
      Enum.zip_reduce(pols, rows, MapSet.new(), fn pol, hits, acc ->
        Enum.reduce(hits, acc, fn
          {id, other_pol}, a when other_pol != pol -> MapSet.put(a, id)
          _, a -> a
        end)
      end)

    {state, partners}
  end

  # `{into_active, from_active}`: active clauses `given` can rewrite, and active clauses
  # whose rewrite sides may unify with a subterm of `given`.
  defp paramod_partners(%__MODULE__{fp_index: nil} = state, _given), do: {state, :all, :all}

  defp paramod_partners(%__MODULE__{} = state, given) do
    from_fps =
      for {_eq, _from, _to, _ty, fp} <- item_paramod_sides(state, given), do: fp

    subterm_fps =
      case given do
        %{subterms_by_atom: sub_map} ->
          sub_map
          |> Map.values()
          |> Enum.reduce({MapSet.new(), []}, fn subs, acc ->
            Enum.reduce(subs, acc, fn {s, _ty, fp}, {seen, fps} ->
              if MapSet.member?(seen, s),
                do: {seen, fps},
                else: {MapSet.put(seen, s), [fp | fps]}
            end)
          end)
          |> elem(1)

        _ ->
          Enum.reduce(given.lits, {MapSet.new(), []}, fn {_pol, a}, acc ->
            {subs, _} =
              atom_subterms_and_flex(
                state.arena,
                a,
                state.green_targets?,
                state.paramod_flex?,
                true
              )

            Enum.reduce(subs, acc, fn {s, _ty, fp}, {seen, fps} ->
              if MapSet.member?(seen, s),
                do: {seen, fps},
                else: {MapSet.put(seen, s), [fp | fps]}
            end)
          end)
          |> elem(1)
      end

    into =
      if from_fps == [] do
        MapSet.new()
      else
        state.fp_index.subterms
        |> FingerprintIndex.query(from_fps, :unify, fp_query_opts(state, state.fp_index.subterms))
        |> Enum.reduce(MapSet.new(), fn hits, acc ->
          Enum.reduce(hits, acc, &MapSet.put(&2, &1))
        end)
      end

    from =
      if subterm_fps == [] do
        MapSet.new()
      else
        state.fp_index.sides
        |> FingerprintIndex.query(subterm_fps, :unify, fp_query_opts(state, state.fp_index.sides))
        |> Enum.reduce(MapSet.new(), fn hits, acc ->
          Enum.reduce(hits, acc, &MapSet.put(&2, &1))
        end)
      end

    if state.fluid_sup?,
      do: fluid_partners(state, given, from_fps, into, from),
      else: {state, into, from}
  end

  # The fingerprint index only holds rigid subterms; FluidSup also pairs every
  # equation with the clauses containing a fluid subterm.
  defp fluid_partners(%__MODULE__{} = state, given, from_terms, into, from) do
    into =
      if from_terms == [],
        do: into,
        else:
          state.active
          |> Enum.filter(&has_fluid?(state.arena, &1))
          |> Enum.reduce(into, &MapSet.put(&2, &1.id))

    from = if has_fluid?(state.arena, given), do: :all, else: from
    {state, into, from}
  end

  defp has_fluid?(%Arena{} = arena, item) do
    Enum.any?(item.lits, fn {_pol, a} ->
      arena |> collect_subterms(a, MapSet.new()) |> Enum.any?(&Fluid.fluid?(arena, &1))
    end)
  end

  # `:flex_resolution` policy; skipped pairs are counted as search cutoffs.
  defp flex_filter(%__MODULE__{flex_resolution: :all} = state, pairs, _atoms_of),
    do: {state, pairs}

  defp flex_filter(%__MODULE__{} = state, pairs, atoms_of) do
    arena = state.arena

    {kept, skipped} =
      :lists.foldl(
        fn pair, {kept, skipped} ->
          {a1, a2} = atoms_of.(pair)

          if flex_ok?(arena, a1, a2) and flex_ok?(arena, a2, a1),
            do: {[pair | kept], skipped},
            else: {kept, skipped + 1}
        end,
        {[], 0},
        pairs
      )

    {cutoff(state, skipped), :lists.reverse(kept)}
  end

  # `F @ args` may meet `other` if `other` is ground, contains one of the `args` (the
  # non-vacuous abstraction case of Entry 006) or has a head of the type of `F` applied
  # to as many arguments (first-order decomposition `F := h`).
  defp flex_ok?(arena, atom, other) do
    {head, args} = Terms.spine(arena, atom)
    {other_head, other_args} = Terms.spine(arena, other)

    args == [] or not Terms.fvar?(arena, head) or not Terms.has_fvar?(arena, other) or
      Enum.any?(args, &Terms.subterm?(arena, other, &1)) or
      (length(other_args) == length(args) and
         Arena.type_of(arena, other_head) == Arena.type_of(arena, head)) or
      (not Terms.fvar?(arena, other_head) and
         partial_app_type_matches?(
           arena,
           other_head,
           other_args,
           Arena.type_of(arena, head),
           length(args)
         )) or
      (miller_pattern_args?(arena, args) and
         not Arena.occurs_fvar?(arena, other, elem(Arena.get_node(arena, head), 3)))
  end

  defp partial_app_type_matches?(arena, other_head, other_args, head_ty, n_args) do
    extra = length(other_args) - n_args
    extra > 0 and drop_arrow_args(arena, Arena.type_of(arena, other_head), extra) == head_ty
  end

  defp drop_arrow_args(_arena, ty, 0), do: ty

  defp drop_arrow_args(arena, ty, n) when n > 0 do
    case Arena.type_def(arena, ty) do
      {:arrow, _dom, cod} -> drop_arrow_args(arena, cod, n - 1)
      _ -> nil
    end
  end

  defp miller_pattern_args?(arena, args) do
    length(args) > 0 and
      Enum.all?(args, &(Terms.bvar?(arena, &1) or Terms.fvar?(arena, &1))) and
      length(Enum.uniq(args)) == length(args)
  end

  # Pairwise fingerprint pre-filter for literal atoms (modulo equation symmetry),
  # returning which equation orientation(s) are compatible (`:none | :single | :direct | :swapped | :both`).
  defp atoms_compat_orient(%__MODULE__{fingerprints?: false}, _c1, _a1, _c2, _a2), do: :both

  defp atoms_compat_orient(%__MODULE__{} = state, c1, a1, c2, a2) do
    fp1 = get_atom_fp(state.arena, c1, a1)
    fp2 = get_atom_fp(state.arena, c2, a2)

    case {fp1, fp2} do
      {{:eq, _fp_a1, l1, r1}, {:eq, _fp_a2, l2, r2}} ->
        direct? =
          FingerprintIndex.compatible?(:unify, l1, l2) and
            FingerprintIndex.compatible?(:unify, r1, r2)

        swapped? =
          FingerprintIndex.compatible?(:unify, l1, r2) and
            FingerprintIndex.compatible?(:unify, r1, l2)

        case {direct?, swapped?} do
          {true, true} -> :both
          {true, false} -> :direct
          {false, true} -> :swapped
          {false, false} -> :none
        end

      {e1, e2} ->
        if FingerprintIndex.compatible?(:unify, elem(e1, 1), elem(e2, 1)),
          do: :single,
          else: :none
    end
  end

  defp get_atom_fp(arena, %{atom_fps: fps}, atom_id) do
    case fps do
      %{^atom_id => entry} -> entry
      _ -> compute_atom_fp(arena, atom_id)
    end
  end

  defp get_atom_fp(arena, _item, atom_id), do: compute_atom_fp(arena, atom_id)

  defp compute_atom_fp(arena, atom_id) do
    fp = FingerprintIndex.fingerprint(arena, atom_id)

    case Arena.get_node(arena, atom_id) do
      {@tag_eq, _, _, l, r} ->
        {:eq, fp, FingerprintIndex.fingerprint(arena, l), FingerprintIndex.fingerprint(arena, r)}

      _ ->
        {:other, fp}
    end
  end

  # ---------------------------------------------------------------------------
  # Substitution, Variable Standardization, & Proof DAG Extraction
  # ---------------------------------------------------------------------------

  defp relevant_subst(_fvar_ids, subst) when map_size(subst) == 0, do: %{}

  defp relevant_subst(fvar_ids, subst) do
    if MapSet.size(fvar_ids) == 0 do
      %{}
    else
      :maps.intersect(fvar_ids.map, subst)
    end
  end

  defp subst_clause_lits(arena, lits, rel_subst, tracked_id, tracked_inst) do
    if MapSet.size(lits) == 1 do
      {{pol, id}, _, _} = :maps.next(:maps.iterator(lits.map))

      if id == tracked_id do
        {arena, MapSet.new([{pol, tracked_inst}])}
      else
        {arena, id2} = Arena.subst_fvar(arena, id, rel_subst)
        {arena, MapSet.new([{pol, id2}])}
      end
    else
      Enum.reduce(lits, {arena, MapSet.new()}, fn {pol, id}, {ar, acc} ->
        if id == tracked_id do
          {ar, MapSet.put(acc, {pol, tracked_inst})}
        else
          {ar, id2} = Arena.subst_fvar(ar, id, rel_subst)
          {ar, MapSet.put(acc, {pol, id2})}
        end
      end)
    end
  end

  defp commit_aux_subst(state, clause_item, rel_subst, _new_lits) when map_size(rel_subst) == 0,
    do: {state, clause_item}

  defp commit_aux_subst(state, clause_item, rel_subst, new_lits) do
    step = {:subst, state.next_step_id, clause_item.id, rel_subst}
    add_aux_step(state, step, new_lits, clause_item.depth, clause_item.guards)
  end

  defp apply_subst_if_needed(%__MODULE__{} = state, clause_item, subst, tracked_term_id) do
    rel = relevant_subst(clause_item.fvar_ids, subst)

    if map_size(rel) == 0 do
      {state, clause_item, tracked_term_id}
    else
      {arena, tracked_inst} = Arena.subst_fvar(state.arena, tracked_term_id, rel)

      {arena, new_lits} =
        subst_clause_lits(arena, clause_item.lits, rel, tracked_term_id, tracked_inst)

      {state, sub_item} = commit_aux_subst(%{state | arena: arena}, clause_item, rel, new_lits)
      {state, sub_item, tracked_inst}
    end
  end

  defp emit_subst_step(%__MODULE__{} = state, parent_item, subst_map, depth) do
    {arena, new_lits} =
      Enum.reduce(parent_item.lits, {state.arena, MapSet.new()}, fn {pol, id}, {ar, acc} ->
        {ar, id2} = Arena.subst_fvar(ar, id, subst_map)
        {ar, MapSet.put(acc, {pol, id2})}
      end)

    state = %{state | arena: arena}
    step = {:subst, state.next_step_id, parent_item.id, subst_map}
    add_step(state, step, new_lits, depth, parent_item.guards)
  end

  defp emit_aux_subst_step(%__MODULE__{} = state, parent_item, subst_map, depth) do
    {arena, new_lits} =
      Enum.reduce(parent_item.lits, {state.arena, MapSet.new()}, fn {pol, id}, {ar, acc} ->
        {ar, id2} = Arena.subst_fvar(ar, id, subst_map)
        {ar, MapSet.put(acc, {pol, id2})}
      end)

    state = %{state | arena: arena}
    step = {:subst, state.next_step_id, parent_item.id, subst_map}
    add_aux_step(state, step, new_lits, depth, parent_item.guards)
  end

  defp ensure_disjoint_fvars(%__MODULE__{} = state, c1, c2) do
    if MapSet.disjoint?(c1.fvar_ids, c2.fvar_ids) do
      {state, c2}
    else
      freshen_clause_item(state, c2)
    end
  end

  defp freshen_clause_item(%__MODULE__{} = state, clause_item) do
    if MapSet.size(clause_item.fvar_ids) == 0 do
      {state, clause_item}
    else
      fvars = clause_fvars(state.arena, clause_item.lits)

      {arena, next_fv, subst} =
        Enum.reduce(fvars, {state.arena, state.next_fvar_id, %{}}, fn {old_id, ty_id},
                                                                      {ar, nf, sub} ->
          {ar, new_fv} = Arena.mk_fvar(ar, nf, ty_id)
          {ar, nf + 1, Map.put(sub, old_id, new_fv)}
        end)

      state = %{state | arena: arena, next_fvar_id: next_fv}
      emit_subst_step(state, clause_item, subst, clause_item.depth)
    end
  end

  defp clause_fvars(%Arena{} = arena, lits) do
    Enum.reduce(lits, MapSet.new(), fn {_pol, atom_id}, acc ->
      MapSet.union(acc, Arena.free_vars(arena, atom_id))
    end)
  end

  defp add_step(%__MODULE__{} = state, step, lits, depth, guards \\ MapSet.new()) do
    id = state.next_step_id
    item = clause_item(state, id, lits, depth, guards)

    state = %{
      state
      | steps: Map.put(state.steps, id, step),
        next_step_id: id + 1
    }

    {state, item} = inherit_goal(state, step, item)
    {state, item} = inherit_level(state, step, item)
    {state, item} = inherit_guess(state, step, item)
    {inherit_sos(state, step, id), item}
  end

  # Lightweight step registration for intermediate proof steps (`:subst`, `:refl`,
  # `:lift_bool`, intermediate `:paramod`) that never enter passive or active.
  # Skips `sfv`, `score`, `weight`, `lits_by_weight`, and `fvar_ids` computation
  # while still recording the step and propagating goal/level/guess/sos metadata.
  defp add_aux_step(%__MODULE__{} = state, step, lits, depth, guards \\ MapSet.new()) do
    id = state.next_step_id
    item = %{id: id, lits: lits, depth: depth, guards: guards}

    state = %{
      state
      | steps: Map.put(state.steps, id, step),
        next_step_id: id + 1
    }

    {state, item} = inherit_goal(state, step, item)
    {state, item} = inherit_level(state, step, item)
    {state, item} = inherit_guess(state, step, item)
    {inherit_sos(state, step, id), item}
  end

  # Which guessing rules a derived clause descends from, as a bit set over its
  # ancestors (`@guess_*`): a feature of `Astraea.Engine.ClauseModel`, so a learned
  # model can rank guessed instances. Kept only when clause features are computed.
  defp guessing(%__MODULE__{guesses: nil} = state, _bit, fun), do: fun.(state)

  defp guessing(%__MODULE__{} = state, bit, fun) do
    case fun.(%{state | guess_ctx: bit}) do
      {:cont, st, items} -> {:cont, %{st | guess_ctx: 0}, items}
      other -> other
    end
  end

  defp inherit_guess(%__MODULE__{guesses: nil} = state, _step, item), do: {state, item}

  defp inherit_guess(%__MODULE__{guesses: guesses} = state, step, item) do
    bits =
      step
      |> step_parents()
      |> Enum.reduce(state.guess_ctx, &Bitwise.bor(&2, Map.get(guesses, &1, 0)))

    if bits == 0,
      do: {state, item},
      else: {%{state | guesses: Map.put(guesses, item.id, bits)}, Map.put(item, :guess, bits)}
  end

  # Premise level of a derived clause: the highest of its parents' (input clauses
  # get theirs from `:clause_levels` in `put_input_level/3`).
  defp inherit_level(%__MODULE__{levels: nil} = state, _step, item), do: {state, item}

  defp inherit_level(%__MODULE__{levels: levels} = state, step, item) do
    level = step |> step_parents() |> Enum.map(&Map.get(levels, &1, 0)) |> Enum.max(fn -> 0 end)
    {%{state | levels: Map.put(levels, item.id, level)}, Map.put(item, :level, level)}
  end

  defp put_input_level(%__MODULE__{levels: nil} = state, item, _index), do: {state, item}

  defp put_input_level(%__MODULE__{levels: levels} = state, item, index) do
    level = state.opts |> Keyword.fetch!(:clause_levels) |> Map.get(index, 0)
    {%{state | levels: Map.put(levels, item.id, level)}, Map.put(item, :level, level)}
  end

  # A clause derived from a goal clause is a goal clause (the `:goal` priority).
  defp inherit_goal(%__MODULE__{goal_ids: nil} = state, _step, item), do: {state, item}

  defp inherit_goal(%__MODULE__{goal_ids: %MapSet{map: gmap}} = state, step, item) do
    if any_parent_in_map?(step, gmap),
      do: {%{state | goal_ids: MapSet.put(state.goal_ids, item.id)}, Map.put(item, :goal, true)},
      else: {state, item}
  end

  # Set of support (Leo-III `PropSOS`): a clause inherits the mark from any premise.
  defp inherit_sos(%__MODULE__{sos: false} = state, _step, _id), do: state

  defp inherit_sos(%__MODULE__{sos_ids: %MapSet{map: smap}} = state, step, id) do
    if any_parent_in_map?(step, smap),
      do: %{state | sos_ids: MapSet.put(state.sos_ids, id)},
      else: state
  end

  @compile {:inline, any_parent_in_map?: 2}
  defp any_parent_in_map?({:resolve, _id, p1, p2, _lit}, map),
    do: is_map_key(map, p1) or is_map_key(map, p2)

  defp any_parent_in_map?({:paramod, _id, p1, p2, _eq, _tl, _rl}, map),
    do: is_map_key(map, p1) or is_map_key(map, p2)

  defp any_parent_in_map?({:subst, _id, p, _s}, map), do: is_map_key(map, p)
  defp any_parent_in_map?({:refl, _id, _t}, _map), do: false
  defp any_parent_in_map?({:axiom, _id, _c}, _map), do: false
  defp any_parent_in_map?({:symm, _id, p}, map), do: is_map_key(map, p)

  defp any_parent_in_map?({:trans, _id, p1, p2}, map),
    do: is_map_key(map, p1) or is_map_key(map, p2)

  defp any_parent_in_map?({:cong, _id, p, _eq, _arg}, map), do: is_map_key(map, p)
  defp any_parent_in_map?({:func_ext, _id, p, _fv, _ty}, map), do: is_map_key(map, p)
  defp any_parent_in_map?(step, map), do: Enum.any?(step_parents(step), &is_map_key(map, &1))

  defp sos_partner?(%__MODULE__{sos: false}, _given, _other), do: true

  defp sos_partner?(%__MODULE__{} = state, given, other),
    do: MapSet.member?(state.sos_ids, given.id) or MapSet.member?(state.sos_ids, other.id)

  defp subst_extra_weight(_arena, subst) when map_size(subst) == 0, do: 0

  defp subst_extra_weight(arena, subst) do
    subst_extra_weight_iter(:maps.next(:maps.iterator(subst)), arena, 0)
  end

  defp subst_extra_weight_iter(:none, _arena, acc), do: acc

  defp subst_extra_weight_iter({_v, rep, iter}, arena, acc) do
    w = elem(Arena.term_weight_and_vars(arena, rep), 0)
    subst_extra_weight_iter(:maps.next(iter), arena, acc + max(w - 1, 0))
  end

  defp make_lazy_item(st, recipe, p1, p2, num_lits, weight, num_fvars, depth) do
    id = st.next_step_id
    goal? = Map.get(p1, :goal, false) or Map.get(p2, :goal, false)
    level = max(Map.get(p1, :level, 0), Map.get(p2, :level, 0))

    score =
      case st.scoring_mode do
        :weight_first ->
          num_lits * 10 + weight * 2 + depth * 2

        :breadth_first ->
          depth * 20 + num_lits * 12 + weight

        :unit_focused ->
          num_lits * 25 + weight + num_fvars * 8 + depth * 2

        _ ->
          num_lits * 15 + weight + num_fvars * 6 + depth * 3
      end

    item = %{
      id: id,
      lazy: recipe,
      guards: MapSet.new(),
      weight: weight,
      depth: depth,
      score: score,
      goal: goal?,
      level: level
    }

    {%{st | next_step_id: id + 1}, item}
  end

  defp clause_item(
         %__MODULE__{} = state,
         id,
         %MapSet{map: lits_map} = lits,
         depth,
         guards \\ MapSet.new()
       ) do
    arena = state.arena
    num_lits = map_size(lits_map)
    need_skolem? = state.scoring_mode not in [:weight_first, :breadth_first]

    {lits_by_weight, weight, fvar_ids, has_skolem?} =
      case num_lits do
        0 ->
          {[], 0, MapSet.new(), false}

        1 ->
          {{_pol, atom_id} = lit, _, _} = :maps.next(:maps.iterator(lits_map))
          {w, vars} = Arena.term_weight_and_vars(arena, atom_id)
          fv = put_map_keys_into_set(MapSet.new(), vars)
          sk? = need_skolem? and Arena.has_skolem?(arena, atom_id)
          {[lit], w, fv, sk?}

        2 ->
          iter = :maps.iterator(lits_map)
          {{_pol1, a1} = l1, _, iter} = :maps.next(iter)
          {{_pol2, a2} = l2, _, _} = :maps.next(iter)
          {w1, vars1} = Arena.term_weight_and_vars(arena, a1)
          {w2, vars2} = Arena.term_weight_and_vars(arena, a2)
          fv = MapSet.new() |> put_map_keys_into_set(vars1) |> put_map_keys_into_set(vars2)
          sk? = need_skolem? and (Arena.has_skolem?(arena, a1) or Arena.has_skolem?(arena, a2))
          lbw = if w1 >= w2, do: [l1, l2], else: [l2, l1]
          {lbw, w1 + w2, fv, sk?}

        _ ->
          {neg_w_lits, w, fv, sk?} =
            clause_item_iter(
              :maps.next(:maps.iterator(lits_map)),
              arena,
              need_skolem?,
              [],
              0,
              MapSet.new(),
              false
            )

          lbw = :lists.keysort(1, neg_w_lits) |> strip_lit_weights([])
          {lbw, w, fv, sk?}
      end

    num_fvars = MapSet.size(fvar_ids)
    goal_bonus = if has_skolem?, do: -6, else: 0

    eff_weight =
      if state.conj_weight? and num_lits > 0 do
        atom_ids = for {_pol, aid} <- lits_by_weight, do: aid
        Arena.clause_conj_weight(arena, atom_ids, state.conj_syms, state.non_conj_weight)
      else
        weight
      end

    score =
      case state.scoring_mode do
        :weight_first ->
          num_lits * 10 + eff_weight * 2 + depth * 2

        :breadth_first ->
          depth * 20 + num_lits * 12 + eff_weight

        :unit_focused ->
          unit_penalty = if num_lits == 1, do: 0, else: num_lits * 25
          unit_penalty + eff_weight + num_fvars * 8 + depth * 2 + goal_bonus

        _ ->
          num_lits * 15 + eff_weight + num_fvars * 6 + depth * 3 + goal_bonus
      end

    %{
      id: id,
      lits: lits,
      guards: guards,
      fvar_ids: fvar_ids,
      weight: weight,
      depth: depth,
      score: score,
      lits_by_weight: lits_by_weight
    }
  end

  defp clause_item_iter(:none, _arena, _need_sk?, lw, w_acc, fv_acc, sk?),
    do: {lw, w_acc, fv_acc, sk?}

  defp clause_item_iter({{_pol, atom_id} = lit, _, iter}, arena, need_sk?, lw, w_acc, fv_acc, sk?) do
    {w, vars} = Arena.term_weight_and_vars(arena, atom_id)
    fv_acc = put_map_keys_into_set(fv_acc, vars)
    sk? = sk? or (need_sk? and Arena.has_skolem?(arena, atom_id))
    clause_item_iter(:maps.next(iter), arena, need_sk?, [{-w, lit} | lw], w_acc + w, fv_acc, sk?)
  end

  defp strip_lit_weights([], acc), do: :lists.reverse(acc)
  defp strip_lit_weights([{_nw, lit} | rest], acc), do: strip_lit_weights(rest, [lit | acc])

  defp put_map_keys_into_set(set, vars) when map_size(vars) == 0, do: set

  defp put_map_keys_into_set(set, vars),
    do: do_put_map_keys(:maps.next(:maps.iterator(vars)), set)

  defp do_put_map_keys(:none, set), do: set

  defp do_put_map_keys({k, _v, iter}, set),
    do: do_put_map_keys(:maps.next(iter), MapSet.put(set, k))

  # Features of `Astraea.Engine.ClauseModel`, computed only for clauses that enter
  # the passive set (most derived clauses are simplified away or discarded first).
  defp put_clause_features(%__MODULE__{clause_features: false}, item), do: item
  defp put_clause_features(_state, item) when is_map_key(item, :ml), do: item

  defp put_clause_features(%__MODULE__{} = state, item) do
    max_lit_weight =
      case item.lits_by_weight do
        [{_pol, id} | _] -> elem(Arena.term_weight_and_vars(state.arena, id), 0)
        [] -> 0
      end

    info = %{
      num_lits: MapSet.size(item.lits),
      weight: item.weight,
      depth: item.depth,
      num_fvars: MapSet.size(item.fvar_ids),
      max_lit_weight: max_lit_weight,
      iteration: state.iterations,
      fv: clause_feature_vector(state.arena, item.lits),
      guess: Map.get(item, :guess, 0)
    }

    Map.put(item, :ml, ClauseModel.features(state.arena, item.lits, info, state.conj_syms))
  end

  # ---------------------------------------------------------------------------
  # Subsumption & Clause Signatures
  # ---------------------------------------------------------------------------

  defp clause_feature_vector(%Arena{} = arena, lits) do
    lit_fvs =
      Enum.map(lits, fn {_pol, atom_id} ->
        Arena.feature_vector(arena, atom_id)
      end)

    case lit_fvs do
      [] ->
        List.duplicate(0, 16)

      [first | rest] ->
        summed =
          Enum.reduce(rest, first, fn fv, acc ->
            Enum.zip_with(fv, acc, &+/2)
          end)

        List.replace_at(summed, 0, MapSet.size(lits))
    end
  end

  defp opposite(:pos), do: :neg
  defp opposite(:neg), do: :pos

  defp tautology_clause?(%Arena{} = arena, %MapSet{map: map}) do
    tautology_iter?(:maps.next(:maps.iterator(map)), arena, map)
  end

  defp tautology_iter?(:none, _arena, _map), do: false

  defp tautology_iter?({{:pos, id}, _, iter}, arena, map) do
    if is_map_key(map, {:neg, id}) or
         match?({@tag_eq, _, _, s, s}, Arena.get_node(arena, id)) or
         Terms.const_named?(arena, id, "$true") do
      true
    else
      tautology_iter?(:maps.next(iter), arena, map)
    end
  end

  defp tautology_iter?({{:neg, id}, _, iter}, arena, map) do
    if Terms.const_named?(arena, id, "$false") do
      true
    else
      tautology_iter?(:maps.next(iter), arena, map)
    end
  end

  # Variant signature: literals sorted by their variable-blind shape, then encoded
  # with variables numbered by first occurrence. Equal signatures imply variants
  # (the converse may fail when literals tie on shape, which only misses duplicates).
  # Ground subterms (`@flag_has_fvar == 0`) have unique hash-consed IDs in `arena`,
  # so they short-circuit in O(1) without descending or running a second pass.
  defp canonical_clause_sig(%Arena{native: ref}, %MapSet{map: lits_map})
       when not is_nil(ref) do
    case map_size(lits_map) do
      0 -> []
      _ -> Astraea.Native.nif_arena_canonical_clause_sig(ref, :maps.keys(lits_map))
    end
  end

  defp canonical_clause_sig(%Arena{} = arena, %MapSet{map: lits_map}) do
    case map_size(lits_map) do
      0 ->
        []

      1 ->
        {{pol, id}, _, _} = :maps.next(:maps.iterator(lits_map))
        {_tag, flags, _, _, _} = Arena.get_node(arena, id)

        if Bitwise.band(flags, @flag_has_fvar) == 0 do
          [{pol, <<0, id::32>>}]
        else
          {io, _vars} = sig_iodata(arena, id, %{})
          [{pol, IO.iodata_to_binary(io)}]
        end

      _ ->
        canonical_multi_sig(:maps.next(:maps.iterator(lits_map)), arena, [], true)
    end
  end

  defp canonical_multi_sig(:none, _arena, acc, true = _all_ground?), do: :lists.sort(acc)

  defp canonical_multi_sig(:none, arena, acc, false = _all_ground?) do
    :lists.keysort(1, acc)
    |> finalize_multi_sig(arena, %{}, [])
  end

  defp canonical_multi_sig({{pol, id}, _, iter}, arena, acc, true = _all_ground?) do
    {_tag, flags, _, _, _} = Arena.get_node(arena, id)

    if Bitwise.band(flags, @flag_has_fvar) == 0 do
      canonical_multi_sig(:maps.next(iter), arena, [{pol, <<0, id::32>>} | acc], true)
    else
      tagged_prev = Enum.map(acc, &{&1, :ground})
      blind = IO.iodata_to_binary(sig_iodata_blind(arena, id))
      entry = {{pol, blind}, {:fvar, pol, id}}
      canonical_multi_sig(:maps.next(iter), arena, [entry | tagged_prev], false)
    end
  end

  defp canonical_multi_sig({{pol, id}, _, iter}, arena, acc, false = _all_ground?) do
    {_tag, flags, _, _, _} = Arena.get_node(arena, id)

    entry =
      if Bitwise.band(flags, @flag_has_fvar) == 0 do
        {{pol, <<0, id::32>>}, :ground}
      else
        blind = IO.iodata_to_binary(sig_iodata_blind(arena, id))
        {{pol, blind}, {:fvar, pol, id}}
      end

    canonical_multi_sig(:maps.next(iter), arena, [entry | acc], false)
  end

  defp finalize_multi_sig([], _arena, _vars, acc), do: :lists.reverse(acc)

  defp finalize_multi_sig([{final_lit, :ground} | rest], arena, vars, acc) do
    finalize_multi_sig(rest, arena, vars, [final_lit | acc])
  end

  defp finalize_multi_sig([{_key, {:fvar, pol, id}} | rest], arena, vars, acc) do
    {io, vars} = sig_iodata(arena, id, vars)
    finalize_multi_sig(rest, arena, vars, [{pol, IO.iodata_to_binary(io)} | acc])
  end

  # Variable-blind shape for sorting literals before numbering variables.
  defp sig_iodata_blind(%Arena{} = arena, term_id) do
    {tag, flags, ty_id, left, right} = Arena.get_node(arena, term_id)

    if Bitwise.band(flags, @flag_has_fvar) == 0 do
      <<0, term_id::32>>
    else
      case tag do
        @tag_fvar ->
          <<@tag_fvar, ty_id::16>>

        @tag_not ->
          [<<@tag_not>>, sig_iodata_blind(arena, left)]

        t when t in [@tag_lam, @tag_forall] ->
          [<<t, left::16>>, sig_iodata_blind(arena, right)]

        t when t in [@tag_app, @tag_eq, @tag_or] ->
          [<<t>>, sig_iodata_blind(arena, left), sig_iodata_blind(arena, right)]

        _ ->
          <<tag, left::32>>
      end
    end
  end

  # Encodes a term with free variables numbered by first occurrence.
  defp sig_iodata(%Arena{} = arena, term_id, vars) do
    {tag, flags, ty_id, left, right} = Arena.get_node(arena, term_id)

    if Bitwise.band(flags, @flag_has_fvar) == 0 do
      {<<0, term_id::32>>, vars}
    else
      case tag do
        @tag_fvar ->
          case vars do
            %{^left => n} ->
              {<<@tag_fvar, ty_id::16, n::32>>, vars}

            _ ->
              n = map_size(vars)
              {<<@tag_fvar, ty_id::16, n::32>>, Map.put(vars, left, n)}
          end

        @tag_not ->
          {inner, vars} = sig_iodata(arena, left, vars)
          {[<<@tag_not>>, inner], vars}

        t when t in [@tag_lam, @tag_forall] ->
          {body, vars} = sig_iodata(arena, right, vars)
          {[<<t, left::16>>, body], vars}

        t when t in [@tag_app, @tag_eq, @tag_or] ->
          {l, vars} = sig_iodata(arena, left, vars)
          {r, vars} = sig_iodata(arena, right, vars)
          {[<<t>>, l, r], vars}

        _ ->
          {<<tag, left::32>>, vars}
      end
    end
  end

  # ---------------------------------------------------------------------------
  # Proof Extraction & LCF Verification
  # ---------------------------------------------------------------------------

  defp finalize_proof(%__MODULE__{} = state, empty_id) do
    proof_steps = extract_proof_dag(state.steps, empty_id)
    elixir_arena = Arena.to_elixir(state.arena)

    case ProofChecker.verify_refutation(elixir_arena, proof_steps) do
      :ok ->
        {:proved, proof_steps,
         state
         |> stats()
         |> Map.put(:proof_length, length(proof_steps))
         |> Map.put(:arena, elixir_arena)
         |> put_given_trace(state, proof_steps)}

      {:error, reason} ->
        {:error, {:lcf_verification_failed, reason, proof_steps}}
    end
  end

  # Training data for `Astraea.Engine.ClauseModel` (`trace_given: true`): the
  # features of every selected given clause with label 1 when it, or the clause it
  # was simplified to, is part of the refutation.
  defp trace_given(%__MODULE__{trace: nil} = state, _given), do: state

  defp trace_given(%__MODULE__{trace: trace} = state, %{ml: ml} = given) do
    sample = {given.id, ClauseModel.with_goal(ml, Map.get(given, :goal, false))}
    %{state | trace: %{trace | samples: [sample | trace.samples]}}
  end

  defp trace_given(state, _given), do: state

  defp trace_alias(%__MODULE__{trace: nil} = state, _id, _selected), do: state
  defp trace_alias(state, id, id), do: state

  defp trace_alias(%__MODULE__{trace: trace} = state, id, selected),
    do: %{state | trace: %{trace | alias: Map.put(trace.alias, id, selected)}}

  defp put_given_trace(stats, %__MODULE__{trace: nil}, _proof_steps), do: stats

  defp put_given_trace(stats, %__MODULE__{trace: trace}, proof_steps) do
    in_proof =
      Enum.reduce(proof_steps, MapSet.new(), fn step, acc ->
        id = elem(step, 1)
        acc = MapSet.put(acc, id)
        if sel = trace.alias[id], do: MapSet.put(acc, sel), else: acc
      end)

    samples =
      Enum.map(trace.samples, fn {id, feats} ->
        {feats, if(MapSet.member?(in_proof, id), do: 1, else: 0)}
      end)

    Map.put(stats, :given_trace, samples)
  end

  defp extract_proof_dag(steps_map, root_id) do
    visited = collect_ancestors(steps_map, [root_id], MapSet.new())

    visited
    |> MapSet.to_list()
    |> Enum.sort()
    |> Enum.map(&Map.fetch!(steps_map, &1))
  end

  defp collect_ancestors(_steps_map, [], visited), do: visited

  defp collect_ancestors(steps_map, [id | rest], visited) do
    if MapSet.member?(visited, id) do
      collect_ancestors(steps_map, rest, visited)
    else
      step = Map.fetch!(steps_map, id)
      parents = step_parents(step)
      collect_ancestors(steps_map, parents ++ rest, MapSet.put(visited, id))
    end
  end

  defp step_parents({:axiom, _id, _c}), do: []
  defp step_parents({:refl, _id, _t}), do: []
  defp step_parents({:symm, _id, p}), do: [p]
  defp step_parents({:trans, _id, p1, p2}), do: [p1, p2]
  defp step_parents({:subst, _id, p, _s}), do: [p]
  defp step_parents({:cong, _id, p, _eq, _arg}), do: [p]
  defp step_parents({:func_ext, _id, p, _fv, _ty}), do: [p]
  defp step_parents({:paramod, _id, p1, p2, _eq, _tl, _rl}), do: [p1, p2]
  defp step_parents({:resolve, _id, p1, p2, _lit}), do: [p1, p2]
  defp step_parents(step), do: ProofChecker.step_parents(step)

  defp stats(%__MODULE__{} = state) do
    reasons = incomplete_reasons(state)

    reds =
      case Process.info(self(), :reductions) do
        {:reductions, r} ->
          if is_integer(state.start_reductions), do: r - state.start_reductions, else: r

        _ ->
          0
      end

    base = %{
      iterations: state.iterations,
      reductions: reds,
      active_clauses: length(state.active),
      passive_clauses: PassiveQueue.size(state.passive),
      total_steps: state.next_step_id - 1,
      arena_nodes: Arena.node_count(state.arena),
      discarded_clauses: state.discarded_clauses,
      guessed_clauses: if(state.guesses, do: map_size(state.guesses), else: 0),
      forward_subsumed: state.forward_subsumed,
      backward_subsumed: state.backward_subsumed,
      csr_reductions: state.csr_reductions,
      delayed_inferences: state.delayed_inferences,
      rewrites: state.rewrites,
      backward_rewritten: state.backward_rewritten,
      fluid_inferences: state.fluid_inferences,
      induction_inferences: state.induction_inferences,
      lemmas_sent: state.lemmas_sent,
      lemmas_received: state.lemmas_received,
      index_backend: state.active_index.backend,
      unification_cutoffs: state.unification_cutoffs,
      complete: reasons == [],
      incomplete_reasons: reasons,
      avatar_splits: state.avatar_splits,
      avatar_models: state.avatar_models,
      avatar_locked: map_size(state.locked),
      domain_instances: state.domain_instances
    }

    base =
      if state.cooperate == [],
        do: base,
        else: Map.put(base, :external_calls, Enum.reverse(state.coop_log))

    # Leo-III `--print-clauses`: the processed (active) clauses at termination.
    if Keyword.get(state.opts, :keep_clauses, false),
      do:
        Map.merge(base, %{arena: state.arena, final_clauses: Enum.map(state.active, & &1.lits)}),
      else: base
  end

  # Why a saturated run does not show satisfiability (empty: it does, relative to
  # the calculus). A finite `:max_clause_lits` also makes paramodulation skip
  # partners silently, so it counts even when nothing was discarded at enqueue;
  # so does an active equation the calculus cannot fully use (`note_wide_equation/2`),
  # and input outside the first-order fragment (`Engine.Fragment`). Subsumption,
  # condensation, unit simplification and tautology deletion only remove clauses an
  # instance of a kept clause covers, which every lifted inference of this calculus
  # preserves (blocked flex inferences count as unification cutoffs). Demodulation
  # relies on the ordered-superposition redundancy criterion this calculus does not
  # guarantee, so a rewrite makes the run incomplete.
  defp incomplete_reasons(%__MODULE__{} = state) do
    [
      discarded: state.discarded_clauses > 0,
      clause_lits_limit: state.max_clause_lits != :infinity,
      reductions_limit: state.max_reductions != :infinity,
      higher_order: state.higher_order,
      wide_equations: state.wide_equations,
      demodulation: state.rewrites > 0,
      sine: state.sine_filtered,
      input: state.input_incomplete != [],
      partial_input: Keyword.has_key?(state.opts, :seed),
      unification_cutoffs: state.unification_cutoffs > 0,
      sos: state.sos,
      avatar_unchecked: state.avatar_unchecked
    ]
    |> Enum.filter(&elem(&1, 1))
    |> Enum.map(&elem(&1, 0))
  end

  # ---------------------------------------------------------------------------
  # External Prover Cooperation
  # ---------------------------------------------------------------------------

  defp normalize_external(name) when is_atom(name), do: {name, []}

  defp normalize_external({name, ext_opts}) when is_atom(name) and is_list(ext_opts),
    do: {name, ext_opts}

  # ---------------------------------------------------------------------------
  # Lemma sharing between portfolio workers (`Portfolio.LemmaBus`)
  # ---------------------------------------------------------------------------

  # Sharing every derived unit floods the siblings: on `TPTP-Dev` (16 workers,
  # 30 lemmas each, depth >= 1) the bus cost 15 of 119 solved problems (Entry 018).
  @max_lemmas_sent 10
  @max_lemmas_received 20
  @max_lemma_weight 24
  @min_lemma_depth 2

  # Derived unit clauses outside AVATAR splits go to the sibling workers; one-step
  # consequences of the input are left out, every sibling derives them itself.
  defp publish_lemma(%__MODULE__{lemma_peers: []} = state, _item), do: state

  defp publish_lemma(%__MODULE__{} = state, item) do
    if state.lemmas_sent < @max_lemmas_sent and item.depth >= @min_lemma_depth and
         MapSet.size(item.lits) == 1 and
         MapSet.size(item.guards) == 0 and item.weight <= @max_lemma_weight do
      case LemmaTransfer.export(state.arena, state.steps, item.id) do
        {:ok, payload} ->
          [{pol, atom}] = MapSet.to_list(item.lits)
          {key, _vars} = LemmaTransfer.export_term(state.arena, atom)
          LemmaBus.publish(state.lemma_peers, Map.put(payload, :key, {pol, key}))
          %{state | lemmas_sent: state.lemmas_sent + 1}

        :error ->
          state
      end
    else
      state
    end
  end

  # Imported lemmas enter the passive set once the kernel has replayed their
  # derivation; the steps stay in the step map for proof reconstruction.
  defp exchange_lemmas(%__MODULE__{lemma_bus?: false} = state), do: state

  defp exchange_lemmas(%__MODULE__{} = state) do
    {peers, payloads} = LemmaBus.drain()
    state = if peers, do: %{state | lemma_peers: peers}, else: state

    Enum.reduce(payloads, state, fn payload, st ->
      key = Map.get(payload, :key)

      if st.lemmas_received >= @max_lemmas_received or MapSet.member?(st.lemma_keys, key),
        do: st,
        else: import_lemma(%{st | lemma_keys: MapSet.put(st.lemma_keys, key)}, payload)
    end)
  end

  defp import_lemma(%__MODULE__{} = state, payload) do
    {:ok, arena, steps, root, next_step, next_fvar} =
      LemmaTransfer.import(state.arena, payload, state.next_step_id, state.next_fvar_id)

    arena = Arena.sync_meta(arena)

    case ProofChecker.derive_steps(arena, steps) do
      {:ok, arena, derived} ->
        state = %{
          state
          | arena: arena,
            steps: Enum.reduce(steps, state.steps, &Map.put(&2, elem(&1, 1), &1)),
            next_step_id: next_step,
            next_fvar_id: max(state.next_fvar_id, next_fvar),
            lemmas_received: state.lemmas_received + 1
        }

        enqueue_passive(state, [clause_item(state, root, Map.fetch!(derived, root), 1)])

      {:error, _} ->
        state
    end
  end

  # Leo-III `despairSubmit`: a run that gives up with time left (incomplete
  # saturation, iteration or reduction limit) hands its clauses to the external
  # provers once more, unless a call is still open, and waits for the answers until
  # the deadline. A complete saturation is a model answer and skips this.
  defp despair(%__MODULE__{} = state, kind) do
    result = {kind, stats(state)}

    cond do
      state.cooperate == [] or state.despaired or
          not calculus_opt(state, :despair_submit, true) ->
        finish(state, result)

      kind == :saturated and elem(result, 1).complete ->
        finish(state, result)

      true ->
        state = %{state | despaired: true}
        remaining = state.deadline_ms - System.monotonic_time(:millisecond)

        state =
          if map_size(state.coop_inflight) == 0 and remaining >= @min_external_ms do
            items = coop_snapshot(state)
            clauses = Enum.map(items, & &1.lits)

            Enum.reduce(state.cooperate, state, fn {name, ext_opts}, st ->
              dispatch_external(st, name, ext_opts, items, clauses, remaining)
            end)
          else
            state
          end

        await_external(state, kind)
    end
  end

  defp await_external(%__MODULE__{coop_inflight: inflight} = state, kind)
       when map_size(inflight) == 0,
       do: finish(state, {kind, stats(state)})

  defp await_external(%__MODULE__{coop_inflight: inflight} = state, kind) do
    remaining = max(state.deadline_ms - System.monotonic_time(:millisecond), 0)

    receive do
      {:astraea_external, ref, res} when is_map_key(inflight, ref) ->
        {call, inflight} = Map.pop(inflight, ref)
        File.rm(call.file)

        case handle_external_answer(%{state | coop_inflight: inflight}, call, res) do
          {:done, result, state} -> finish(state, result)
          {:cont, state} -> await_external(state, kind)
        end
    after
      remaining -> finish(state, {:resource_out, stats(state)})
    end
  end

  defp cooperate(%__MODULE__{cooperate: []} = state), do: {:cont, state}

  defp cooperate(%__MODULE__{} = state) do
    state = maybe_dispatch_external(state)
    inflight = state.coop_inflight

    receive do
      {:astraea_external, ref, res} when is_map_key(inflight, ref) ->
        {call, inflight} = Map.pop(inflight, ref)
        File.rm(call.file)
        handle_external_answer(%{state | coop_inflight: inflight}, call, res)
    after
      0 -> {:cont, state}
    end
  end

  # With one job per prover (the default) calls go in rounds: the next snapshot is
  # only taken once every prover of the previous round has answered. With
  # `:cooperate_max_jobs` above 1 (Leo-III `ATP_MAX_JOBS`) each prover gets a new
  # snapshot while it runs fewer calls than that.
  defp maybe_dispatch_external(%__MODULE__{} = state) do
    remaining = state.deadline_ms - System.monotonic_time(:millisecond)

    free =
      cond do
        state.coop_max_jobs <= 1 and map_size(state.coop_inflight) > 0 ->
          []

        true ->
          running = Enum.frequencies_by(Map.values(state.coop_inflight), & &1.prover)

          Enum.filter(state.cooperate, fn {name, _} ->
            Map.get(running, name, 0) < state.coop_max_jobs
          end)
      end

    if free != [] and
         state.iterations - state.coop_last_dispatch >= state.coop_interval and
         remaining >= @min_external_ms do
      items = coop_snapshot(state)
      clauses = Enum.map(items, & &1.lits)

      Enum.reduce(free, %{state | coop_last_dispatch: state.iterations}, fn {name, ext_opts},
                                                                            st ->
        dispatch_external(st, name, ext_opts, items, clauses, remaining)
      end)
    else
      state
    end
  end

  # Like Leo-III (`realProblem`: `initialProblem union processed`), every call gets
  # the whole input; without it the prover only sees whatever input clauses are
  # active or among the best passive ones, and on e.g. SWW473^1 E misses the proof
  # Leo-III's call finds in under a second.
  # AVATAR components only hold under their guards, so an external refutation that
  # used them would not refute the problem.
  # The input of every call: the preprocessed formulas with their roles (items with
  # ids `{:formula, i}`), or else the input clauses.
  defp coop_init(%__MODULE__{} = state, axiom_items) do
    formulas =
      state.opts
      |> Keyword.get(:cooperate_formulas, [])
      |> Enum.with_index(fn {lits, role, cnf}, i ->
        %{id: {:formula, i}, lits: lits, guards: MapSet.new(), coop_role: role, cnf: cnf}
      end)

    %{state | coop_input: axiom_items, coop_formulas: formulas}
  end

  defp coop_snapshot(%__MODULE__{} = state) do
    passive_budget = max(state.coop_max_clauses - length(state.active), 0)

    best_passive =
      state.passive
      |> PassiveQueue.take_best(passive_budget)
      |> Enum.reject(&is_map_key(&1, :lazy))

    input = if state.coop_formulas != [], do: state.coop_formulas, else: state.coop_input

    (input ++ DiscriminationTree.values(state.units) ++ state.active ++ best_passive)
    |> Enum.uniq_by(& &1.id)
    |> Enum.filter(&(MapSet.size(&1.guards) == 0))
  end

  defp dispatch_external(%__MODULE__{} = state, name, ext_opts, items, clauses, remaining) do
    prover = Keyword.get(ext_opts, :spec, name)

    ext_opts =
      ext_opts
      |> Keyword.update(:timeout_ms, remaining, &min(&1, remaining))
      |> Keyword.put(:roles, Enum.map(items, &Map.get(&1, :coop_role, "axiom")))

    written =
      try do
        External.write_clause_problem(prover, Arena.to_elixir(state.arena), clauses, ext_opts)
      rescue
        e in ArgumentError -> {:error, Exception.message(e)}
      end

    case written do
      {:ok, file} ->
        parent = self()
        ref = make_ref()

        # Linked, so killing this prover (e.g. by `Astraea.Portfolio`) also kills the call.
        pid =
          spawn_link(fn ->
            res =
              try do
                External.run(prover, file, ext_opts)
              rescue
                e -> {:error, e}
              end

            send(parent, {:astraea_external, ref, res})
          end)

        call = %{prover: name, pid: pid, file: file, items: List.to_tuple(items)}
        %{state | coop_inflight: Map.put(state.coop_inflight, ref, call)}

      {:error, reason} ->
        log_external(state, %{prover: name, iteration: state.iterations, error: reason})
    end
  end

  defp handle_external_answer(%__MODULE__{} = state, call, {:ok, %External.Result{} = res}) do
    entry = %{
      prover: call.prover,
      iteration: state.iterations,
      clauses_sent: tuple_size(call.items),
      szs_status: res.status,
      elapsed_ms: res.elapsed_ms,
      answered_vm_ms: elem(:erlang.statistics(:wall_clock), 0)
    }

    if External.SZS.classify(res.status) == :unsat do
      core_items =
        res.proof
        |> Reconstruct.core_names()
        |> Reconstruct.clause_indices()
        |> Enum.filter(&(&1 < tuple_size(call.items)))
        |> Enum.map(&elem(call.items, &1))
        |> formulas_to_input(state)

      reconstruct_core(state, res, core_items, Map.put(entry, :core_size, length(core_items)))
    else
      {:cont, log_external(state, entry)}
    end
  end

  defp handle_external_answer(%__MODULE__{} = state, call, {:error, reason}) do
    {:cont,
     log_external(state, %{prover: call.prover, iteration: state.iterations, error: reason})}
  end

  # A formula in the core stands for its CNF among the input clauses (all input
  # clauses if none of them is left, e.g. after `drop_oversized/2`).
  defp formulas_to_input(items, %__MODULE__{} = state) do
    {formulas, clauses} = Enum.split_with(items, &match?({:formula, _}, &1.id))

    cnf =
      formulas
      |> Enum.flat_map(& &1.cnf)
      |> MapSet.new()

    own = Enum.filter(state.coop_input, &MapSet.member?(cnf, &1.lits))

    cond do
      formulas == [] -> clauses
      own == [] -> Enum.uniq_by(state.coop_input ++ clauses, & &1.id)
      true -> Enum.uniq_by(own ++ clauses, & &1.id)
    end
  end

  defp reconstruct_core(%__MODULE__{} = state, res, [], entry) do
    unverified_answer(state, res, Map.put(entry, :reconstructed, false))
  end

  defp reconstruct_core(%__MODULE__{} = state, res, core_items, entry) do
    remaining = max(state.deadline_ms - System.monotonic_time(:millisecond), 0)

    seed = %{
      steps: state.steps,
      ids: Enum.map(core_items, & &1.id),
      next_step_id: state.next_step_id,
      next_fvar_id: state.next_fvar_id
    }

    sub_opts =
      state.opts
      |> Keyword.drop([:cooperate, :seed, :guided])
      |> Keyword.merge(timeout_ms: remaining, seed: seed)

    case prove_clauses(state.arena, Enum.map(core_items, & &1.lits), sub_opts) do
      {:proved, steps, sub_stats} ->
        state = log_external(state, Map.put(entry, :reconstructed, true))

        result_stats =
          state
          |> stats()
          |> Map.merge(%{
            proof_length: sub_stats.proof_length,
            arena: sub_stats.arena,
            external_assist: Map.put(entry, :reconstructed, true)
          })

        {:done, {:proved, steps, result_stats}, state}

      other ->
        entry = Map.merge(entry, %{reconstructed: false, reconstruction: elem(other, 0)})
        unverified_answer(state, res, entry)
    end
  end

  defp unverified_answer(%__MODULE__{} = state, res, entry) do
    state = log_external(state, entry)
    if Keyword.get(state.opts, :announce_unverified, false), do: announce_unverified(res, entry)

    if Keyword.get(state.opts, :trust_external, false) do
      result_stats =
        state
        |> stats()
        |> Map.merge(%{
          prover: entry.prover,
          input: :clauses,
          szs_status: res.status,
          proof: res.proof
        })

      {:done, {:proved_external, result_stats}, state}
    else
      {:cont, state}
    end
  end

  # A comment line for benchmarks: without `:trust_external` the answer is dropped,
  # so the output would not show that the external prover had found a refutation.
  # The time is when the answer arrived (the reconstruction may take the rest of the
  # slice), counted from the start of the VM like the CLI's time limit.
  defp announce_unverified(res, entry) do
    IO.puts(
      "% Unverified external refutation: #{entry.prover} #{res.status} at #{entry.answered_vm_ms} ms " <>
        "(#{entry.core_size} core clauses, reconstruction: #{inspect(Map.get(entry, :reconstruction, :no_core))})"
    )
  end

  defp log_external(%__MODULE__{} = state, entry),
    do: %{state | coop_log: [entry | state.coop_log]}

  # Kills outstanding external calls (their MuonTrap ports close with them) and drops
  # answers that raced the kill.
  defp finish(%__MODULE__{coop_inflight: inflight}, result) do
    Enum.each(inflight, fn {ref, call} ->
      Process.unlink(call.pid)
      Process.exit(call.pid, :kill)
      File.rm(call.file)

      receive do
        {:astraea_external, ^ref, _res} -> :ok
      after
        0 -> :ok
      end
    end)

    result
  end
end
