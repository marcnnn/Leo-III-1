# Astraea Performance Optimization Log & Next Steps (`opt1`–`opt12`)

**Branch:** `astraea`  
**Last updated:** 2026-12-13  
**Related log:** `Notes/thesis_work_log.md` (Entries 024–027), `Notes/lambda_superposition_plan.md`

---

## 1. Non-Negotiable Constraints

1. **Strict LCF soundness:** Every claimed `Theorem` / `Unsatisfiable` / `ContradictoryAxioms` MUST pass the untouched pure-Elixir micro-kernel (`Astraea.ProofChecker.verify_refutation/2`). Never alter kernel inference rules.
2. **Zero false proofs / zero false models:** Verify **0 wrong** on `tptp_thf0_dev` (60 CSA/SAT traps) and `tptp_thf_csa_sat` (469 CSA/SAT traps). Never clear `unification_cutoffs`, never drop non-redundant clauses without marking the run incomplete, and never falsely report `complete: true`.
3. **No holdout contamination:** Never inspect or benchmark `benchmarks/manifests/tptp_thf0_holdout.txt`. Evaluate only on `tptp_thf0_smoke`, `tptp_thf0_dev`, and `tptp_thf_csa_sat`.
4. **Track regressions explicitly:** Report both gained (`+`) and lost (`-`) problem lists and exact two-sided McNemar p-values on every `allegro` run.

---

## 2. Benchmark Progression (`allegro`, `small`, 24 pinned `E5-2660v3` cores)

### 60 s `tptp_thf0_dev` (300 problems: 237 THM, 53 CSA, 7 SAT, 3 CAX)

| Build | Solved | THM (`proof==True`) | CSA/SAT | Wrong | vs Baseline (`astraea_lsup_cr`) | Common Wall vs Baseline | Hard ($\ge 5$ s) Wall vs Baseline |
|---|---:|---:|---:|---:|---|---:|---:|
| `astraea_lsup_cr` (baseline) | 161 | 139 (100%) | 22 | 0 | — | 565.5 s (1.00×) | 422.1 s (1.00×) |
| `astraea_opt3` | 173 | 147 (100%) | 26 | 0 | +12 / −0 ($p = 0.000488$) | 526.6 s (1.07×) | — |
| `astraea_opt4` | 173 | 147 (100%) | 26 | 0 | +12 / −0 ($p = 0.000488$) | 259.2 s (2.18×) | 128.1 s (3.31×) |
| `astraea_opt5` | 174 | 149 (100%) | 25 | 0 | +13 / −0 ($p = 0.000244$) | 241.9 s (2.34×) | 98.7 s (4.28×) |
| `astraea_opt6` (`51dddd5`) | 176 | 150 (100%) | 26 | 0 | +15 / −0 ($p = 6.10 \times 10^{-5}$) | 215.4 s (2.63×) | 73.7 s (5.73×) |
| `astraea_opt7` (`bcb3f77e`) | 178 | 152 (100%) | 26 | 0 | +17 / −0 ($p = 1.53 \times 10^{-5}$) | 193.3 s (2.93×) | 60.6 s (6.96×) |
| `astraea_opt8` (`6109e3b3`) | 179 | 153 (100%) | 26 | 0 | +18 / −0 ($p = 7.63 \times 10^{-6}$) | 188.0 s (3.01×) | 58.1 s (7.26×) |
| `astraea_opt9` (`31e81490`) | 183 | 157 (100%) | 26 | 0 | +22 / −0 ($p = 4.77 \times 10^{-7}$) | — | — |
| `astraea_opt10` (`c42517dc`) | 189 | 163 (100%) | 26 | 0 | +28 / −0 ($p = 7.45 \times 10^{-9}$) | — | — |
| `astraea_opt11` (`563b7544`) | 199 | 173 (100%) | 26 | 0 | +38 / −0 ($p = 7.28 \times 10^{-12}$) | — | — |
| **`astraea_opt12`** (`f53221cb`) | **204** | **178 (100%)** | **26** | **0** | **+43 / −0 ($p = 2.27 \times 10^{-13}$)** | — | — |

- **`opt8` strict dominance vs `astraea_lsup_cr` (+18 / −0, $p = 7.63 \times 10^{-6}$):**
  `AGT029^1`, `CSR131^2`, `CSR133^1`, `ITP104^1`, `NUM417^1`, `NUM637^1`, `PHI004^4`, `SEU713^1`, `SEU761^1`, `SEU796^1`, `SEV381^5`, `SWV431^2`, `SWV436^3`, `SYN052^7`, `SYO068^4.020`, `SYO467^3`, `SYO473^4`, `SYO515^1`.
- **`opt8` vs `opt3` (+6 / −0, exact McNemar $p = 0.03125$, 1.68× common / 2.29× hard $\ge 5$ s):**
  Gained `AGT029^1` (10.23 s), `ITP104^1` (22.59 s), `NUM417^1` (0.95 s), `SWV431^2` (40.14 s), `SYN052^7` (9.89 s), `SYO515^1` (9.73 s); 0 lost.
- **Stepwise paired progressions on `allegro` (0 lost at every step!):**
  - `opt6` vs `opt5`: **+2 / −0** (`AGT029^1` 11.94 s, `SYO473^4` 21.22 s), $p = 0.50$, 1.05× common / 1.09× hard.
  - `opt7` vs `opt6`: **+2 / −0** (`ITP104^1` 23.52 s, `SYN052^7` 10.36 s), $p = 0.50$, 1.13× common / 1.19× hard.
  - `opt8` vs `opt7`: **+1 / −0** (`SWV431^2` 40.14 s), $p = 1.0$, 1.03× common / 1.03× hard (max slowdown across all 178 common problems: +0.18 s).

### 10 s `tptp_thf0_dev` (300 problems, paired) & 10 s `tptp_thf_csa_sat` (469 traps)

- **10 s Dev:** `astraea_lsup_cr` **133** → `opt1`/`opt2` **141** (+8/−0, $p = 0.00781$) → `opt3` **143–144** (+11/−0, $p = 0.00195$).
- **10 s Ablation (`opt3_ablation_10s`):** stock **144**, `--no-csr` **143** (−`SYO515^1`), `--no-delayed-unification` **142** (−`NUM637^1`, −`SYO852^1`).
- **10 s CSA/SAT (469 traps):** `opt3`–`opt8` all **0 / 469 wrong** and **0 crashes** (`opt8`: 219 GaveUp, 250 Timeout).
- **Local verification (`opt8`):** `mix compile --warnings-as-errors` (0 Rust/Elixir warnings), `mix test --exclude slow` (**421 passed**: 25 properties, 396 tests, in 7.4–8.2 s).

---

## 3. Summary of Completed Optimizations (`opt1`–`opt8`)

### Arena, Terms & ProofChecker
- `astraea/lib/astraea/arena.ex`:
  - `@flag_has_skolem` (`0x04`) and O(1) `has_skolem?/2`.
  - O(1) empty-subst `occurs_fvar?/4` via `kbo_meta`, `fvar_ids/2`, single-direction `kbo_compare/3` with iterator `vars_dominate?/2`.
  - Dedicated integer-keyed `norm_memo`, unchanged-child short-circuits in `beta_eta_norm`/`shift`/`subst_bvar`.
  - DAG-memoized `subst_fvar/3` with `kbo_meta` early-exit & idempotence fast path.
  - O(|DAG|) `has_loose_bvar?/3` caching per-node max escaping de Bruijn index (`check_loose_bvar_binary/5`), eliminating exponential DAG traversal on Church numerals (`NUM642^4`).
  - Ground fast path & closure-free `merge_vars/2` in `node_kbo_meta/3`; ground-pattern fast path in `match_pattern/4`; 16-tuple accumulator in `feature_vector/2`.
- `astraea/lib/astraea/calculus/terms.ex`: O(n) `rename_loose!/4` using `@flag_has_bvar`.
- `astraea/lib/astraea/proof_checker.ex`: DAG memoization & unchanged-node sharing in `replace_subterm/4` only (kernel rules untouched).

### Rustler SIMD NIF & Engine Indexes
- `astraea/native/astraea_native/src/lib.rs`, `astraea/lib/astraea/native.ex`:
  - Stack-allocated `VarDiffs` in native `kbo_cmp`.
  - Copy-on-branch `FvTableResource` Rustler SIMD backend for `FVIndex` (default `:native` under `:auto`).
  - Copy-on-branch `FpTableResource` Rustler SIMD backend for `FingerprintIndex` (default `:native` under `:auto`).
- `astraea/lib/astraea/engine/fv_index.ex` & `astraea/lib/astraea/calculus/fingerprint_index.ex`: wired native backends, compile-time lane tables, removed $O(N^2)$ binary appends, unrolled 8-lane Elixir fallback.
- `astraea/lib/astraea/engine/passive_queue.ex`: lazy tombstone deletion ($O(|\text{ids}|)$), direct tuple insertion, `:gb_sets.iterator` in `take_best/2`.
- `astraea/lib/astraea/engine/discrimination_tree.ex`: empty/singleton fast paths in `lookup/4` and empty `kids` in `retrieve/4`.
- `astraea/lib/astraea/engine/demodulator.ex`: O(|DAG|) bottom-up `max_loose_bvar` memo + `@flag_has_bvar` short-circuit in `redex_positions/2`; `kbo_meta` in `idempotent?/2`.
- `astraea/lib/astraea/engine/subsumption.ex`: O(|DAG|) polarity-independent DAG-memoized `clause_fv/2` & `term_query_fv/2` with compile-time leaf vectors and saturated `0xFFFF` arithmetic (0 per-node `put_elem/3` churn; bit-for-bit identical output).

### Unification, CSR & Prover Hot Loop
- `astraea/lib/astraea/calculus/unify.ex`:
  - Exact FO + rigid/bare-variable arrow-typed syntactic unification fast path (`fo_unify/3` + `resolve_fo_subst/2`) falling back to `huet_unifiers/4` (verified by 500-run StreamData differential property tests).
  - Bounded delayed unification `unifiers_with_constraints/4` (WP1 depth-cutoff constraints + WP2 non-pattern flex-flex constraints), fused `close_flex_flex_step_checked/3` eliminating duplicate `Terms.instantiate`/`spine`/`pattern_indices`, O(1) counters, bitmask `pattern_indices`, fast bypass when constraints disabled.
- `astraea/lib/astraea/engine/csr.ex` *(new)*: non-unit Contextual Simplify-Reflect (up to 5 literals, exact AVATAR guard subset check, idempotent matching, emitted via untouched `:subst` + `:resolve` kernel steps).
- `astraea/lib/astraea/prover.ex`, `astraea/lib/astraea/cli.ex`:
  - Discount-loop passive demodulation deferral; dropped redundant passive backward subsumption (`passive_index`) with `{prev_slot, prev_taken}` queue restoration + pre-simplification `forward_subsumed?` in `given_clause_step/1`.
  - Upgraded `state.units` to `DiscriminationTree`; indexed `try_constraint_resolution` via `active_by_head`.
  - Cached active metadata (`eligible`, `atom_fps`, `paramod_sides`, `subterms`, `skipped_flex`); O(1) AVATAR `sat_var_by_atom`; ground-clause fast path in `canonical_clause_sig/2`; 0/1/2-literal fast paths in `clause_item/5`; deferred `:subst`/`:lift_bool` aux step creation; early KBO check #1 in `paramod_with/5`; unpacked hot `state.opts` into struct fields.
  - O(1) LCF-certified reflexive unit refutation (`try_immediate_reflexive_refutation/2`) before `drop_oversized/2` (solves `NUM417^1`).
  - Wired forward + bounded backward CSR (`max 64` candidates), bounded delayed unification (`max_constraints: 1, max_constrained: 1`), subterm-orientation fix in `resolve_with_constraints/2`, and zero-allocation `fast_unifiable?/4` replacing 2× `FingerprintIndex.fingerprint/2` in `try_immediate_eq_resolution/2`.
  - Added `--no-csr` and `--no-delayed-unification` CLI flags.

### Startup, Portfolio & Schedule
- `astraea/rel/astraea`, `astraea/mix.exs`: direct `erl` + `start_clean` (`-mode interactive`, `+hms 65536`), `rustler`/`benchee` `runtime: false` (cut CLI startup 0.64 s → 0.42 s on `allegro`, 0.36 s → 0.18 s on Mac).
- `astraea/lib/astraea/portfolio.ex`, `astraea/lib/astraea/schedule.ex`: single-flight per-key ETS clausification caching across parallel workers and schedule slices; `model_probe: false` after slice 1; two-phase 1-core schedule for `timeout_ms > 15_000`.

---

## 4. `allegro` Build & Benchmark Recipe

- **Host:** `allegro.i` (`allegro.imp.fu-berlin.de`), TPTP at `~/bench/tptp/TPTP-v9.3.1` (export `TPTP=~/bench/tptp/TPTP-v9.3.1` for single-problem CLI runs).
- **Remote build env:** `/tmp/marcni-build/{rustup,cargo,astraea_opt}` (note: tmpfs, recreate rustup if cleared on reboot):
  ```bash
  export PATH="/tmp/marcni-build/cargo/bin:$PATH"
  export RUSTUP_HOME="/tmp/marcni-build/rustup"
  export CARGO_HOME="/tmp/marcni-build/cargo"
  MIX_ENV=prod mix release --overwrite
  ```
- **Installed releases in `~/bench/tools/`:** `astraea_lsup`, `astraea_lsup_cr`, `astraea_opt3`, `astraea_opt10`, `astraea_opt11`, `astraea_opt12` (older intermediate `opt`..`opt9` pruned to stay within NFS quota).
- **Proven SLURM `flame_bench` parameters (24 pinned physical cores, zero resource pending):**
  - `--partition small --constraint E5-2660v3 --nodes 3 --slots 8 --mem-per-slot 2G`
  - 60 s Dev: `--timeout 60 --grace 10 --repeats 1 --walltime 01:00:00 --no-outputs` (see `~/bench/results/opt12b_ab_60s/meta.json` for exact invocation).
  - 10 s CSA/SAT: `--timeout 10 --walltime 00:30:00 --no-outputs` (see `~/bench/results/opt12b_csa_10s/meta.json`).
  - 60 s CASC-J13 (400 problems): `~/bench/results/opt12b_casc_60s`.
- **Existing results in `~/bench/results/`:** `opt_ab_10s`..`opt11b_ab_60s`, `opt11_casc_60s`, `opt12_ab_60s`, `opt12b_ab_60s`, `opt12b_csa_10s`, `opt12b_casc_60s`.

---

## 5. Completed `opt6`–`opt8` & Next Steps (`opt9+`)

### Completed in `opt6` (`51dddd5` → **176 / 300**)
- **Bounded `DiscriminationTree.retrieve/5` (`@retrieve_budget 512`):** eliminates the 7–8 s exponential `@tag_eq` hang on `ITP104^1` / `ITP250^1` via 100% sound & complete linear subtree fallback (`collect_all_seqs/2`). Companion `@match_eq_flip_depth 8` and redundant-flip guard in `Arena.do_match_pattern/5`.
- **O(1) 5-bit saturating `loose_depth` flags in `Arena` (`flags` bits 3..7, 0..31):** O(1) `has_loose_bvar?`, `occurs_bvar?`, `shift`, `subst_bvar`, `Demodulator.redex_positions`, and `Terms.rename_loose!` for depth `< 30` (eliminated 9.2% `check_loose_bvar` on `NUM642^4`).
- **60 s schedule rebalance (`schedule.ex`):** Phase 1 `:tight_neg_select` 0.35 (`:eval_reflection` & `:induction` 0.20); Phase 2 `:complete_saturation` 1.05, `:goal_standard` 1.55, `:broad_breadth` 1.15, `:fluid` 0.40 (total `5.65`).

### Completed in `opt7` (`bcb3f77e` → **178 / 300**)
- **Worker-private Rustler `ResourceArc<Mutex<NativeArena>>` (`native/astraea_native/src/arena.rs`, 0 new Cargo deps):** contiguous `Vec<ArenaNode>`, `FxHashMap`, array-indexed `norm_memo` & lazy `kbo_meta`. Uploaded once via `Arena.to_native/1` at `Prover.prove_clauses/3` entry and exported back to pure-Elixir `%Arena{}` via `Arena.to_elixir/1` before `ProofChecker.verify_refutation/2` (`proof_checker.ex` untouched).
- **100% iterative explicit heap-stack traversals** across all deep-term NIFs (eliminating BEAM ~1 MB thread-stack overflows on depth-12,335 chains like `NUM417^1`; verified by depth-15,000 chain test and 150-run StreamData differential property tests in `test/astraea/native_arena_test.exs`), plus `consume_timeslice(env, 1)` on coarse-grained NIFs.
- Local throughput lifted 1.32×–1.98× (`SEU681^1` 386→766 iters, `SEV011^5` 161→318 iters in 1.5 s).

### Completed in `opt8` (`6109e3b3` → **179 / 300**)
- **Lazy resolvents & paramodulants (`lazy_resolvents: true, lazy_min_lits: 5`):** defers materialization of guardless $\ge 5$-literal resolvents and paramodulants until popped from `PassiveQueue`, keeping $\le 4$-literal clauses eager (preserving immediate unit simplification, demodulation, and `try_immediate_eq_resolution`), disabled under `avatar: true` (so unguarded multi-literal clauses split eagerly via AVATAR) and disabled on `:complete_saturation` (where saturation must pop all passive clauses anyway).
- **Deferred enqueue-time forward subsumption (`enqueue_subsumption: false`):** skips redundant batch `FVIndex.subsumers_batch` + `subsumed_by_any?` on the ~97% of passive clauses that are never popped, relying on `process_given`'s pop-time `forward_subsumed?` (with `{prev_slot, prev_taken}` restoration).
- **Adaptive flex-head unification cutoff throttling (`unify_cutoff_throttle: 96`):** throttles remaining unification calls within a single pathological iteration once it reaches 96 cutoffs without perturbing normal iterations.
- Local speedups vs `opt7`: `SEU760^1` 2.89×, `SEU713^1` 2.70×, `SYN052^7` 2.04×, `SEU742^2` 1.88×, `SEU761^1` 1.51×, `SEV011^5` +116% active / `SEU681^1` +67% active in 1.5 s.

### Completed in `opt9` (`31e81490` → **183 / 300**)
- **Native Rustler Huet pre-unification (`native/astraea_native/src/unify.rs`):** `nif_arena_unify` and `nif_arena_unify_with_constraints` directly over `NativeArena` (fused FO fast path, 100% iterative, 0 new Cargo deps), plus `Arena.sync_meta` type/symbol gap fix and `rigid_bvar_escape?` `@tag_bvar` fix.
- **Large-theory true Hoder–Voronkov `Astraea.Sine` burst slices (`schedule.ex`):** prepended `:sine_tight_10` (`"1.0;20;2"`) and `:sine_med_15` (`"1.5;60;3"`) for `axiom_count > 60`.
- **Prover loop micro-optimizations (`prover.ex`):** tail-recursive `each_inference` checking `past_deadline?` every 16 items and `any_parent_in_map?/2`.

### Completed in `opt10` (`c42517dc` → **189 / 300**, +10/−0 vs `opt8` $p = 0.00195$)
- **Fixed pre-existing `CdclSat.analyze_conflict/2` 1-UIP bug (`cdcl_sat.ex`):** compute `resolve_1_uip` first, place the unique `current_level` asserting literal at index 0, and compute `backtrack_level` from `lower` (eliminating false `:unsat` / `:avatar_unchecked` on satisfiable AVATAR SAT states).
- **Proof-producing 1-UIP CDCL propositional AVATAR refuter (`avatar.ex`):** replaces Davis-Putnam-first in `resolve_propositional_unsat/2` with 1-UIP CDCL emitting pure `:resolve` kernel steps (with Davis-Putnam fallback), plus AVATAR complementary unit exclusion.
- **Cross-component AVATAR reduction with `locked_reduced` (`prover.ex`, `demodulator.ex`):** enables unit simplification, CSR, forward/backward subsumption, and demodulation across active AVATAR components in the current SAT model, locking reduced originals under `extra_guards` and restoring them on SAT model flips.
- **Miniscoped Plaisted–Greenbaum Tseitin renaming (`clausifier.ex`):** parameterizes `def_<hash>` only by variables shared with sibling disjunction branches (`ctx_vars`), universally closing local variables inside the definition hash so independent branches get 0-ary `$o` splitting atoms (`SYO069^4.001` 198 ms, `SYO069^4.002` 4.5 s).
- **Eager in-place Destructive Equality Resolution (DER) (`prover.ex`):** eagerly simplifies `X != t | C` to `C[X := t]` via `:subst` + `:refl` + `:resolve`.
- **Higher-order choice & Boolean-domain extensionality (`choice.ex`, `prover.ex`):** binary curried Hilbert choice (`SYO533^1` 7 ms), functional Hilbert choice (`LCL728^5` 1 ms), Skolem-free `$o > T` Boolean-domain extensionality (`SYO505^1` 15 ms), and `resolve_with_constraints/2` early halt.
- **Native Rustler memoized conjecture-relative symbol weight (`arena.rs`, `prover.ex`):** `nif_arena_set_conj_syms` / `nif_arena_clause_conj_weight` (`conj_weight: 4`, 20–34% wall speedup on large theories).

### Completed in `opt11` (`563b7544` → **199 / 300 Dev**, **217 / 400 CASC-J13**)
- **Cycle-free `Clausifier.extract_definitions` (`clausifier.ex`):** iterative leaf-peeling cycle removal drops mutually recursive equivalence pairs (`A <-> B`, e.g., `ord_less_nat <-> ord_less_eq_nat` in Sledgehammer ITP problems) back to axioms instead of 6-level cyclic unfolding.
- **Top-level conjecture implication peeling (`clausifier.ex`):** peels `H1 => (H2 => ... => G)` into `:hypothesis` axioms (preprocessed with `bridge_def_map`) + actual conjecture `G` when true `SInE` (`:sine != nil`) or `:peel_conjecture` is active, unlocking Megalodon/SEU problems (`SEU763^1` 1.21 s, `SEU734^1` 5.45 s, `SEU681^1` 6.63 s, `SEU705^1` 7.16 s) with zero regressions on `SEU760^1`/`SEU761^1`.
- **Configurable `max_unfolded_size` with beta-small definition promotion (`clausifier.ex`, `prover.ex`, `portfolio.ex`):** keeps huge object definitions (`nat`, `plus`) opaque while promoting definitions like `n_is = e_is @ nat` that beta-reduce below `max_unfolded_size` (`^X, Y: X = Y`), unlocking `NUM642^4` (3.88 s) and `NUM668^4` (3.52 s).
- **Goal-directed large-theory SInE/AVATAR schedules (`schedule.ex`):** added `:sine_goal_med` (`sine: "1.5;60;3", max_unfolded_size: 60, avatar: true, pick_ratio: [goal: 4, score: 2, age: 1]`) and `:sine_goal_av` (`sine: "2.0;200;4", unfold: :formulas, avatar: true, literal_selection: :neg_max, renaming: true, pick_ratio: [goal: 4, score: 2, age: 1]`), plus upgraded short-timeout and multi-core (`cores >= 2`) strategy ordering.
- **Bounded `Tstp.origins/3` (`tstp.ex`):** filters candidate clauses by leaf literal count and atom tree size with early stop and 2 s budget, cutting `NUM668^4` TSTP rendering from >68 s (`exit=124`) to **79 ms** (860× faster).

### Completed in `opt12` (`58af4ad3`, `f53221cb` → **204 / 300 Dev**, **244 / 400 CASC-J13**)
- **Hypothesis & assumption SInE/RelevanceFilter seeding (`sine.ex`, `relevance_filter.ex`, `clausifier.ex`):** added `"hypothesis"` and `"assumption"` to `@seed_roles` so TPTP hypothesis axioms (e.g. `ITP143^1`) are never dropped; peeled conjecture chains `> 8` receive role `"peeled_hypothesis"` so SInE still filters 200-lemma Megalodon implication chains while `bridge_def_map` preprocessing is preserved (`SEU705^1`).
- **Pointwise `unfold: :none` & `unfold: :formulas` + `:max_unfolded_size` (`clausifier.ex`, `tstp.ex`, `portfolio.ex`):** `unfold: :none` converts `c = ^[X]: b` to pointwise `![X]: c @ X = b` (`lambda_to_forall`) without destructive inlining (`SEU704^1`, `ITP048^1`); `unfold: :formulas` combined with `max_unfolded_size: 12` always expands `$o` lemma definitions plus tiny alias combinators (`breln1`) while keeping heavy combinators opaque (`SEU768^1`). Fixed missing `:max_unfolded_size` in `Portfolio.clausify_key/1`.
- **Dual-polarity shared quantified subformula renaming (`rename_shared: true`, `clausifier.ex`):** 3-pass acyclic renaming replaces repeated quantified subformulas with content-addressed `sub_<hash>` predicates and bidirectional defining axioms (`SEV212^5` in 2.10 s, `SYO067^4.002` in 1.12 s).
- **Content-addressed lambda lifting (`lift_lambdas: true`, `clausifier.ex`):** lifts nested lambdas to `lam_<hash>` + pointwise defining clauses (2×–7.9× throughput boost on lambda-heavy `NUM`/`SEU`/`ITP` problems).
- **Variable-isolated reverse unit simplification, opt-in 2-literal UR-resolution, & partial-application rigid-flex matching (`prover.ex`):** eliminates variable-isolated literals via matching opposite-polarity units and extends `flex_ok?/3` to rigid partial applications.
- **Non-AVATAR SInE & HO schedules (`schedule.ex`):** added `:sine_no_unfold`, `:sine_form_ll`, `:sine_wide_no_unfold`, `:nosine_no_unfold` (for `axiom_count > 1000`), `:rename_shared_neg`, and `:unord_ren_ho` (`SEV011^5` in 4.00 s).

### Standing After `opt12` (1 Core 60 s Stock, 100% LCF-Verified, 0 Wrong)
- **`tptp_thf0_dev` (300 problems):** **204 / 300** (**178 / 240 THM [178/178 LCF]** + **26 / 60 CSA/SAT**, **0 wrong**, **0 errors**): **+5 / −0** vs `opt11` ($p = 0.0625$), **+15 / −0** vs `opt10` ($p = 6.10 \times 10^{-5}$), **+25 / −0** vs `opt8` ($p = 5.96 \times 10^{-8}$), **+31 / −0** vs `opt3` ($p = 9.31 \times 10^{-10}$), **+43 / −0** vs baseline `astraea_lsup_cr` ($p = 2.27 \times 10^{-13}$). Strictly beats **Vampire 5.1.0 1c** (173 THM) and **E-HO 3.5.1 1c** (172 THM) on both THM and Total, strictly beats **E-HO 3.5.1 4c** on valid THM (178 vs 177; E-HO's 5 `GRA` wins stem from an unsound `dynamic_cnf` bug on `<~>`) and Total (204 vs 182), and trails **Vampire 5.1.0 4c** by only 5 THM (178 vs 183) while leading by +21 on Total (204 vs 183) using a single core.
- **`tptp_thf_csa_sat` (469 traps, 10 s):** **0 / 469 wrong**, **0 errors**.
- **`casc_j13_manifest` (400 problems, 60 s 1c stock):** **244 / 400** (**244/244 LCF-verified**, **0 wrong**, **0 errors**): **+27 / −0** vs `opt11` ($p = 1.49 \times 10^{-8}$), **+97** (+66.0%) over `astraea_v2` stock (147), **+127** over Leo-III 1.8.1 stock (117), **+84** over official CASC-J13 multi-core Leo-III 1.8.0 (160), and **+63** over `astraea_v2 + E` trusted (181).

### Next Opportunities (`opt13+`)
1. **Multi-core (4c / 8c) & cooperative `+E` LCF-verified runs** on Dev and CASC-J13 (`opt12` already has multi-core schedules upgraded with the new strategies).
2. **KBO symbol precedence & goal-directed literal selection** (`ITP129^1`, `ITP143^1`, `NUM689^4`, `NUM765^4`, `SEV141^5`, `SWX`).
3. **Finite-type / Ramsey SAT encoding (`GRA` 0/22 on CASC-J13)** for small Boolean types (`$o > $o`, `($o > $o) > $o`).
