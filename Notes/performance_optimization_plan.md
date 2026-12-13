# Astraea Performance Optimization Log & Next Steps (`opt1`–`opt5` → `opt6`–`opt8`)

**Branch:** `astraea`  
**Last updated:** 2026-12-13  
**Related log:** `Notes/thesis_work_log.md` (Entry 024), `Notes/lambda_superposition_plan.md`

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
| **`astraea_opt5`** | **174** | **149 (100%)** | **25** | **0** | **+13 / −0 ($p = 0.000244$)** | **241.9 s (2.34×)** | **98.7 s (4.28×)** |

- **`opt5` strict dominance vs `astraea_lsup_cr` (+13 / −0):**
  `CSR133^1`, `SEV381^5`, `NUM417^1`, `NUM637^1`, `SYO068^4.020`, `PHI004^4`, `SYO515^1`, `CSR131^2`, `SWV436^3`, `SYO467^3`, `SEU761^1`, `SEU713^1`, `SEU796^1`.
- **`opt5` vs `opt3` (+2 / −1, 1.30× common wall / 1.64× hard):**
  Gained `NUM417^1` (1.02 s), `SYO515^1` (10.23 s); lost `SYO473^4` (CSA, see §5.2).
- **`opt5` vs `opt4` (+3 / −2):**
  Recovered `SEU713^1`, `SEU761^1`, `SEU796^1` (and sped up `SEU575^1` 55.8 s → 33.7 s); lost borderline `SYN052^7` (THM) and `SYO473^4` (CSA).

### 10 s `tptp_thf0_dev` (300 problems, paired) & 10 s `tptp_thf_csa_sat` (469 traps)

- **10 s Dev:** `astraea_lsup_cr` **133** → `opt1`/`opt2` **141** (+8/−0, $p = 0.00781$) → `opt3` **143–144** (+11/−0, $p = 0.00195$).
- **10 s Ablation (`opt3_ablation_10s`):** stock **144**, `--no-csr` **143** (−`SYO515^1`), `--no-delayed-unification` **142** (−`NUM637^1`, −`SYO852^1`).
- **10 s CSA/SAT (469 traps):** `opt3` **0 wrong**, `opt4` **0 wrong**, `opt5` **0 wrong** (216 GaveUp, 253 Timeout).
- **Local verification:** `mix compile --warnings-as-errors` (0 warnings), `mix test --exclude slow` (**414 passed**: 24 properties, 390 tests).

---

## 3. Summary of Completed Optimizations (`opt1`–`opt5`)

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
- **Installed releases in `~/bench/tools/`:** `astraea_lsup`, `astraea_lsup_cr` (baseline wrapper passing `--constraint-resolution`), `astraea_opt`, `astraea_opt2`, `astraea_opt3`, `astraea_opt4`, `astraea_opt5`.
- **Proven SLURM `flame_bench` parameters (24 pinned physical cores, zero resource pending):**
  - `--partition small --constraint E5-2660v3 --nodes 3 --slots 8 --mem-per-slot 2G`
  - 60 s Dev: `--timeout 60 --grace 10 --repeats 1 --walltime 01:00:00 --no-outputs` (see `~/bench/results/opt5_ab_60s/meta.json` for exact invocation).
  - 10 s CSA/SAT: `--timeout 10 --walltime 00:30:00 --no-outputs` (see `~/bench/results/opt5_csa_10s/meta.json`).
- **Existing results in `~/bench/results/`:** `opt_ab_10s`, `opt2_ab_10s`, `opt3_ab_10s`, `opt3_ab_60s`, `opt3_csa_10s`, `opt3_ablation_10s`, `opt4_ab_60s`, `opt4_csa_10s`, `opt5_ab_60s`, `opt5_csa_10s`.

---

## 5. Next Steps (`opt6` → `opt7` → `opt8`)

### Remaining Unsolved Dev Breakdown at 60 s (124 unsolved by both `opt3` & `opt4`)
- **Theorems / CAX:** `ITP` **26** (24 THM + 2 CAX), `SEU` **12**, `SEV` **11**, `NUM` **11**, `GRA` **6**, `SYO` **8** (6 timeout, 1 GaveUp `SYO533^1`, 1 CAX), `ALG` **3**, `LCL` **3**, others **9**.
- **CSA / SAT:** **34** (`SYO` 8, `GRA` 6, `SEV` 5 GaveUp, `LCL` 4, `PUZ` 3, `SYN` 3, others 5).

### `opt6` — Immediate High-ROI Fixes (Target: **176–180+ / 300**)

1. **Fix the 7–8 s exponential `@tag_eq` hang in `DiscriminationTree.retrieve/4` (`astraea/lib/astraea/engine/discrimination_tree.ex:136-168`):**
   - **Evidence:** On a 1 s timeout, `ITP104^1` ran for **7.36 s** with **92.6%** of samples stuck in `DiscriminationTree.retrieve/4` (`line 156 -> line 141 -> line 156 -> line 141 ...`). On a 0.4 s timeout, `ITP250^1` hung for **7.92 s** at iteration 55 with the exact same stacktrace; `ITP016^4` (881 ms) and `ITP016^5` (700 ms) also overshot.
   - **Root cause:** Nested `@tag_eq` terms matching patterns with `{:var, ty}` under `@tag_eq` branch $2^d$–$4^d$ times, emitting millions of duplicate `seq`s before `Enum.dedup()`.
   - **Fix (100% sound & complete):** Thread a visit `budget` (e.g., `256` or `512`) through `retrieve/5`; when `budget == 0`, call `collect_all_seqs(node, acc)` to collect all `seqs` in the current trie subtree linearly in $O(|\text{subtree}|)$ without further stack branching. Because `DiscriminationTree` is strictly a prefilter verified by `Arena.match_pattern/4`, returning a subtree superset can never miss a match and caps every lookup to `< 0.05 ms`.
   - **Companion check:** Inspect `Arena.do_match_pattern/4` (`astraea/lib/astraea/arena.ex:1085-1095`) for the same $O(2^d)$ nested `@tag_eq` backtracking on failing matches; skip redundant flips when `lp == rp` or `lt == rt`, and memoize failed `(pat_id, target_id, subst)` or bound nested flips safely.

2. **Rebalance the two borderline slices in `Astraea.Schedule` (`astraea/lib/astraea/schedule.ex:54-74`):**
   - **Evidence:** `opt5` recovered all 3 `SEU` proofs (`SEU713^1`, `SEU761^1`, `SEU796^1`) and reached 174/300, losing only two borderline cases vs `opt4`:
     - `SYO473^4` (CSA): early Phase 1 slices saturated quickly in `opt4`, so `:complete_saturation` actually needed ~9–10 s (missed at `0.7` = 7.3 s).
     - `SYN052^7` (THM): sits right at the ~2.6 s edge of `:tight_neg_select` (`0.25`).
   - **Fix:** Give per-strategy Phase 1 shares summing to the same `1.50` (`inline_prim_subst: 0.25`, `eval_reflection: 0.20`, `broad_deep_unify: 0.25`, `tight_neg_select: 0.35`, `wide_sine_weight: 0.25`, `induction: 0.20`) and Phase 2 `[{:complete_saturation, 1.05}, {:goal_standard, 1.55}, {:broad_breadth, 1.15}, {:fluid, 0.40}]` (total `5.65 <= 58.6 s`), locking in **176+ / 300 (+15+ / −0 vs baseline, +3+ / −0 vs `opt3`)**.

3. **Quick check on `Terms.rename_loose!/4` (`NUM642^4`):**
   - After `opt5`, `NUM642^4` still spent `9.2%` inclusive in `Arena.check_loose_bvar/4` called from `Terms.rename_loose!/4` (2.9% self). Sharing a single `max_loose_bvar` memo across `rename_loose!/4` removes that remaining chunk cleanly.

### `opt7` — Rustler `ResourceArc<NativeArena>` (Target: **3×–8× Throughput Leap**)

- **Why:** Post-`opt5` profiles on `SEU681^1`, `ITP048^1`, `NUM642^4`, and `SEV011^5` show **~45–55% of total CPU** is now BEAM HAMT map overhead inside `Arena` (`get_node`, `node_kbo_meta`, `intern_node`, `beta_eta_norm`, `subst_fvar`, `subst_bvar`, `check_loose_bvar`) plus ~15–20% in `Unify` (which itself spends ~75% in those same `Arena` calls). Pure Elixir is near its ~300 it/s ceiling.
- **Clean Architecture (zero risk to LCF soundness):**
  - Only 5 call sites outside `arena.ex` touch `arena.nodes`/`arena.types` directly (`prover.ex:1272,5679`, `normalization.ex:316`, `evaluator.ex:532`, `cli.ex:392`, `csr.ex:223,255,307`) — convert those to `Arena` helpers first.
  - Keep `Arena.new()` pure Elixir so `TptpLower`, `Clausifier`, ETS cache, `ProofChecker`, `Tstp`, and unit tests stay unchanged.
  - At `Prover.prove_clauses/3` entry, call `Arena.to_native(arena)` to upload the initial nodes once (~0.5 ms) into a worker-private `ResourceArc<Mutex<NativeArena>>` (`Vec<RawNode>`, `FxHashMap<RawNode, u32>`, `Vec<u32>` `norm_memo`, `Vec<i16>` `max_loose_bvar` computed in O(1) at intern time, `Vec<Option<KboMeta>>`).
  - Implement coarse-grained NIFs on `NativeArena`: `beta_eta_norm`, `subst_fvar`, `match_pattern`, `kbo_compare`, `term_weight_and_vars`, `clause_fv`, `subsumes`, `redex_positions`, `fingerprint`, and (phase 2 of `opt7`) native `Unify` (`fo_unify` + Huet search).
  - Before `ProofChecker.verify_refutation/2` and `finish/2`, call `Arena.to_elixir(state.arena)` (< 5 ms once on proof) so the **untouched pure-Elixir `ProofChecker`** certifies 100% pure-Elixir `%Arena{}` data.
  - Differential-test every native `Arena` op against pure-Elixir `Arena` with StreamData.

### `opt8` — Search Architecture & Premise Selection (for remaining `ITP`/`SEU`/`SEV`/`NUM` timeouts)

1. **Lazy Resolvents (deferred clause materialization):** `SEU681^1` has a **58:1 passive-to-active ratio** (16,163 passive clauses for 276 active, 333k arena nodes in 2 s); 98% of generated clauses are never popped. Queue lightweight inference recipes (`{rule, parent1, parent2, subst, est_weight}`) and only materialize substituted terms + kernel steps when popped from `PassiveQueue`.
2. **Tame flex-head unification cutoffs (`SEV011^5`):** `SEV011^5` hit 20,970 cutoffs in 165 iterations (127/iter, 357k nodes in 1.5 s). Investigate adaptive `unify_depth` / partner throttling or interleaved unifier streams (WP5 of `Notes/lambda_superposition_plan.md`).
3. **Multi-window SInE & re-evaluating `ClauseModel`/`PremiseModel`:** Re-test System-One guidance models once `opt6` + `opt7` lift throughput by 3×–8×.
