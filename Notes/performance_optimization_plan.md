# Astraea Performance Optimization Log & Next Steps (`opt1`–`opt8` → `opt9+`)

**Branch:** `astraea`  
**Last updated:** 2026-12-13  
**Related log:** `Notes/thesis_work_log.md` (Entries 024–025), `Notes/lambda_superposition_plan.md`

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
| **`astraea_opt8`** (`6109e3b3`) | **179** | **153 (100%)** | **26** | **0** | **+18 / −0 ($p = 7.63 \times 10^{-6}$)** | **188.0 s (3.01×)** | **58.1 s (7.26×)** |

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
- **Installed releases in `~/bench/tools/`:** `astraea_lsup`, `astraea_lsup_cr` (baseline wrapper passing `--constraint-resolution`), `astraea_opt`, `astraea_opt2`, `astraea_opt3`, `astraea_opt4`, `astraea_opt5`, `astraea_opt6`, `astraea_opt7`, `astraea_opt8`.
- **Proven SLURM `flame_bench` parameters (24 pinned physical cores, zero resource pending):**
  - `--partition small --constraint E5-2660v3 --nodes 3 --slots 8 --mem-per-slot 2G`
  - 60 s Dev: `--timeout 60 --grace 10 --repeats 1 --walltime 01:00:00 --no-outputs` (see `~/bench/results/opt8b_ab_60s/meta.json` for exact invocation).
  - 10 s CSA/SAT: `--timeout 10 --walltime 00:30:00 --no-outputs` (see `~/bench/results/opt8b_csa_10s/meta.json`).
- **Existing results in `~/bench/results/`:** `opt_ab_10s`, `opt2_ab_10s`, `opt3_ab_10s`, `opt3_ab_60s`, `opt3_csa_10s`, `opt3_ablation_10s`, `opt4_ab_60s`, `opt4_csa_10s`, `opt5_ab_60s`, `opt5_csa_10s`, `opt6_ab_60s`, `opt6_csa_10s`, `opt7b_ab_60s`, `opt7b_csa_10s`, `opt8_ab_60s`, `opt8_csa_10s`, `opt8b_ab_60s`, `opt8b_csa_10s`.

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

### Remaining Unsolved Dev Breakdown at 60 s (121 unsolved by `opt8`)
- **Theorems / CAX (87):** `ITP` **25**, `SEU` **12**, `NUM` **11**, `SEV` **11**, `SYO` **8**, `GRA` **6**, `ALG` **3**, `LCL` **3**, `SWV` **1**, others **7**.
- **CSA / SAT (34):** `SYO` 9, `GRA` 6, `LCL` 5, `SEV` 5, `PUZ` 3, `SYN` 3, others 3.

### Next Opportunities (`opt9+`)
1. **Native Rustler `Unify` (Huet pre-unification) & `Subsumption` hot loop:** Move Huet pre-unification search (`Calculus.Unify`) directly onto `NativeArena` inside Rust to eliminate per-step BEAM↔NIF boundary crossings on heavy flex-head problems (`SEV011^5`, `NUM642^4`, `ITP048^1`).
2. **Multi-window SInE & re-evaluating `ClauseModel`/`PremiseModel`:** Many remaining unsolved `ITP`/`CSR`/`SEU`/`NUM` theorems have 200–28,960 axioms (`ITP016^4` 28,960, `ITP023^5` 17,623, `ITP016^5` 12,177, `CSR151^3` 3,578, `ITP003^5` 1,475); re-evaluate System-One `PremiseModel`/`ClauseModel` and multi-window SInE now that search throughput is 3×–7× faster than baseline.
3. **Calculus completeness gaps on remaining `SYO`/`SEV`/`GRA` problems:** Quantified Boolean-argument hoisting (`SYO016^1`), deeper primitive substitution / choice / Boolean case analysis, and faster finite-model / saturation engines for the 34 remaining CSA/SAT problems.
