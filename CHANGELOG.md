# Changelog

All notable changes to Astraea are recorded here, in the style of
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Each entry names what
changed, the measured effect and the commit. Benchmark claims follow
`Notes/thesis_work_log.md`: kernel-checked proofs only, paired runs, holdout untouched.

## [Unreleased]

### Changed
- `Prover.prove_clauses/3` raises the prover process's `min_bin_vheap_size` to 8M
  words while the given-clause loop runs and restores it afterwards (options
  `:gc_min_bin_vheap`, `:gc_min_heap`). Off-heap binaries and NIF resources made the
  default binary virtual heap overflow every few hundred KB, and each overflow forced
  a GC over the whole prover heap. Mac, `goal_standard`, fixed iteration counts,
  `+S 1:1`: ITP048^1 5813 -> 2676 ms, NUM765^4 5485 -> 2712 ms, ITP124^1 3303 ->
  2003 ms, LCL717^1 unchanged; identical searches. A larger `min_heap_size` on top
  gives 1-3 % for 3-4x memory and stays off. allegro, 1 core 60 s, paired with
  opt12b: Dev 204 vs 202 (+ITP048^1, which no opt12b run proves, +SEU705^1 noise;
  0 lost, 0 wrong), CASC-J13 244 = 244 (`81606961`, thesis log Entry 030).
- Hot-loop helpers without protocol dispatch: `few_neg_eqs?/2` (early exit),
  constant delayed-unification bounds instead of a `Keyword.merge/2` per candidate,
  `:maps.intersect/2` in `relevant_subst/2`, single-pass `flex_filter/3`, and inlined
  node access in `Terms`, `HeadIndex` and `Disagreement`. Identical searches, 0.5-3.4 %
  less wall time at fixed iterations; allegro Dev 204 = 204 and CASC-J13 244 = 244
  with identical solved sets (`f5a6c95d`, thesis log Entry 031).

### Added
- `scripts/astraea_axiom_curve.exs`: repeatable version of the Entry 021
  irrelevant-axiom experiment. Reduces a problem to the axioms cited by an
  external proof plus the k next-ranked axioms of the premise model and runs
  `goal_standard` or the 1-core schedule on it, one CSV row per (problem, k, mode)
  with status, time and given clauses per second (`23ffce5e`). Modes `goal`,
  `schedule`, `premise<N>`; `--profile` (tprof) and `--opts` for extra prover options.

### Documentation
- Thesis log Entry 028: irrelevant-axiom curve at opt12b. A single strategy loses
  proofs from about +20-32 extra axioms (Entry 021: +6-20), with a flat profile; on
  the training split 51 -> 48 / 44 / 34 / 24 proofs at +8 / +32 / +128 / no selection.
  Level queue, SOS and P1 slices give no gain. Remaining Dev gap: 7 search, 2 selection.

## Earlier work on branch `astraea`

Summarised from the commit log; details and measurements are in
`Notes/thesis_work_log.md` (Entries 024-026) and `Notes/performance_optimization_plan.md`.

- `f53221cb` opt12b: `bridge_def_map` kept on peeled Megalodon hypotheses, large/huge 1-core slice shares recalibrated.
- `58af4ad3` opt12: shared-subformula renaming, lambda lifting, hypothesis SInE seeding, non-AVATAR SInE/HO schedules.
- `563b7544` opt11: cycle-free definition extraction, goal-directed SInE/AVATAR schedules (Dev 199/300, +10/-0 vs opt10).
- `c42517dc` opt10: CdclSat 1-UIP fix, CDCL AVATAR refuter, DER, native `conj_weight`.
- `31e81490` opt9: native Rustler Huet unification, large-theory SInE burst.
- `6109e3b3` opt8: lazy clauses with 5 or more literals, deferred enqueue subsumption.
- `bcb3f77e` opt7: worker-private Rustler `NativeArena`.
- `51dddd5c` opt6: bounded discrimination trees, 60 s schedule rebalance.
- `402cef99` and earlier, opt1-opt5: clausification cache, two-phase 60 s schedule, indexing and CSR.
