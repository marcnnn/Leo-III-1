# Changelog

All notable changes to Astraea are recorded here, in the style of
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Each entry names what
changed, the measured effect and the commit. Benchmark claims follow
`Notes/thesis_work_log.md`: kernel-checked proofs only, paired runs, holdout untouched.

## [Unreleased]

### Added
- `scripts/astraea_axiom_curve.exs`: repeatable version of the Entry 021
  irrelevant-axiom experiment. Reduces a problem to the axioms cited by an
  external proof plus the k next-ranked axioms of the premise model and runs
  `goal_standard` or the 1-core schedule on it, one CSV row per (problem, k, mode)
  with status, time and given clauses per second (`23ffce5e`). Modes `goal`,
  `schedule`, `premise<N>`; `--profile` (tprof) and `--opts` for extra prover options.
- E-gap analysis tooling (branch `astraea-e-gap`): `scripts/fof_tff_catalog.py`
  (TPTP FOF/TFF catalog from headers and a seeded sample outside every evaluation
  manifest and its base names), `scripts/egap_run_slurm.sh` (Astraea, E, E-HO on the
  allegro `micro` partition, one JSON line per run), `scripts/egap_report.py`
  (solved counts, discordant problems, time quantiles, failure classes) and
  `scripts/egap_oracle.exs` (oracle-axiom triage for any TPTP dialect: schedule on
  the full and the E-core problem, and every wide strategy alone on the core).
- `scripts/egap_run_local.sh` (pinned parallel runs on a shared workstation),
  `scripts/egap_strategy.exs` (one strategy alone through release `eval`, also the
  ordered/`neg_max` and limit-free `goal_standard` variants) and
  `scripts/egap_rules.py` (E inference-rule enrichment in E-only vs common proofs).

### Documentation
- Thesis log Entry 029 (branch `astraea-e-gap`): where opt12b trails E. First FOF/TFF
  yield on 360 non-manifest problems: Astraea 167, E 3.6.2 228 (FOF 112/173, TF0 44/53,
  TF0 with arithmetic 11/2), 0 wrong. THF train split (600): Astraea 508, E-HO 536.
  CASC-J13 on armix: 217 vs 265. Oracle triage: the FOF gap is mostly premise selection
  in large theories, then first-order search; NUM...^4 is the largest THF E-only family
  (selection among ~200 formulas). Ranked levers; an ordered `neg_max` slice and
  superposition from 3+-literal equation clauses under ordering are worth +2 Dev and
  +7-9 FOF misses in single-strategy runs (not implemented, need the user's go-ahead).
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
