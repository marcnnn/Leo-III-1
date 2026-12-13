# Changelog

All notable changes to Astraea are recorded here, in the style of
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Each entry names what
changed, the measured effect and the commit. Benchmark claims follow
`Notes/thesis_work_log.md`: kernel-checked proofs only, paired runs, holdout untouched.

## [Unreleased]

### Added
- `Astraea.Relevance.Features` and `scripts/astraea_relevance_data.exs`: sparse
  name-invariant walk features and name features over the arena DAG (linear in DAG
  size), and an offline extractor writing, per train-split problem, the candidate
  axioms with features, PremiseModel features, symbol sets, external-core labels and
  proof-order step groups. Not called by the prover. 1723 problems, 383 with core and
  non-core candidates (`719da594`).
- `scripts/astraea_relevance_train.exs`: baseline bi-encoder B0 (EXLA, multi-positive
  InfoNCE, goal-only and proof-order states) with a full coverage@k report against
  SInE replay, MePo replay and the PremiseModel retrained on the same split
  (`f3aaaaf2`). Full coverage within core + 8/20/32 extras added as the metric that
  matches the axiom-robustness curve (`b0e0d30c`). On 20 held-out problems, 3 seeds,
  E-core labels: core + 20 B0 with names 11-12, PremiseModel 8-9, MePo 9, SInE 7;
  core + 32 B0 11-12, PremiseModel 12, MePo 12. Not significant at this size.
- `Astraea.Relevance.Baselines` (SInE layer rank, MePo replay) and
  `Astraea.Relevance.BiEncoder` (the B0 model, training and scoring) moved out of
  `scripts/astraea_relevance_train.exs` so the bootstrap scripts share them; the
  report reproduces within the seed ranges (`eaf04c6d`).
- Bootstrap scripts for training on Astraea's own proofs (no external oracle):
  `scripts/astraea_bootstrap_split.py` (pool and test lists),
  `astraea_bootstrap_prepare.exs` (candidates, features, SInE and MePo rankings),
  `astraea_bootstrap_prove.exs` (full schedule or premise slices from a ranking,
  used-axiom extraction from the checked derivation, minimisation by re-proof; a
  saturated slice is never reported as CounterSatisfiable),
  `astraea_bootstrap_train.exs` (bi-encoder on the used sets, core + m check,
  rankings for the next round), `scripts/bootstrap/relnn_job.sbatch` (allegro micro
  arrays), and the pilot lists in `benchmarks/manifests/relevance_bootstrap_pilot_*`
  (`4bbbcbc9`).
- `scripts/bootstrap/relnn_train.sbatch`: trains a round's ranker on allegro
  `gpushort` (CPU EXLA; the login node kills processes after 600 CPU seconds)
  (`91fd2144`).

### Fixed
- Bootstrap jobs: one release process per problem reading `/dev/null` (the release
  ate the chunk list from stdin, so each task proved one problem; a problem over the
  2 GB micro cap now loses only itself), saturated slices recorded as
  `slice_saturated`, labels are the smallest used set per problem with at most 64
  axioms (a `cnf` step in the CSR115 proofs cites about 1 000 inputs).
- `BiEncoder.score_fun/2`: fixed-shape chunks and one process per problem, so EXLA
  compiles once and frees device buffers (`91fd2144`).

### Documentation
- `Notes/neural_relevance_design.md` section 6: bootstrap protocol without an external
  oracle, pilot results and cost estimate. Pilot (300 pool, 20 test, 20 s): round 0
  proves 104 of 300 (full 86, SInE slices 76, MePo slices 94), 0 test; R1 slices prove
  7 more pool problems and 1 test problem (CSR113+23), the compute control (full
  schedule, 40 s) 4 pool problems at about twice the CPU. Full run estimate 600-800
  CPU h over 4-6 rounds. Section 6.4: THF yield and the NUM^4 family as a second test
  group.
- `Notes/neural_relevance_design.md`: encoder, state query, training targets, in-loop
  uses and their correctness conditions, pre-training assessment with sources and
  licences, evaluation plan, open decisions (`6e95d6fa`). Section 3.5 on JEPA
  objectives (LLM-JEPA, LeJEPA) and pretrained transformers as offline teachers
  (`09917cb3`). Robustness verdict (Entry 028) and core + m results (`b0e0d30c`).
- `Notes/jepa_relevance_allegro_plan.md`: allegro plan, phases J0-J5 (`52ca0947`).
  Training labels come from Astraea's own proofs only, after a separate thread closes
  the gap to E (branch `astraea-e-gap`) (`7daebe02`, `b8cf7388`). J1b sized from the E-gap thread's FOF/TFF yield (Astraea 167 vs E 228 of 360 at 60 s; about 3 500 expected Astraea proofs at 20 s, about 30-45 CPU hours), plus a DAgger round 1 on the large-theory FOF problems that only E proves, preceded by model-free retries restricted to the top 16/32/64 axioms of SInE and MePo.
