# Changelog

All notable changes to this project are documented in this file.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added
- Neural relevance prototype, offline data: `Astraea.Relevance.Features` (sparse anonymous-walk and name features over the arena DAG, linear in DAG size) and `scripts/astraea_relevance_data.exs` (per train-split problem: candidate axioms with features, PremiseModel features, symbol sets, external-core labels and proof-order step groups). Not called by the prover. Extracted 1723 problems, 383 with core and non-core candidates. Branch `astraea-relevance-nn`.
- Baseline bi-encoder `scripts/astraea_relevance_train.exs` (EXLA, multi-positive InfoNCE, goal-only and proof-order states) with a full coverage@k report against SInE replay, MePo replay and the PremiseModel MLP retrained on the same split. Offline only.
- `Notes/neural_relevance_design.md`: architecture options, pre-training assessment (supervised dependency pre-training on TPTP FOF/TFF and MPTP/DeepMath first, text teachers only for the Lean export), evaluation plan and open decisions. Prototype B0 on 37 held-out problems, 3 seeds: full coverage at k = 32 for 11-12 of 20 problems with names (MePo 11, PremiseModel 11-12, SInE replay 7); anonymous-only 8-9.
- Design note section 3.5: how a JEPA objective (LLM-JEPA, LeJEPA) maps onto relevance, free paired views in ATP, a pretrained transformer as offline teacher with an Nx student, and a cheap offline test.
- `Notes/jepa_relevance_allegro_plan.md`: allegro plan for JEPA relevance (environment on scratch, view and label data, student variants A-F with 5-fold cross-validation, Bumblebee/EXLA-CUDA teacher on GTX 1080 Ti nodes, acceptance criteria, budget). Labels come from Astraea's own proofs only; closing the gap to E (separate branch `astraea-e-gap`) comes first.
- Coverage report: full coverage within core + 8/20/32 extras, the metric matching the axiom-robustness curve (Entry 028). B0 with names 11-12/20 at core + 20 vs PremiseModel 8-9, MePo 9, SInE 7. Design note and allegro plan adopt it as the primary metric.
