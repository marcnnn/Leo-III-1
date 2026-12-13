# Changelog

All notable changes to this project are documented in this file.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added
- Neural relevance prototype, offline data: `Astraea.Relevance.Features` (sparse anonymous-walk and name features over the arena DAG, linear in DAG size) and `scripts/astraea_relevance_data.exs` (per train-split problem: candidate axioms with features, PremiseModel features, symbol sets, external-core labels and proof-order step groups). Not called by the prover. Extracted 1723 problems, 383 with core and non-core candidates. Branch `astraea-relevance-nn`.
- Baseline bi-encoder `scripts/astraea_relevance_train.exs` (EXLA, multi-positive InfoNCE, goal-only and proof-order states) with a full coverage@k report against SInE replay, MePo replay and the PremiseModel MLP retrained on the same split. Offline only.
