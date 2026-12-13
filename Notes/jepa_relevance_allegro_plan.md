# JEPA relevance on allegro: training and test plan

Status: plan, 2026-12-13, branch `astraea-relevance-nn`. The idea and the references are in `Notes/neural_relevance_design.md` section 3.5. Everything below is offline (no prover change) until phase J5, which needs the user's go-ahead.

## The idea in one paragraph

Axiom relevance is a JEPA problem: a predictor maps the embedding of the proof state to the embedding of the axiom the proof needs. A JEPA objective (Huang, LeCun, Balestriero, LLM-JEPA, arXiv 2509.14252) trains this in embedding space on paired views. SIGReg (Balestriero and LeCun, LeJEPA, arXiv 2511.08544) keeps that space from collapsing without negatives or teacher-student tricks. ATP has free paired views (formula and its clauses; goal and the axioms its proof used; anonymised and named statement; parents and conclusion). A pretrained transformer enters as an offline teacher whose embedding space a small Nx structural encoder learns to predict. Only the Nx encoder runs in the prover.

## What allegro offers (checked 2026-12-13)

| Resource | What | Notes |
|---|---|---|
| `small` | 5 × E5-2690v4 (56 cores, 128 GB), 10 × E5-2660v3 (40, 128 GB), others; 2 days max | the opt agent's `flame_bench` jobs run here (job 175789 was pending on resources) |
| `micro` | same nodes, 1 h max | short CPU jobs |
| `gpu` / `gpusmall` | 4 × GTX 1080 Ti (11 GB) per node, 4 × RTX A5000 (24 GB) per node, 16 cores, 92 GB | 7 1080 Ti nodes idle; A5000 nodes mostly allocated or reserved |
| `/data/scratch/marcni` | Ceph, works again | relnn data in `relnn/`; existing `mix-cache` (Nx, EXLA 1.0, Axon, Bumblebee), `cuda-12.5`, `llmc/models` (Qwen2.5 0.5B/14B/72B, from another session: do not delete) |
| home | 25.1 GB used, soft limit 20 GB, 6 days grace | write nothing there; EXLA caches go to scratch |
| tools | `~/bench/tools/eprover`, `eprover_ho`, Astraea release `astraea_opt12` | E only for the J0 gap comparison; the release for extraction (`bin/astraea_release eval`) and for J1b labels |

Rules: the opt agent has priority on `small`. Check `squeue` before every submission. Use at most 16 cores on `small`, `--nice=1000`, and prefer `micro` and the GPU partitions. Tell the opt thread before any job longer than an hour.

## Environment (login node, once)

```bash
R=/data/scratch/marcni/relnn
export MIX_HOME=$R/env/mix HEX_HOME=$R/env/hex MIX_INSTALL_DIR=$R/env/mix-install \
       XLA_CACHE_DIR=$R/env/xla TPTP=$R/tptp
# code: a snapshot of the branch, never a working copy
git archive --format=tar astraea-relevance-nn | ssh allegro.i "mkdir -p $R/repo-<sha> && tar x -C $R/repo-<sha>"
# prewarm Mix.install on the login node so array tasks don't race (allegro-flame-bench memory)
elixir -e 'Mix.install([{:nx, "~> 1.0"}, {:exla, "~> 1.0"}])'                       # CPU
XLA_TARGET=cuda12 elixir -e 'Mix.install([{:nx, "~> 1.0"}, {:exla, "~> 1.0"}, {:axon, "~> 0.7"}, {:bumblebee, "~> 0.6"}])'  # GPU, own MIX_INSTALL_DIR
```

To check: whether the CUDA EXLA build in `~/.cache/xla` matches the 1080 Ti driver; reuse it by copying to scratch, not by pointing into home.

## Phases

### J1 Data (CPU)

| Step | Script | Input | Output | Cost |
|---|---|---|---|---|
| J1a views | new `scripts/astraea_relevance_views.exs` | TPTP THF + FOF + TFF problems outside every evaluation manifest (about 5.3 k THF, 9.4 k FOF, 3.8 k TFF in v9.3.1; same exclusion rule as `make_train_split.py`) | per axiom: features of the formula and of its clauses (clausify a copy of the problem with that axiom alone; check that `Clausifier.clausify_with_info` keeps the clause-to-axiom link) | about 18 k problems; extraction ran at 1848 problems in a few minutes on 8 login cores, so one `small` job of 16 cores for under an hour |
| J1b labels | Astraea release (`bin/astraea -t 20 -p`, the 1-core schedule) only | the eligible FOF/TFF population of the J0 sample (6526 FOF, 265 TF0, 1302 TF0 with arithmetic; Theorem/Unsatisfiable, rating < 1, outside every manifest and base name) plus the THF train split | Astraea's TSTP proofs name their inputs with `file(Problem, Name)`, so `astraea_relevance_data.exs` reads them unchanged | J0 measured 47% (FOF), 55% (TF0), 28% (TF0 arithmetic) at 60 s; expected about 3 500 proofs. 113 of 167 sample proofs took at most 1 s and 148 at most 10 s, so 20 s loses little: about 8 100 × 20 s ≤ 45 CPU hours, in practice about 30. Array job on `micro` in 1 h chunks; 2 GB per slot caps 7 of 360 sample runs, so give 3 GB |
| J1c Mizar | MPTP2078 bushy and chainy, DeepMath | github.com/JUrban/MPTP2078, github.com/JUrban/deepmath | same extractor | download small; GPL-3.0 / CC-BY-SA, needs the user's OK (open decision 4 of the design note) |

The TPTP subset is copied from armix (8.5 GB in all; only the FOF/TFF/THF problems and their includes go to scratch), as was done for the THF train split.

Labels come from Astraea only (user decision, 2026-12-13):
- **Same calculus.** Labels should say which axioms *Astraea* can use. In Entry 021, 358 of 1651 E cores timed out when Astraea re-proved them.
- **State data.** Only Astraea runs give the in-loop data (given clauses, ancestor axioms) once the trace extension is approved.
- **Checked and Elixir-first.** Every proof passes the LCF ProofChecker; no external prover in the pipeline.
- **Cost of the choice:** problems Astraea cannot prove give no labels, and those are where guidance should help most. So the gap to E is closed first (J0), and later DAgger-style rounds (train, re-run Astraea with the model, add the new proofs) widen the set.

### J0 Prerequisite: close the gap to E (first numbers in)

A separate thread (branch `astraea-e-gap`) ranks what to fix in Astraea to close the gap to E. Its FOF/TFF yield on 360 sampled problems, opt12b (47270b6c) vs E 3.6.2 `--auto-schedule=1`, 1 core 60 s, allegro `micro`, 0 wrong, every Astraea proof LCF-checked (data: allegro `/data/scratch/marcni/egap/fo360_60s`):

| Class (eligible population) | n | Astraea | E | union |
|---|---:|---:|---:|---:|
| FOF (6526) | 240 | 112 (47%) | 173 (72%) | 176 |
| TF0 without arithmetic (265) | 80 | 44 (55%) | 53 (66%) | 53 |
| TF0 with arithmetic (1302) | 40 | 11 (28%) | 2 | 12 |
| total | 360 | 167 | 228 | 241 |

The 74 E-only problems (40 triaged so far) are mostly premise selection in large FOF theories (7k-12k axioms; with E's core most are proved at once), then the clause limits of the main strategies (`max_clause_weight` 60, `max_clause_lits` 8), then equational FO search (REL, LAT, KLE, RNG).

Consequence: with Astraea-only labels the problems a relevance model should help most (large FOF theories) produce no labels in round 0. This is the case for DAgger rounds: train on the ~3 500 Astraea proofs, use the model as Astraea's premise ranker on the unsolved large-theory problems, add the new proofs, retrain. Round 1 is the first real end-to-end test of the model, and it uses no E data. Before round 1, a cheap round 0b recovers some of these without any model: retry the unsolved large-theory problems with Astraea restricted to the top N axioms of SInE and of MePo (N = 16, 32, 64; same budget split across the slices). The proofs are still Astraea's own, so they are valid labels. The THF train-split yield (600 problems, Astraea vs E-HO) is still running in J0.

J1b starts with the build that includes J0's fixes.

### J2 Student variants (CPU, EXLA)

Extend `scripts/astraea_relevance_train.exs` with:
- `--jepa-views DIR --jepa-weight λ`: auxiliary loss, cosine distance between Pred(Enc(formula)) and Enc(clauses), with Pred a one-hidden-layer MLP.
- `--sigreg λ_s`: SIGReg on the batch of embeddings (random 1-D projections, Epps-Pulley statistic against N(0,1); about 50 lines in `defn` per LeJEPA).
- `--objective infonce|jepa`: InfoNCE with negatives (current) or JEPA regression goal → premise embedding with SIGReg and no negatives.
- `--pretrain DIR --epochs-pre N`: train on J1a/J1b data first, then fine-tune on the THF train split.
- `--folds 5`: 5-fold cross-validation over the 383 THF problems, so every problem is evaluated once. The 37-problem held-out set is too small to separate variants.

| Variant | Objective | Pre-training data |
|---|---|---|
| A | InfoNCE (B0, baseline) | none |
| B | InfoNCE + JEPA formula↔clauses + SIGReg, λ ∈ {0.1, 0.5, 1} | J1a on the THF train problems only |
| C | JEPA goal→premise + SIGReg, no negatives | none |
| D | B, pre-trained on J1a all of TPTP, then fine-tuned | J1a |
| E | D plus J1b (and J1c if allowed) supervised pairs | J1a, J1b (J1c) |

Each variant × {anonymous, anonymous + names} × 3 seeds × 5 folds. One run took about 3 minutes on the Mac for 346 problems; with pre-training on about 18 k problems expect 30-60 minutes per run on 8 cores. One `small` array job of about 30 tasks × 8 cores, or `micro` tasks for A-C. The student is small (about 0.3 M parameters), so a GPU adds nothing here.

### J3 Teacher (GPU)

T1, Elixir path (first):
- Bumblebee loads a pretrained text encoder with a permissive licence: `BAAI/bge-base-en-v1.5` (MIT, 109 M) or `sentence-transformers/all-distilroberta-v1` (Apache-2.0, 82 M). Fine-tune it with Axon on EXLA CUDA, using the JEPA loss plus SIGReg on text pairs: TPTP formula text and its clause text; goal text and premise text from J1b.
- A 1080 Ti (11 GB) holds a 110 M encoder at batch 64, sequence 256 (to confirm). Estimated a few GPU-hours per run on `gpusmall`.
- The teacher then embeds every candidate axiom once (keys), and the student is trained to predict them: variant F = E plus distillation to teacher keys.

T2, reference (optional, needs the user's OK because it uses Python for training only):
- The official LLM-JEPA code (github.com/rbalestr-lab/llm-jepa) with a 0.5-1 B decoder via `uv` on an A5000. Qwen2.5-0.5B is already on scratch (licence to check).
- Purpose: check whether T1 leaves gains on the table, not to ship.

The anonymised↔named pair waits for the Lean export.

### J4 Offline test

Metric and report as now (`astraea_relevance_train.exs`): full coverage within core + 20 and core + 32 extras as the primary metric (proofs degrade beyond that, Entry 028), full coverage@k at k = 8, 16, 32, 55, 128 and the median k for full coverage, plus remaining-core coverage at later states. Baselines in every report: SInE replay, MePo replay, PremiseModel retrained on the same folds.

A variant counts as better only if:
- it beats A at core + 20 and core + 32 in every seed, and
- the paired difference over the 383 cross-validated problems is significant (exact McNemar on "core covered at k", the test the Dev benchmarks use).

A variant that passes is then checked end to end with `scripts/astraea_axiom_curve.exs` from branch `astraea-axiom-robustness` (core + its ranking) before any Dev run. The primary channel is anonymous-only, because that is what formal-papers' fresh constants will look like. Dev and Holdout stay untouched throughout J1-J4.

### J5 In-loop (needs go-ahead)

Only if a variant passes J4. Use 1 of the design note (static ranking replaces the PremiseModel in `Clausifier.sine_filter`, behind a flag):
- Dev 1 core 60 s with `benchmarks/flame_bench`, paired McNemar against the same build without the flag.
- CSA/SAT traps 10 s, 0 wrong.
- Scheduled with the opt agent, using its run parameters (`--nodes 5 --slots 4 --mem-per-slot 3G --constraint E5-2690v4`).

## Order and rough budget

| Week | Work | Compute |
|---|---|---|
| 0 | J0 gap work (separate thread) | its own budget |
| 1 | environment, J1a views, J2 A-C with 5-fold CV | < 1 node-day CPU |
| 1-2 | J1b Astraea labels (20 s), J2 D-E | about 30-45 CPU h + 1 node-day |
| 3 | DAgger round 1: the model ranks premises for unsolved large-theory FOF problems, re-run Astraea, retrain | about 30 CPU h |
| 2 | J3 T1 teacher and variant F | a few GPU-hours on 1080 Ti |
| 3 | J4 decision; J5 only with go-ahead | Dev run via flame_bench, coordinated |

Stop early if B and C don't beat A after J2: then JEPA on structural features alone adds nothing at this data size, and the remaining value is in J1b/J1c labels and the teacher.
