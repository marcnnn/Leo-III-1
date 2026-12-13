# Neural axiom relevance during search

Status: design and offline prototype, 2026-12-13, branch `astraea-relevance-nn`. Nothing here changes the given-clause loop; every in-loop step below waits for the user's go-ahead.

## 1. Why, and what is already known

SInE and `Astraea.Engine.PremiseModel` decide which axioms enter the search before the first inference. The System-One round (thesis log Entry 021) showed that a better static ranking alone did not convert into proofs: the PremiseModel kept the whole E core in its top 55 for 11 of 18 held-out problems (SInE 2 of 18), yet AGT029^1 timed out with core + 20 axioms and ITP124^1 with core + 6. The cause then was throughput (about 23 given clauses/s on ITP124^1). opt1-opt12 raised throughput 2.5-7x and Dev to 199-204/300 (1 core, 60 s), so that curve is stale. The axiom-robustness thread re-measured it at f53221cb (Entry 028 on branch `astraea-axiom-robustness`, script `scripts/astraea_axiom_curve.exs`; E core plus k extras ranked by the PremiseModel, `goal_standard` 10 s, armix):
- Most Dev selection problems now break at +20-32 extras (Oct 2026: +6-20). ITP054^1 and ITP104^1 still prove at +64; ITP124^1 still fails at +6 on armix.
- On 60 train-split problems with at least 60 axioms (51 proved on the bare core): 48 proved at +8, 44 at +32, 34 at +128, 24 on the full problem.
- The profile is flat; at the cliff the cost per given clause rises about 10x from axioms combining, not from any single axiom.
- No gain from the premise-level queue, `sos: true`, the goal queue, or PremiseModel top-N slices.
- The remaining Dev gap to E/Vampire is 11 problems, of which only 2 are selection (ITP048^1, ITP143^1).

Consequences for this work:
- **On Dev, relevance is worth at most about 2 problems.** Its value is for large libraries (ITP, the Lean/formal-papers export).
- **The binding metric is the whole core within core + 20-32 extras**, because proofs degrade beyond that. The offline report now includes full coverage@(core + m) for m = 8, 20, 32.
- **Simple in-search relevance (the level queue) did nothing** at the new throughput, so uses 2-3 below need their own offline evidence first.
- A ranker that clears the core + 20-32 bar can be checked end to end with `scripts/astraea_axiom_curve.exs` (mode `premise<N>` or with this ranking) before any Dev run.

Proposal "part B": a query built from the proof state scores every library axiom,

```
q_t     = AttentionPool(goal clauses, last N given clauses)
k_a     = precomputed embedding of axiom a
rel_t(a) = q_t . k_a / sqrt(d)
```

with three uses: (1) activate the top-scoring passive axioms every N given clauses, (2) give derived clauses the best relevance of their ancestor axioms as a queue priority, (3) filter lemma traffic between FLAME runners.

## 2. Architecture

### 2.1 Encoder

| Option | In-loop cost | Name-invariant | Fits the arena DAG | Verdict |
|---|---|---|---|---|
| Hashed anonymous walks + MLP (prototype B0) | sparse dot over the nonzero inputs, plain Elixir | yes, names optional as a second channel | yes, walks over distinct DAG nodes | start here |
| Graph network over the arena DAG (2-4 rounds, d = 64) | per clause a few hundred node updates; too slow per clause in BinaryBackend, fine every N steps | yes (Olšák et al. 2020) | native: hash-consing already is the graph | upgrade path, offline-trained with EXLA |
| Small transformer over linearised terms | sequence length explodes on HOL terms (tree size up to 3.7e7 on NUM7xx^4 Church numerals), DAG sharing lost | only with explicit renaming | no | teacher side only (section 3) |

Evidence: on HOList a 12-hop graph network proved 49.95% vs 37.98% for bag of words (Paliwal et al. 2020, arXiv 1905.10006), so the graph network is the expected upgrade over B0. ENIGMA Anonymous (Jakubův et al., IJCAR 2020, arXiv 2002.05406) and the property-invariant network of Olšák, Kaliszyk and Urban (ECAI 2020, arXiv 1911.12073) show that symbol-free models work across Mizar problems; on Mizar the anonymous GBDTs beat the anonymous GNNs in the end-to-end prover (ENIGMA Anonymous), which is a reason to start with the cheap model. On names the evidence is mixed: blinding names cost HOList 17-19 points, while the anonymous Mizar models stayed competitive. Hence two input channels with name dropout during training, so the model works when names are meaningless (TPTP, formal-papers' fresh constants per paper) and uses them when they mean something (Lean, Isabelle).

Node labels for the anonymous channel (`Astraea.Relevance.Features`): node tag, and for symbols and binders the type shape (arity capped at 4, result `$o` or not, some argument functional). Features are walks of length 1-3 (node, child, grandchild with child position). The walk runs over distinct reachable nodes, so cost is linear in the DAG size.

### 2.2 State query

Recommended: attention pooling with a learned query over the embeddings of (a) the goal clauses, (b) the last N given clauses, (c) a summary of the axioms already active (mean of their keys), with a recency bucket embedding per given clause. Recomputed every N = 32-64 given clauses, not per clause.

A recurrent state (GRU over given clauses) was considered and not recommended for a first version: it needs ordered traces that only Astraea's own runs provide, it carries state across `Schedule` slices and AVATAR backtracking in ways that are hard to reset, and nothing suggests the order inside a window of 64 matters. Suda's recursive history network (CADE-28, arXiv 2102.13564) is the closest precedent and works per clause, which is the cost we avoid.

### 2.3 Scoring and use

Independent scoring per axiom plus top-k is enough for full coverage, the metric that counts. A set model (dependencies between axioms, e.g. complementary pairs) is recommended only implicitly: the state query already conditions on what is active, so the selection becomes sequential. No determinantal or autoregressive set model.

In-loop cost budget, assuming 26k candidate axioms (the largest ITP problems): keys {26 000, 64} f32 is 6.6 MB and one query costs 1.7 M multiply-adds. In plain Elixir that is tens of milliseconds, too much every 0.2 s. Two mitigations, both needed:
- re-rank only a pool of the best M = 1024-2048 axioms by the static (goal-only) score, computed once at problem load; 131 k multiply-adds per query;
- int8 keys and query with an integer `defn` dot, which is the case NxSimd compiles to SIMD (memory astraea-elixir-first-nxsimd); BinaryBackend fallback when nx_simd is absent.

Uses, in the order recommended:
1. **Static ranking before search** (no loop change): the bi-encoder with the goal-only query replaces the PremiseModel features in `Clausifier.sine_filter` behind the existing `ASTRAEA_PREMISE_MODEL`-style hook.
2. **Learned levels in the existing level queue** (`ASTRAEA_LEVEL_WEIGHT`, Vampire-style SInE levels, Gleiss and Suda, "Layered Clause Selection", 2020): input clauses get the level of their axiom's learned rank instead of its SInE rank; derived clauses inherit the best parent level as now. Small loop change (the level source), no new data structure.
3. **On-demand activation** (the full part B): axioms outside the initial set sit in a passive library; every N given clauses the top-scoring ones are clausified and enqueued. Two correctness points: a saturation with a partial library is not a counter-model, so the run must report GaveUp (or activate everything and continue), never CounterSatisfiable; and activated clauses must keep their own `:input` proof steps so the ProofChecker still sees every axiom it relies on. Learned analogue of iProver's abstraction-refinement (Hernandez and Korovin, IJCAR 2018).
4. **Lemma filter between FLAME runners**: score incoming lemmas with the receiver's query; cheap once 1-3 exist.

### 2.4 Training targets

At state t (goal plus what has been used or activated so far), positives are the proof's axioms that are not yet active; negatives are all other candidates, half of them hard (same or better SInE layer, and, once Astraea traces exist, axioms the prover activated but the proof did not use). Loss: InfoNCE per positive against the negatives of the same problem, temperature 0.07. Raw attention weights are never read as relevance; the score is supervised directly.

Label noise: one external proof is one of many. Use the union of cores from E, Vampire and Astraea's own proofs as positives where several exist, and treat "active but unused" as a soft negative.

Data that is missing today: `trace_given: true` records only clause features and an in-proof bit. The in-loop model needs, per given clause, its set of ancestor input axioms and its sparse features, and per run the activated axioms. That is a trace-only addition in `prover.ex` (behind the existing flag, no search change), but it touches the prover, so it waits for the go-ahead. Until then the prototype uses the order in which the external proof first combines each core axiom with another clause as a stand-in for "state t".

## 3. Pre-training

### 3.1 What the literature measured

| Source | Data | Finding |
|---|---|---|
| Magnushammer (Mikuła et al., ICLR 2024, arXiv 2303.04488) | 4.4 M (state, premise) pairs from Isabelle (MAPL: 570 k states, 433 k premises) | 86 M model 59.5% on PISA vs Sledgehammer 38.3%. Pre-training on GitHub and arXiv: 52.6 → 56.3% (38 M model), 52.5 → 53.3% (19 M); "the effect diminishes as the amount of training data increases". A 920 K-parameter model already beats Sledgehammer, and fine-tuning on 0.1% of MAPL (about 4 K examples) does too. |
| LeanPremise (Zhu et al., ICLR 2026, arXiv 2506.07477) | 5.8 M pairs from Mathlib (470 k states, 265 k premises) | Starts from general sentence embedders (23-82 M), trained contrastively: Recall@32 72.7% vs MePo 42.1% and ReProver 38.7%. On unseen libraries (miniCTX-v2) 20.7% proved vs 26.1% with ground-truth premises and 14.9% with none. Training the 82 M model took 6.5 A6000-days. |
| DeepMath (Alemi et al. 2016, arXiv 1606.04442) | Mizar: 32 524 theorems with ATP proofs, about 8 positive and 8 hard negative premises each | the standard supervised premise-selection set in TPTP FOF |
| Skip-tree (Rabe et al. 2020, arXiv 2006.04757) | self-supervised on HOL Light formulas | helps type inference and missing-assumption prediction; premise selection not evaluated |
| Olšák et al. 2020 | DeepMath | name-invariant GNN about 80% pair accuracy vs 76.45% earlier neural; no cross-library numbers |

No paper reports quantitative cross-library transfer for structural (GNN) premise selectors. The only transfer number found is LeanPremise's out-of-library result, for a text model within Lean.

### 3.2 Our regime

The prototype data (section 5) has 383 training-split problems with both core and non-core candidates (346 used for training), median 105 candidates and 3 core axioms per problem. That is about 0.04% of MAPL. Magnushammer's small-data point says pre-training matters most exactly here, so pre-training is worth doing, but the format of the pre-training data matters more than its size.

### 3.3 Options

**(a) Self-supervised on formula structure** (masked node-label prediction on the arena DAG, contrastive pairs formula vs its clausified form, formula vs a symbol-renamed copy). Corpora: all of TPTP (THF, TFF, FOF; `TptpLower` already lowers FOF into the same arena), MPTP/Mizar, later the Lean/Isabelle exports. Cost: CPU hours with EXLA, no labels needed. Expected transfer to premise selection: small; there is no measurement for premise selection, and Magnushammer's generic pre-training gave +0.8 to +3.7 points. **Not first.** Worth it only as a regulariser for the graph network if (b) leaves the encoder data-starved.

**(b) Supervised pre-training on proof dependencies, then fine-tuning on Astraea's own state-conditioned data.** Sources ranked by how directly they fit:
1. TPTP beyond the THF train split: run E (and Vampire) with proof output on TPTP FOF/TFF problems that are in no evaluation manifest. Same syntax, same naming style, same extractor (`scripts/astraea_relevance_data.exs` works unchanged once the problems lower). Roughly 10 000 problems × 10 s ≈ 28 CPU hours on armix or allegro, plus the cheap extraction. No licence issue.
2. MPTP2078 and DeepMath: Mizar in TPTP FOF, so the same pipeline. Download size small; licence GPL-3.0 with CC-BY-SA parts (MML is dual GPLv3 / CC-BY-SA 3.0). Fine for research; whether trained weights become derivative works is a question for the user before any release.
3. The planned Lean (formal-papers, Mathlib) export to TH1: dependency labels in our own format, and it is the target domain. Best long-term source; it exists only once the export does.
4. MAPL (Isabelle, Apache-2.0, 11.7 GB, gated on Hugging Face) and the LeanPremise data (Apache-2.0): text, not TPTP. Usable for a text teacher (c), not for the structural encoder without an Isabelle or Lean term parser.

Expected transfer: highest of the three options, because it teaches the actual task on the same term representation. Cost: data generation dominates (CPU days, no GPU); training B0 or a 1-5 M parameter graph network on 10^5-10^6 pairs is hours on CPU EXLA. **Do this first.**

**(c) Pretrained models as offline teachers, asymmetric design.** A large text model embeds every library axiom once, offline; a tiny Nx query encoder is distilled into that key space (InfoNCE against frozen teacher keys, plus an L2 term to the teacher's embedding of the goal text). Candidates and licences:

| Model | Size | Licence | Note |
|---|---|---|---|
| ReProver retriever `kaiyuy/leandojo-lean4-retriever-byt5-small` | 0.2 B | MIT | Lean 4 states and premises |
| LeanPremise `hanwenzhu/all-distilroberta-v1-lr2e-4-bs256-nneg3-ml-ne2` | 82 M | code Apache-2.0, weights without stated licence | Mathlib |
| Qwen3-Embedding-0.6B | 0.6 B | Apache-2.0 | Matryoshka output 32-1024, so 64-dim keys come for free |
| CodeRankEmbed | 137 M | MIT | code retrieval |
| bge-base-en-v1.5 | 109 M | MIT | used by LeanExplore |
| codet5p-110m-embedding | 110 M | BSD-3 | 256-dim |

Problems for this project: the teachers read text, so their keys depend on names, which is exactly what TPTP and formal-papers' fresh constants lack; new axioms that appear at problem load (definitions, a paper's own lemmas) need a key at run time, which means either a Python or ONNX dependency in the prover or a second distilled key encoder in Nx; and none of these teachers has seen TPTP syntax. For Lean-derived libraries the case is strong (LeanPremise shows fine-tuned sentence embedders work on Mathlib), and offline teacher inference could stay in Elixir via Bumblebee for the BERT/RoBERTa-family checkpoints (to verify per architecture). **Second, and only for the Lean export.** Teacher keys for a 265 k-premise library with an 82 M model: an estimated GPU-hour or a few CPU-hours (not measured).

### 3.4 Verdict

1. First: (b) with TPTP FOF/TFF proofs and MPTP/DeepMath, same structural encoder, then fine-tune on the THF train split and, once the trace extension exists, on Astraea's own state-conditioned traces. Cost about 2-3 CPU-days for data, hours for training, no GPU.
2. Second: (c) as the key encoder for the Lean/formal-papers library when the export exists, with the Nx student for queries and for new axioms.
3. Last: (a), only as a regulariser if the graph network overfits.

### 3.5 JEPA: using a pretrained transformer through latent prediction

LeCun's Joint Embedding Predictive Architecture trains a predictor to map the embedding of one view of the data to the embedding of another view, with the loss in embedding space instead of on tokens. Two recent papers make it usable here:
- **LLM-JEPA** (Huang, LeCun, Balestriero, ICLR 2026, arXiv 2509.14252; code github.com/rbalestr-lab/llm-jepa, licence not stated in the paper). Next-token loss plus λ times the cosine distance between Pred(Enc(view A)) and Enc(view B). Enc is the last-layer hidden state of the last token. The predictor is the same LLM with k appended [PRED] tokens (tied weights), and there is no separate target network. Views are paired data: natural language and regex (NL-RX), natural language and SQL (Spider), GSM8K. Fine-tuning gains on 1-8 B Llama-3, Gemma-2, OpenELM and OLMo models, e.g. NL-RX-SYNTH 57.3 → 71.5. Pre-training from scratch on NL-RX-SYNTH 54.4 → 60.6 (1 B model); the authors call the pre-training evidence preliminary. Training costs about one extra forward pass; inference costs nothing extra. Stated limitation: it needs "non-trivial views".
- **LeJEPA** (Balestriero and LeCun, arXiv 2511.08544; code github.com/rbalestr-lab/lejepa). SIGReg pushes the embedding distribution towards an isotropic Gaussian, tested on random 1-D projections. That prevents collapse without negatives, stop-gradient, teacher-student or EMA, and leaves one trade-off hyperparameter. Shown on images only (ImageNet ViT-H/14 79% linear probe, stable up to 1.8 B parameters).

No JEPA work on theorem proving or premise selection was found (search 2026-12-13).

Why it fits this problem: premise selection already has JEPA shape. The relevance query is a predictor from the proof state to the embedding of the axiom the proof needs, Pred(Enc(state)) ≈ Enc(axiom). The InfoNCE bi-encoder of the prototype is the contrastive version. The JEPA version regresses to the target embedding and keeps the space healthy with SIGReg instead of negatives. More importantly, ATP has many free paired views, which is exactly what LLM-JEPA says it needs:

| View A | View B | Source | Teaches |
|---|---|---|---|
| formula | its clauses after `Clausifier` | any TPTP problem, no proofs needed | invariance to clausification |
| THF statement with names anonymised | the same statement named (Lean source text, docstring) | the planned Lean/formal-papers export | infer meaning from structure, for fresh constants |
| goal (or proof state) | axioms the proof used | E/Vampire/Astraea proofs, MPTP, DeepMath | relevance itself |
| parent clauses + inference rule | the conclusion | Astraea traces | a model of the calculus (LeCun's "world model": state + action → next state) |

How a pretrained transformer comes in, offline only:
1. **Teacher.** Fine-tune an open code LM (OLMo is one of the families LLM-JEPA used) with the LLM-JEPA loss on the pairs above, rendered as text. The anonymised-vs-named pair is the useful part for us: it forces the model to put a TPTP formula with meaningless names next to its meaningful Lean counterpart. The teacher then embeds every library axiom once (keys). GPU needed; data exists only once the Lean export exists.
2. **Student.** The structural Nx encoder (B0 now, the graph network later) learns to predict the teacher's key for an axiom and the teacher's target embedding for a state. That is JEPA with a frozen target encoder, i.e. distillation into the teacher's space (the asymmetric design of 3.3 c). It runs in the prover; the transformer never does.
3. **Without a teacher.** LeJEPA's SIGReg plus the formula-vs-clauses and goal-vs-premise views is a self-supervised and supervised objective for the structural encoder alone, trainable in Nx with EXLA on CPU, with data from all of TPTP and MPTP. This upgrades option (a): the objective then targets the embedding space the relevance score uses, not masked-token reconstruction.

The world-model row (predict the embedding of a clause from its parents) is the closest match to LeCun's program, but it is per inference and therefore training signal only; scoring every inference with it in the loop is ruled out by the cost budget of 2.3.

Verdict on JEPA: a good fit for the objective, unproven for this task.
- Cheapest test (hours, Mac or allegro CPU, no new data): add the formula-vs-clauses JEPA loss with SIGReg to `scripts/astraea_relevance_train.exs` as an auxiliary term next to InfoNCE. Compare coverage@k on the same held-out split and seeds, with and without the term, anonymous-only channel.
- Then the same over all of TPTP FOF/THF as pre-training (combines with 3.4 step 1).
- Training and test plan on allegro (CPU and GPU partitions, phases J1-J5): `Notes/jepa_relevance_allegro_plan.md`.
- The transformer teacher waits for the Lean export and a GPU; it is the step that can use a pretrained model's knowledge, but only for libraries whose names or source text carry meaning.

## 4. Evaluation plan

1. **Offline** (this branch): full coverage@k (every core axiom of the external proof in the top k) on held-out train-split problems, against SInE replay, MePo replay and the PremiseModel retrained on the same split, for the goal-only query and for later proof states. Report the median k for full coverage, the counts at k = 16, 32, 55, 128, 256, and the primary metric, full coverage within core + 20 and core + 32 (section 1). The held-out set is small (section 5), so repeat over seeds and report ranges; only differences well outside the seed range count.
2. **In the loop, behind a flag**, one use at a time (static ranking, then learned levels, then activation): Dev ITP and SEU problems first (the large theories), then full Dev, 1 core 60 s on allegro, paired exact McNemar against the same build without the flag, as the opt agent does. Schedule runs with the opt agent; never compete for its nodes.
3. **Soundness**: relevance only reorders or activates and the ProofChecker still checks every refutation, so proofs cannot become wrong. The real risk is a false CounterSatisfiable from a saturated partial axiom set under activation (use 3). Test: the 469 CSA/SAT traps at 10 s must stay at 0 wrong, plus a unit test that a problem whose proof needs an inactive axiom ends GaveUp, not CSA.
4. **Throughput check**: given clauses per second with the flag on vs off on ITP124^1, AGT029^1 and NUM642^4; the in-loop cost target is below 2% of run time.

## 5. Prototype B0 (offline)

Files:
- `astraea/lib/astraea/relevance/features.ex`: sparse anonymous-walk and name features over the arena DAG.
- `scripts/astraea_relevance_data.exs`: per train-split problem with an E or Vampire proof, the candidate axioms of `Clausifier.premise_samples/1` with features, PremiseModel features, symbol sets, core label, and the proof-order step groups.
- `scripts/astraea_relevance_train.exs`: bi-encoder (shared trunk 1024 → 256, key and query heads → 64, unit vectors, τ = 0.07) trained with multi-positive InfoNCE on goal-only and proof-order states; SInE, MePo and PremiseModel baselines; the coverage report.

Data (extracted on the allegro login node, niced, with the opt12 release, a few minutes): 1723 problems with external proofs, 383 with both core and non-core candidates; candidates per problem median 105 (quartiles 6 / 353, max 10 266); core size median 3 (max 18); proof-order step groups median 2 (max 15). 213 problems have more than 55 candidates. Domains: ITP 150, NUM 73, SYO 42, CSR 25. Held-out (phash2 rule of the PremiseModel script): 37 problems, 346 for training.

Results, held-out 37 problems, 3 seeds (`scripts/astraea_relevance_train.exs --epochs 12 --seed 1..3`; SInE and MePo are deterministic). Cells: problems whose whole external core is in the top k, out of the problems with more than k candidates; ranges over seeds.

| Ranker | k=8 (of 21) | k=16 (of 20) | k=32 (of 20) | k=55 (of 18) | k=128 (of 15) |
|---|---|---|---|---|---|
| SInE replay (layer, then size) | 2 | 4 | 7 | 7 | 8 |
| MePo replay | 7 | 8 | 11 | 12 | 11 |
| PremiseModel MLP (same split) | 5-7 | 8-9 | 11-12 | 11-12 | 10-12 |
| B0 bi-encoder, anonymous only | 7 | 7-8 | 8-9 | 8-9 | 8-10 |
| B0 bi-encoder, anonymous + names | 8-9 | 9-11 | 11-12 | 9-10 | 10-11 |

Remaining-core coverage at later proof states (53 states of the held-out problems; the core axioms the external proof already combined are context and leave the candidate set):

| B0 variant | k=16 (of 37) | k=32 (of 37) | k=55 (of 30) | median k |
|---|---|---|---|---|
| anonymous, goal-only query | 7-10 | 11-14 | 5-10 | 22-32 |
| anonymous, state query | 5-8 | 10-13 | 6-8 | 19-33 |
| anonymous + names, goal-only query | 12-14 | 14-15 | 10-11 | 10-15 |
| anonymous + names, state query | 12-13 | 16-17 | 12-14 | 10-14 |

Reading:
- Every learned or symbol-based ranker beats SInE replay clearly (k = 32: 11-12 vs 7 of 20). B0 with names ties MePo and the PremiseModel and is a little better at small k (k = 16: 9-11 vs 8-9); at k = 55 it is behind (9-10 vs 11-12). With 37 held-out problems none of these differences between the learned rankers is significant.
- Anonymous-only B0 is clearly worse than with names. With 346 training problems the structural channel alone does not learn enough; this is the data-starved regime where pre-training should help (section 3).
- The state query helps only with names, and only a little (k = 55: 12-14 vs 10-11 of 30). The state here is the mean of the used axioms' raw features and the proof order comes from E, not from Astraea's search, so this is a weak test of part B. The real test needs the trace extension.
- Within core + m (the metric that matches the robustness curve), cells out of 20, 3 seeds:

  | Ranker | core+8 | core+20 | core+32 |
  |---|---|---|---|
  | SInE replay | 4 | 7 | 7 |
  | MePo replay | 8 | 9 | 12 |
  | PremiseModel MLP | 7 | 8-9 | 12 |
  | B0 anonymous | 7 | 8-9 | 9-10 |
  | B0 anonymous + names | 9-10 | 11-12 | 11-12 |

  B0 with names is ahead at core + 20 (11-12 vs 8-9 for the PremiseModel), level at core + 32; 20 problems, so not significant.
- Conclusion for the prototype: the pipeline works end to end (extraction, training, report), B0 is a fair baseline, and it is not yet better than MePo or the PremiseModel. It does not justify an in-loop experiment by itself. The next offline steps are pre-training data (3.4) and the graph encoder, measured with this report.

## 6. Bootstrap without an external oracle

User direction 2026-12-13: the main validation is a MaLARea-style loop (Urban et al., IJCAR 2008) in which Astraea labels its own training data; no external prover's proofs enter training.

### 6.1 Protocol

- **Pools, fixed before round 0.** The training pool is FOF/TFF train-split problems (Theorem or Unsatisfiable, rating < 1, not in any eval manifest, base name not shared with an eval manifest or the test set), plus THF train problems later. The test set is large-theory problems E proves and Astraea misses, plus Dev ITP048^1 and ITP143^1. Test problems are never used in any round; E results only decide test membership. `scripts/astraea_bootstrap_split.py` builds both lists.
- **Round 0.** Astraea with today's 1-core schedule, 20 s per problem. Labels are the candidate axioms the checked proof used, read from the TSTP sources of the derivation (`Reconstruct.core_names`), then minimised by one re-proof on the used set alone (a quarter of a slice's time); the smaller set wins.
- **Round i.**
  - Train R_i on all labels of rounds 0..i-1.
  - Retry the unsolved pool problems with R_i slices: top 8, 16, 32, 64, and the top 64 united with every SInE-triggered candidate ("u64"), the budget split evenly.
  - Proofs found in slices are minimised the same way.
  - Stop when a round adds fewer than 2% of the still unsolved pool.
- **Slices are not counter-models.** A slice that saturates is recorded as `slice_saturated`, never as CounterSatisfiable. Every proof passes the ProofChecker inside the prover.
- **Arms on the test set**, 20 s, same slices: R_final, SInE, MePo, the full schedule. The per-round curve is R_i on the test set after each round (20 problems, minutes). The compute control spends the learner's total pool CPU without learning: SInE and MePo slices on the unsolved pool in every round. Oracle-core runs (E core plus m extras) are a ceiling diagnostic only, never a label.
- **Soundness before any in-loop claim**: the 469 CSA/SAT traps at 10 s stay at 0 wrong. Restricting premises outside the prover cannot produce a wrong Theorem: a checked proof from a subset of the axioms is a proof from all of them.

### 6.2 Scripts (allegro micro, 1 CPU, 2 GB, 1 h per task)

Everything lives under `/data/scratch/marcni/relnn/boot` (home is over quota); the release is the opt12b build.
- `scripts/astraea_bootstrap_prepare.exs`: per problem the candidates with sparse features and symbols, plus SInE and MePo rankings, one `.etf` file each.
- `scripts/astraea_bootstrap_prove.exs`: `--source full|sine|mepo|model`, the slices, minimisation, one JSON line per problem with status, winning slice, time and used axioms.
- `scripts/astraea_bootstrap_train.exs`: trains the bi-encoder (`Astraea.Relevance.BiEncoder`) on the union of used sets, reports core + m coverage on 10% of the labelled pool against SInE and MePo (`Astraea.Relevance.Baselines`), and writes the model ranking for the unsolved pool and the test set.
- `scripts/bootstrap/relnn_job.sbatch`: array wrapper, `prepare LIST` or `prove LIST SOURCE TAG BUDGET [RANK]`.

### 6.3 Pilot

Pool: 300 problems (`benchmarks/manifests/relevance_bootstrap_pilot_pool.txt`), 250 of them sharing an include file with the test set, the rest random. Test: 20 problems (`relevance_bootstrap_pilot_test.txt`), 18 E-only problems with at least about 700 formulas from the e-gap FOF/TFF sample, plus ITP048^1 and ITP143^1.

Round 0 (opt12b, 20 s, allegro micro, 2026-12-13), pool of 300:

| Arm | Proved | Resource out | Slice saturated | Crashed (2 GB cap) | Median used set |
|---|---|---|---|---|---|
| Full schedule | 86 | 199 | - | 15 | 6 |
| SInE slices 8/16/32/64/u64 | 76 | 190 | 19 | 15 | 7 |
| MePo slices | 94 | 173 | 18 | 15 | 4 |

Union 104 (7 only by the full schedule, 18 only by a slice). MePo's proofs come mostly from the 8-axiom slice (44 of 94). Test: 0 of 20 in every arm. 92 problems give labels: the smallest used set over all arms, at most 64 axioms. 26 full-schedule proofs of the CSR115 family cite about 1 000 axioms because one `cnf` step of the derivation lists all of them as parents; those sets are not labels.

Round 1 on the 181 unsolved problems that did not crash:

| Arm | Pool proved | Test proved | CPU |
|---|---|---|---|
| R1 slices, 20 s | 7 (CSR115 x5, SEU418+3, TOP027+3) | 1 (CSR113+23, 2 axioms, in the top 16) | 1.2 h |
| Compute control: full schedule, 40 s | 4 (disjoint from R1's) | - | 2.2 h |

The R1 check on 9 held-out labelled pool problems (core + 32: R1 1, SInE 1, MePo 6) is too small to read. The learner beat the control on new pool problems at about half its CPU, and made the first test proof of any arm; all numbers are small.

Engineering findings:
- The allegro login node kills any process after 600 CPU seconds, so training runs on `gpushort` (4 CPUs, 16 GB; the partition demands one GPU, which stays idle). R1 training: 13.5 min, 8.8 GB peak.
- The release reads stdin; inside the job's per-problem loop it must read `/dev/null`.
- One release process per problem, so a problem over the 2 GB cap loses only itself (15 of 300, all very large SEU/LAT theories).

Measured cost per problem including process start: 18.5 s (full schedule, 20 s), 24 s (five model slices, 20 s), 44 s (full schedule, 40 s).

Estimate for the full run (pool about 8 500 FOF/TFF plus 1 848 THF, so about 10 300 problems; about 45% left unsolved after round 0):
- Round 0: full schedule 53 CPU h; SInE and MePo slice arms another 110 CPU h (they added 18 of 104 proofs in the pilot).
- Each later round: model slices on about 4 600 unsolved problems 31 CPU h; compute control 56 CPU h; re-proving solved problems on smaller sets about 16 CPU h; training must be capped at a fixed number of steps (about 1 h on 4 CPUs, otherwise it grows linearly to about 12 h at 5 000 labelled problems).
- Rounds: 4-6 until a round adds less than 2% of the unsolved pool.
- Total: about 165 CPU h for round 0 plus about 105 CPU h per round, 600-800 CPU h with the compute control, about 400 without it. On micro with about 300 idle CPUs that is 2-3 hours of wall time per round.

### 6.4 THF and the NUM^4 family (full run)

E-gap thread, Entry 029 on `astraea-e-gap` (600 random THF train problems, armix, 1 core, 60 s): Astraea 508, E-HO 536, union 555; Astraea proves 455 within 10 s. Extrapolated about 1 560 of the 1 848 THF train problems have Astraea proofs, so THF round 0 at 20 s yields roughly as many labels as FOF/TFF.

The largest E-only cluster is NUM...^4 (Landau's Grundlagen, about 120 definitions and 80-100 axioms): 14 of the 47 train E-only problems. Given E's core, Astraea's `sine_goal_med` slice proves them in about 21 s; no SInE window on the full problem does within 15 s. That is premise selection among about 200 formulas with many solved problems of the same family in the pool, the cleanest target for a learned ranker. For the full run, the E-only NUM^4 train problems become a second test group (fixed before round 0, never in the pool), and the other NUM^4 problems stay in the pool.

## 7. Decisions for the user

1. **Wait for the robustness verdict** before any in-loop work? Recommended: yes for uses 2-3; use 1 (static ranking) can be tried in parallel because it changes no loop code.
2. **Trace extension** in `prover.ex` (ancestor input axioms and sparse features per given clause, behind `trace_given`, no search change). Needed for state-conditioned training on Astraea's own runs.
3. **Which in-loop use first**: learned levels in the existing level queue (small change) or on-demand activation (largest potential, needs the GaveUp-not-CSA rule and a passive library index).
4. **Pre-training data and licences**: run E/Vampire over TPTP FOF/TFF (CPU days on armix or allegro); use MPTP/DeepMath (GPL-3.0 / CC-BY-SA; does that constrain releasing trained weights?); MAPL needs accepting a gated licence with contact details.
5. **Names channel**: keep name features (helps on TPTP problems with recurring library names, useless for fresh constants) with name dropout, or train anonymous-only for formal-papers.
6. **Compute**: a GPU only matters for option (c) teachers (whether allegro has usable GPU nodes is unchecked); (a) and (b) run on CPU.

## Sources

- Mikuła et al., Magnushammer, arXiv 2303.04488; data: huggingface.co/datasets/Simontwice/premise_selection_in_isabelle
- Zhu, Clune, Avigad, Jiang, Welleck, Premise Selection for a Lean Hammer, arXiv 2506.07477; code github.com/hanwenzhu/premise-selection
- Yang et al., LeanDojo / ReProver, arXiv 2306.15626; huggingface.co/kaiyuy/leandojo-lean4-retriever-byt5-small
- Alemi et al., DeepMath, arXiv 1606.04442; github.com/JUrban/deepmath. Alama et al., MPTP2078, arXiv 1108.3446
- Olšák, Kaliszyk, Urban, Property Invariant Embedding for Automated Reasoning, arXiv 1911.12073
- Jakubův et al., ENIGMA Anonymous, arXiv 2002.05406
- Paliwal et al., Graph Representations for Higher-Order Logic and Theorem Proving, arXiv 1905.10006
- Rabe et al., Mathematical Reasoning via Self-supervised Skip-tree Training, arXiv 2006.04757
- Meng and Paulson, Lightweight relevance filtering for machine-generated resolution problems, J. Applied Logic 7(1), 2009
- Kühlwein et al., MaSh, ITP 2013; Blanchette et al., JAR 57(3), 2016
- Gleiss and Suda, Layered Clause Selection for Saturation-based Theorem Proving (short version arXiv 2001.09705)
- Suda, Improving ENIGMA-style Clause Selection While Learning From History, arXiv 2102.13564; Suda, Vampire With a Brain Is a Good ITP Hammer, arXiv 2102.03529
- Huang, LeCun, Balestriero, LLM-JEPA: Large Language Models Meet Joint Embedding Predictive Architectures, arXiv 2509.14252 (ICLR 2026)
- Balestriero and LeCun, LeJEPA, arXiv 2511.08544
- Hernandez and Korovin, An Abstraction-Refinement Framework for Reasoning with Large Theories, IJCAR 2018
- Model cards: Qwen/Qwen3-Embedding-0.6B, nomic-ai/CodeRankEmbed, BAAI/bge-base-en-v1.5, Salesforce/codet5p-110m-embedding
