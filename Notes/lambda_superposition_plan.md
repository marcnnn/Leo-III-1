# Plan: What Astraea Takes from $\lambda$-Superposition

Source: [*Complete and Efficient Higher-Order Reasoning via $\lambda$-Superposition*](https://nekoka-project.github.io/pubs/sup-lam-sup-intro.pdf) (Bentkamp, Blanchette, Nummelin, Tourret, Waldmann; *ACM SIGLOG News* 10(4), 2023).

The survey is short and gives no algorithms, heuristics or ablations. Its calculus content is three ideas: green contexts with ArgCong (Sec. 4.1), complete sets of unifiers interleaved fairly with saturation (Sec. 4.2), and Booleans handled in the calculus with EqHoist, BoolRw and outer clausification (Sec. 4.3). The practical hints are at the end. Vampire's 2023 THF win is credited to lazy unification [Bhayat et al. 2023], ML tuning and general optimization (Sec. 7). The authors' own next step is unification up to flex-flex pairs (Sec. 8).

This plan orders the work by measured payoff on Dev, not by how complete the calculus becomes.

---

## 1. Evidence That Sets the Priorities

From Entries 019-020 of `Notes/thesis_work_log.md` and the oracle-axiom triage (2026-10-29):

- Dev at 1 core and 10 s: Astraea v4 128 against E-HO 171.5 and Vampire 172; 0 unsound everywhere.
- Of the 34 E-solved misses: 23 still time out when given only the axioms E's proof uses (search), 9 are solved that way (premise selection), 2 saturate (missing rule).
- Superposition from clauses with 3 or more literals (refused in `prover.ex:3414` and `:3478`) occurs in 1 of 45 E proofs (LCL717^1).
- Vampire proofs on the gap use `constrained_superposition` in 16 of 47 and AVATAR in 38 of 47.
- Building resolvents takes about 43% of search time; the partner scan takes 1.3%.

So calculus completeness on its own (green demodulation, wide-clause superposition, more Boolean rules) is unlikely to move Dev. The paper's unification ideas aim at the measured bottleneck.

## 2. Current State of the Relevant Code

| Area | Astraea today | $\lambda$-superposition |
| :--- | :--- | :--- |
| Unification | `Calculus.Unify` is eager and bounded: `max_depth: 2, max_unifiers: 2, max_steps: 24`. Flex-flex pairs are not enumerated but closed by pattern unifiers or a trivial binding. Cut-offs are counted in `unification_cutoffs`. | Full CSU enumeration, interleaved fairly with saturation; ongoing work keeps flex-flex pairs as constraints. |
| Unification constraints | `Calculus.Disagreement` (constraint resolution, `constraint_resolution: false`). Off by default because it scans `state.active` linearly (`prover.ex:2771`). | Delayed unification [Bhayat et al. 2023]: disagreement pairs become negative constraint literals. |
| Booleans | `Calculus.BoolHoist` (E `fool_unroll`, on by default) splits formulas in argument positions; equations are skipped there. | EqHoist, BoolRw, outer clausification as simplification. |
| Rewriting positions | No green-subterm notion anywhere in `lib/astraea`. Demodulation can rewrite under λ; `incomplete_reasons/1` reports `:demodulation` when `rewrites > 0`. | Superposition and demodulation only at green positions; ArgCong compensates. |
| Wide clauses | Paramodulation only from and into clauses with at most 2 literals. | Unrestricted, controlled by ordering and selection. |
| Fluid terms | `Calculus.Fluid` behind `fluid_sup: false`. | FluidSup required for completeness. |

## 3. Work Packages, in Order

### WP1: Delayed Unification with Constraint Literals
- **Goal:** replace the depth-2 cut-off with constraints the search can resolve later, and make constraint resolution cheap enough to run by default.
- **Steps:**
  1. When `Unify` reaches its bound on a superposition or resolution partner, emit the conclusion with the remaining disagreement pairs as negative literals `s != t`, instead of dropping the inference. This is the step `Disagreement` already justifies with `{:refl}`, `{:cnf, {:bool_eq, :left}}`, `:paramod` and `:resolve`, so the kernel does not change.
  2. Replace the linear partner scan in `try_constraint_resolution/2` with indexed retrieval on the rigid head (`Engine.HeadIndex` or the discrimination tree), then measure with `constraint_resolution: true` at 2.5 s and 10 s.
  3. Limit constraint literals per clause (Vampire uses a small fixed bound) and weight them in `PassiveQueue` so constrained clauses do not crowd the queue.
- **Check before building:** count how often `unification_cutoffs` fires on the 23 search-gap problems. If it rarely fires there, WP1 does not reach them and WP4 (premise selection) and clause selection come first.
- **Reference:** Bhayat, Rawson, Schoisswohl, *Superposition with Delayed Unification*, CADE-29, 2023; Vampire's `constrained_superposition` in the gap proofs.

### WP2: Unification up to Flex-Flex Pairs
- **Goal:** stop closing flex-flex pairs with the trivial binding, which loses unifiers, and keep them as constraints.
- **Steps:** in `Unify.exhaust/2`, return the remaining non-pattern flex-flex pairs with the substitution; the caller attaches them as constraint literals through the WP1 path. Pattern pairs keep their most general unifier.
- **Gate:** only after WP1 shows a gain; it reuses the same constraint literals.
- **Reference:** Bentkamp, Blanchette, Hetzenberger, Waldmann, *Optimistic Lambda-Superposition* ([PDF](https://nekoka-project.github.io/pubs/optimistic_sup.pdf)).

### WP3: Green-Context Restriction as Pruning
- **Goal:** cut useless superposition and demodulation targets under λ and inside applied-variable arguments.
- **Steps:** add `green_positions/2` to `Calculus.Terms` (positions reachable without entering a binder or an argument of a variable head), and use it to filter targets in superposition and in `Engine.Demodulator`. Add ArgCong on maximal positive functional equations wherever it is not already triggered, so the restriction loses nothing.
- **Measure** as a search-space change (given clauses per proof, Dev count), not as a completeness change. Dropping `:demodulation` from `incomplete_reasons/1` needs the full redundancy argument and is out of scope here.

### WP4: Search and Premise Selection (outside the paper, but the larger share of the gap)
- The 9 premise-selection misses and the clause-selection side of the 23 search misses are not covered by $\lambda$-superposition. They stay the main levers alongside WP1: lazy resolvents (needs a decision on the given-clause loop), non-unit contextual simplify-reflect (E `csr` in 11 of the 23 E proofs), and premise selection.

### WP5: Interleaved Unifier Streams
- **Goal:** fair enumeration for the flex-rigid branches WP1 and WP2 do not absorb.
- **Steps:** turn `Unify` branches into a resumable stream and requeue unfinished streams in the given-clause loop.
- **Gate:** touches the given-clause loop like lazy resolvents; needs the same go-ahead and should share its design.

### Deferred
- **Superposition from wide clauses with EqFact:** 1 of 45 E proofs needs it.
- **EqHoist and BoolRw beyond `BoolHoist`:** no gap problem points to them yet; revisit if a saturated theorem needs an equation hoisted from an argument.
- **FluidSup by default:** keep `fluid_sup` for dedicated portfolio slices; enable more widely only if a slice shows a gain.

## 4. Gates for Every Package

1. **Kernel:** each new step maps to existing `Astraea.ProofChecker` rules; no kernel changes.
2. **Soundness:** 0 false proofs on the CounterSatisfiable and Satisfiable problems in `benchmarks/manifests/tptp_thf0_dev.txt`.
3. **Dev:** `scripts/reference_eval.py` on armix at 1 core, 2.5 s and 10 s, with its own `--run-id`. Dev noise is about ±5 at 2.5 s, so a package counts as a gain only above that.

## 5. References

- Bentkamp, Blanchette, Tourret, Vukmirović. *Superposition for Higher-Order Logic.* JAR 67(1), 2023. [DOI](https://doi.org/10.1007/s10817-022-09649-9). Full rules, side conditions, completeness proof.
- Vukmirović, Bentkamp, Blanchette, Cruanes, Nummelin, Tourret. *Making Higher-Order Superposition Work.* JAR 66(4), 2022. Unifier streams, heuristics, Zipperposition engineering.
- Vukmirović, Blanchette, Schulz. *Extending a High-Performance Prover to Higher-Order Logic.* TACAS 2023. [DOI](https://doi.org/10.1007/978-3-031-30823-9_6). E-HO.
- Bhayat, Rawson, Schoisswohl. *Superposition with Delayed Unification.* CADE-29, 2023.
- Bentkamp, Blanchette, Hetzenberger, Waldmann. *Optimistic Lambda-Superposition.* [PDF](https://nekoka-project.github.io/pubs/optimistic_sup.pdf).
- Code: [Zipperposition](https://github.com/sneeuwballen/zipperposition), [E](https://github.com/eprover/eprover) (`--enable-ho`), [Vampire](https://github.com/vprover/vampire).
