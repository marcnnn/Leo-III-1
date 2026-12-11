# Overnight AVATAR Evaluation on armix

**Status:** prepared 2026-10-28, not started. Code changes are uncommitted on `astraea`.
**Scripts:** `scripts/run_overnight_avatar.sh` (runner), `scripts/astraea_avatar_ablation.exs`
(ablation), `scripts/astraea_eval_split.exs` (portfolio baselines, now with `--timeout` and
AVATAR columns).

## 1. Questions

1. Does model-guided AVATAR solve more Dev problems than AVATAR off and than label mode
   (every component active)? Do the branch choices (`:first`, `:last`, `{:random, 1}`) matter?
2. What are the new kernel-checked portfolio numbers after the AVATAR fixes and the
   primitive-substitution crash fix? The 2026-10-27 numbers are stale.
3. Does the 4x longer timeout still add almost nothing (82 vs 84 on 2026-10-27)?
4. Do the two AVATAR branch variants beyond the top 16 (`wide_strategies(18)`) add
   problems the 16 do not solve?

All runs are internal and kernel-checked (no `--competitive`, no external provers), on
Dev only. Holdout stays untouched.

## 2. Runs

Steps run one after another, most important first, so a short night still answers
question 1. Times are worst cases (every problem uses its full budget).

| # | Step | Command (in `astraea/`) | Concurrency | Time |
|---|------|-------------------------|-------------|------|
| 1 | `ablation_dev_2500` | ablation, `sine_tight_unit` and `broad_breadth` x {off, label, model, model_last, model_random}, 2 runs | 7 | ~36 min |
| 2 | `portfolio4_2500_r1/r2` | `eval_split dev 3` (4 default strategies) | 3 problems x 4 workers | 2 x ~5 min |
| 3 | `wide16_2500_r1/r2` | `eval_split dev 1 --width 16` | 1 problem x 16 workers | 2 x ~13 min |
| 4 | `wide18_2500_r1/r2` | `eval_split dev 1 --width 18` | 1 x 18 | 2 x ~13 min |
| 5 | `portfolio4_10000_r1/r2` | `eval_split dev 3 --timeout 10000` | 3 x 4 | 2 x ~17 min |
| 6 | `wide16_10000_r1` | `eval_split dev 1 --width 16 --timeout 10000` | 1 x 16 | ~50 min |

Total about 3 hours of compute. Before each step the runner waits until the 1-minute load
is at most 7 (half of the 14 cores), at most 60 minutes per step, then starts anyway and
the load log shows it. Widths 16 and 18 oversubscribe 14 cores; Entry 018 measured them
the same way, so the numbers stay comparable.

## 3. Before the night

The shared checkout `~/Projects/opensource/Leo-III` on armix is at `74fb5c08` with about 20
uncommitted files from earlier sessions. It must not be touched. The run uses a separate
copy at the same directory depth, so `astraea/mix.exs` still finds `~/Projects/nx_simd` and
`~/Projects/nx_fixed`.

1. **Commit locally** (recommended, so the results map to a commit): the AVATAR fixes, the
   prim-subst fix and model-guided AVATAR as separate commits, plus the scripts.
2. **Sync to armix** (from the local repo root):

   ```sh
   { git rev-parse HEAD; git status --short; } > PROVENANCE
   rsync -a --delete --exclude .git --exclude _build --exclude deps --exclude .elixir_ls \
     --exclude .claude --exclude benchmarks/results \
     ./ armix:Projects/opensource/Leo-III-avatar/
   rm PROVENANCE
   ```

   `--delete` never removes the excluded `benchmarks/results`, so earlier night results on
   armix survive a resync.
3. **Preflight** (about 2 minutes; armix runs Elixir 1.18.3, the Mac 1.20, so this is the
   first compile there): fetches deps, compiles, runs the AVATAR fuzz, prover and SAT tests
   and a 500 ms Smoke ablation.

   ```sh
   ssh armix 'cd Projects/opensource/Leo-III-avatar && scripts/run_overnight_avatar.sh --preflight'
   ```

4. **Start detached** in tmux, so it survives the ssh session:

   ```sh
   ssh armix "cd Projects/opensource/Leo-III-avatar && \
     tmux new-session -d -s avatar-night 'scripts/run_overnight_avatar.sh --start-at 22:30'"
   ```

## 4. During the night

* Progress: `ssh armix 'tail -n 30 Projects/opensource/Leo-III-avatar/benchmarks/results/avatar_night_*/run.log'`
* Load: `.../avatar_night_*/load.log` (one sample per minute)
* Attach: `ssh -t armix tmux attach -t avatar-night` (detach with `Ctrl-b d`)
* Abort: `ssh armix tmux kill-session -t avatar-night`, then kill the remaining `beam.smp`
  of this run by PID (`ps -eo pid,args | grep Leo-III-avatar`). Never `pkill -f` a pattern
  that matches the ssh command itself.
* Finished when `avatar_night_*/DONE` exists.

## 5. In the morning

1. Fetch: `rsync -a armix:Projects/opensource/Leo-III-avatar/benchmarks/results/avatar_night_* benchmarks/results/`
2. Check `load.log`: steps that ran at load above 7 are suspect and get repeated.
3. Evaluate in this order:
   * **Wrong answers:** must be 0 in every step (`WRONG` lines, `false proofs=`). Any wrong
     answer stops the evaluation; reproduce it and add it to `avatar_fuzz_test.exs`.
   * **Crashes:** `crashes` per configuration, `errors=` in the portfolio steps.
   * **Question 1:** solved per mode, averaged over both runs. Dev varies by about +-5, so
     differences of 5 or less mean no effect. The `+N -M vs off` lines show whether a mode
     solves different problems or the same ones; `avatar_splits`, `avatar_models` and
     `avatar_locked` show whether AVATAR fired on the problems that changed.
   * **Question 2:** `portfolio4_2500` and `wide16_2500` are the new reference numbers.
     The old `astraea_dev_2500ms.csv` "racers" row included E and Vampire, so it is not
     directly comparable.
   * **Question 3:** `portfolio4_2500` vs `portfolio4_10000`.
   * **Question 4:** problems solved in `wide18` runs but in no `wide16` run, and their
     `winner` column.
4. Write the work log entry: the two wrong-answer paths, the crash fix, and these numbers
   (internal kernel-checked only).

## 6. Decisions the results feed

* Model-guided AVATAR clearly ahead: enable it in more strategies, then implement
  splitting of guarded clauses and a `:lightest` branch choice.
* No effect: keep AVATAR as an option and return to the unsolved Dev problems (missing
  rules and blowups, as in Entry 019).
* `wide18` adds nothing unique: drop the two variants and the idea of workers on different
  SAT models; otherwise consider sharing conflict clauses between workers.
