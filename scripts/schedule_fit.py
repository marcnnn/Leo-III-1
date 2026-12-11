#!/usr/bin/env python3
"""Fits a sequential strategy schedule from per-strategy results (WP9 of
Notes/benchmark_and_gap_plan.md).

    scripts/schedule_fit.py per_strategy.csv --budget 1.6 --slices 1 2 3 4 6

The input is the CSV of scripts/astraea_per_strategy.exs: one row per problem and
strategy with the result and the time it took. A schedule of k strategies gives
each an equal slice of budget / k seconds, and a problem counts as solved if one
of them proved it within its slice. Strategies are chosen greedily (most new
problems first). Every k is scored by 5-fold cross-validation over problems: the
schedule is fitted on four folds and counted on the fifth, and the held-out counts
are summed. The training score of the schedule fitted on all problems is printed
next to it, followed by that schedule.
"""

import argparse
import csv
import random
from collections import defaultdict

THEOREM = {"Theorem", "ContradictoryAxioms"}


def load(path):
    times = defaultdict(dict)  # problem -> strategy -> ms of a proof
    problems, strategies = set(), set()
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            if row["status"] not in THEOREM:
                continue
            problems.add(row["problem"])
            strategies.add(row["strategy"])
            if row["result"] == "proved" and row["ms"]:
                times[row["problem"]][row["strategy"]] = int(row["ms"])
    return times, sorted(problems), sorted(strategies)


def solved(times, problems, strategy, slice_ms):
    return {p for p in problems if times[p].get(strategy, 1e18) <= slice_ms}


def fit(times, problems, strategies, k, slice_ms):
    chosen, covered = [], set()
    for _ in range(k):
        best = max((s for s in strategies if s not in chosen),
                   key=lambda s: (len(solved(times, problems, s, slice_ms) - covered), s))
        chosen.append(best)
        covered |= solved(times, problems, best, slice_ms)
    return chosen, covered


def score(times, problems, schedule, slice_ms):
    return len(set().union(*(solved(times, problems, s, slice_ms) for s in schedule)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("csv")
    ap.add_argument("--budget", type=float, default=1.6, help="search seconds after start-up")
    ap.add_argument("--slices", type=int, nargs="+", default=[1, 2, 3, 4, 6, 8])
    ap.add_argument("--overhead-ms", type=int, default=30, help="cost of starting a slice")
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()

    times, problems, strategies = load(args.csv)
    shuffled = problems[:]
    random.Random(args.seed).shuffle(shuffled)
    folds = [shuffled[i::5] for i in range(5)]
    print(f"{len(problems)} theorems, {len(strategies)} strategies, budget {args.budget:g} s")
    for k in args.slices:
        slice_ms = args.budget * 1000 / k - args.overhead_ms
        held_out = 0
        for i, test in enumerate(folds):
            train = [p for j, f in enumerate(folds) if j != i for p in f]
            schedule, _ = fit(times, train, strategies, k, slice_ms)
            held_out += score(times, test, schedule, slice_ms)
        schedule, covered = fit(times, problems, strategies, k, slice_ms)
        print(f"k={k} slice={slice_ms:.0f} ms: cross-validated {held_out}, training {len(covered)}: {', '.join(schedule)}")


if __name__ == "__main__":
    main()
