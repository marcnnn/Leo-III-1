#!/usr/bin/env python3
"""Summarises reference_eval.py CSVs (WP1 of Notes/benchmark_and_gap_plan.md).

    scripts/reference_report.py benchmarks/results/wp3/dev_1core.csv [more.csv ...]
        [--cactus out.csv]

A configuration is (prover, track, cores, limit), with a named run id (`--run-id v3`)
appended to the prover. Per configuration it prints the
median and range of solved theorems over repeats, unsound answers, solves by rating
bucket (median over repeats), and invalid repeats. A problem counts as solved by a
configuration if a majority of its repeats solved it; on these sets it prints
unique solves, the union, and a pairwise exact McNemar test.
"""

import argparse
import csv
import math
import statistics
from collections import defaultdict

BUCKETS = [(0.0, 0.0, "0.00"), (0.01, 0.33, "0.01-0.33"), (0.34, 0.67, "0.34-0.67"),
           (0.68, 0.99, "0.68-0.99"), (1.0, 1.0, "1.00")]


def bucket(rating):
    r = float(rating)
    return next(name for lo, hi, name in BUCKETS if lo <= r <= hi)


def truthy(v):
    return v in ("True", "true", "1")


def mcnemar(b, c):
    """Two-sided exact McNemar p-value for discordant counts b and c."""
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    p = sum(math.comb(n, i) for i in range(k + 1)) / 2 ** n
    return min(1.0, 2 * p)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("csvs", nargs="+")
    ap.add_argument("--cactus", default=None, help="write solved-vs-time data here")
    args = ap.parse_args()

    rows = []
    for path in args.csvs:
        with open(path, newline="") as f:
            rows += list(csv.DictReader(f))

    runs = defaultdict(lambda: defaultdict(list))  # config -> repeat key -> rows
    for r in rows:
        # Named run ids (`--run-id v3`) mark builds of the same prover apart.
        prover = r["prover"] if r["run_id"][:1].isdigit() else f"{r['prover']}@{r['run_id']}"
        cfg = (prover, r["track"], r["cores"], f"{float(r['limit_s']):g}")
        runs[cfg][(r["run_id"], r["repeat"])].append(r)

    ratings = {r["problem"]: r["rating"] for r in rows}
    theorems = {r["problem"] for r in rows if r["expected_status"] not in ("CounterSatisfiable", "Satisfiable")}
    majority = {}

    print(f"{'config':<34} {'solved med [min-max]':<22} {'unsound':<8} {'invalid':<8} " +
          " ".join(f"{b[2]:>9}" for b in BUCKETS))
    for cfg in sorted(runs):
        reps = runs[cfg]
        solved = [sum(truthy(r["solved"]) for r in rs) for rs in reps.values()]
        unsound = sum(truthy(r["unsound"]) for rs in reps.values() for r in rs)
        invalid = sum(not truthy(rs[0]["valid"]) for rs in reps.values())
        by_bucket = []
        for _, _, name in BUCKETS:
            per_rep = [sum(truthy(r["solved"]) for r in rs if bucket(r["rating"]) == name) for rs in reps.values()]
            total = sum(1 for p in theorems if bucket(ratings[p]) == name)
            by_bucket.append(f"{statistics.median(per_rep):g}/{total}")
        counts = defaultdict(int)
        for rs in reps.values():
            for r in rs:
                counts[r["problem"]] += truthy(r["solved"])
        majority[cfg] = {p for p, c in counts.items() if c * 2 > len(reps)}
        label = "/".join(cfg) + "s"
        print(f"{label:<34} {statistics.median(solved):g} [{min(solved)}-{max(solved)}] n={len(reps):<6} "
              f"{unsound:<8} {invalid:<8} " + " ".join(f"{b:>9}" for b in by_bucket))

    print("\nunique solves (majority of repeats), per time limit and track:")
    groups = defaultdict(list)
    for cfg in majority:
        groups[(cfg[1], cfg[3])].append(cfg)
    for key, cfgs in sorted(groups.items()):
        union = set().union(*(majority[c] for c in cfgs))
        print(f"  {key[0]} {key[1]}s: union {len(union)}")
        for c in cfgs:
            others = set().union(*(majority[o] for o in cfgs if o != c)) if len(cfgs) > 1 else set()
            uniq = sorted(majority[c] - others)
            print(f"    {c[0]:<16} {len(majority[c]):>4}  unique {len(uniq)}: {' '.join(uniq[:12])}{' ...' if len(uniq) > 12 else ''}")
        for i, a in enumerate(cfgs):
            for b in cfgs[i + 1:]:
                only_a = len(majority[a] - majority[b])
                only_b = len(majority[b] - majority[a])
                print(f"    McNemar {a[0]} vs {b[0]}: {only_a} vs {only_b}, p={mcnemar(only_a, only_b):.3g}")

    if args.cactus:
        with open(args.cactus, "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["config", "repeat", "rank", "wall_ms"])
            for cfg, reps in runs.items():
                for key, rs in reps.items():
                    times = sorted(int(r["wall_ms"]) for r in rs if truthy(r["solved"]))
                    for i, t in enumerate(times, 1):
                        w.writerow(["/".join(cfg), key[1], i, t])


if __name__ == "__main__":
    main()
