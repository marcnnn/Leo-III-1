#!/usr/bin/env python3
"""Summarizes run_fo.sh results (res_*.jsonl): solved counts per prover and
class, discordant problems, time-to-proof quantiles, Astraea failure classes.

usage: egap_report.py RESULT_DIR [CLASS_TSV] [--timeout 60]
CLASS_TSV: problem<TAB>class lines (e.g. sample360.tsv); default class = domain.
Lines may have a locale-broken wall_s ("17,000"); it is read as seconds.
"""
import collections, json, re, statistics, sys
from pathlib import Path

SOLVED = {"Theorem", "Unsatisfiable", "ContradictoryAxioms"}
WRONG = {"CounterSatisfiable", "Satisfiable"}  # model answers; this script does not know expected statuses
d = Path(sys.argv[1])
to = 60.0
cls = {}
if len(sys.argv) > 2 and not sys.argv[2].startswith("--"):
    for l in open(sys.argv[2]):
        f = l.split()
        cls[f[0]] = f[1] if len(f) > 1 else f[0][:3]
rows = {}
for f in sorted(d.glob("res_*.jsonl")):
    for l in open(f):
        l = re.sub(r'"wall_s":(\d+),(\d+)', r'"wall_s":\1.\2', l)
        r = json.loads(l)
        rows[(r["problem"], r["prover"])] = r
provers = sorted({p for _, p in rows})
probs = sorted({p for p, _ in rows})
def ok(r): return bool(r) and r["status"] in SOLVED and r["wall_s"] <= to + 1
def fail_class(r):
    if r is None: return "missing"
    if r["rc"] == 137 and r["status"] == "none": return "killed(OOM?)"
    if r["status"] in WRONG: return "model:" + r["status"]  # check against the expected status
    if r["status"] in SOLVED: return "late" if not ok(r) else "solved"
    return r["status"]
print(f"{d.name}: {len(probs)} problems, provers {provers}")
groups = collections.defaultdict(list)
for p in probs:
    groups[cls.get(p, "all") if cls else "all"].append(p)
for g in sorted(groups) + ["TOTAL"]:
    ps = probs if g == "TOTAL" else groups[g]
    line = f"  {g:6} n={len(ps):4}"
    for pv in provers:
        line += f"  {pv}={sum(ok(rows.get((p, pv))) for p in ps)}"
    if len(provers) == 2:
        a, b = provers
        sa = {p for p in ps if ok(rows.get((p, a)))}; sb = {p for p in ps if ok(rows.get((p, b)))}
        line += f"  both={len(sa & sb)} only_{a}={len(sa - sb)} only_{b}={len(sb - sa)} union={len(sa | sb)}"
    print(line)
for pv in provers:
    ts = sorted(rows[(p, pv)]["wall_s"] for p in probs if ok(rows.get((p, pv))))
    if ts:
        q = lambda x: ts[min(len(ts) - 1, int(x * len(ts)))]
        print(f"  time {pv}: median {q(.5):.1f}s p90 {q(.9):.1f}s  <=1s {sum(t <= 1.5 for t in ts)} <=10s {sum(t <= 10 for t in ts)}")
    fc = collections.Counter(fail_class(rows.get((p, pv))) for p in probs)
    print(f"  outcome {pv}: {dict(fc)}")
if len(provers) == 2:
    a, b = provers
    both = [p for p in probs if ok(rows.get((p, a))) and ok(rows.get((p, b)))]
    if both:
        ratio = [rows[(p, a)]["wall_s"] / max(rows[(p, b)]["wall_s"], 0.05) for p in both]
        print(f"  on {len(both)} common: median wall {a}/{b} = {statistics.median(ratio):.2f}")
    for x, y in ((a, b), (b, a)):
        only = [p for p in probs if ok(rows.get((p, x))) and not ok(rows.get((p, y)))]
        print(f"  only {x} ({len(only)}): " + " ".join(
            f"{p}[{cls.get(p,'')}:{rows[(p,x)]['wall_s']:.0f}s/{fail_class(rows.get((p,y)))}]" for p in only))
