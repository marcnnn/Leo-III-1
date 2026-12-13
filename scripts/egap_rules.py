#!/usr/bin/env python3
"""Rule enrichment in E proofs: for every inference rule E cites, the share of
E proofs that use it among problems only E solves vs problems both E and
Astraea solve (paired runs from egap_run_*.sh). A rule that is much more common
in E-only proofs points at an Astraea calculus or search gap; its E-only count
bounds how many problems a matching Astraea rule could win.

usage: egap_rules.py RESULT_DIR [--e eprover_ho] [--a astraea] [--min 3]
"""
import argparse, collections, gzip, json, re
from pathlib import Path

SOLVED = {"Theorem", "Unsatisfiable", "ContradictoryAxioms"}
# Clausification and bookkeeping steps say nothing about the calculus.
PLUMBING = {"variable_rename", "split_conjunct", "fof_nnf", "skolemize", "shift_quantors",
            "distribute", "fof_simplification", "assume_negation", "split_equiv",
            "apply_def", "lift_lambdas", "cn", "rw", "spm", "sr", "er", "ef", "pm",
            "csr", "rewrite"}

ap = argparse.ArgumentParser()
ap.add_argument("dir"); ap.add_argument("--e", default="eprover_ho"); ap.add_argument("--a", default="astraea")
ap.add_argument("--min", type=int, default=3); ap.add_argument("--timeout", type=float, default=60)
a = ap.parse_args()
d = Path(a.dir)
rows = {}
for f in d.glob("res_*.jsonl"):
    for l in open(f):
        l = re.sub(r'"wall_s":(\d+),(\d+)', r'"wall_s":\1.\2', l)
        r = json.loads(l)
        rows[(r["problem"], r["prover"])] = r
ok = lambda r: bool(r) and r["status"] in SOLVED and r["wall_s"] <= a.timeout + 1
probs = {p for p, _ in rows}
e_only = [p for p in probs if ok(rows.get((p, a.e))) and not ok(rows.get((p, a.a)))]
both = [p for p in probs if ok(rows.get((p, a.e))) and ok(rows.get((p, a.a)))]


def rules(p):
    f = d / "out" / f"{a.e}_{p}.out.gz"
    if not f.exists():
        return None
    txt = gzip.open(f).read().decode(errors="replace")
    if "SZS output start" not in txt:
        return None
    return set(re.findall(r"inference\(([a-z_]+)", txt))


cnt = {"e_only": collections.Counter(), "both": collections.Counter()}
n = {"e_only": 0, "both": 0}
per_rule_eonly = collections.defaultdict(list)
for grp, ps in (("e_only", e_only), ("both", both)):
    for p in ps:
        rs = rules(p)
        if rs is None:
            continue
        n[grp] += 1
        cnt[grp].update(rs)
        if grp == "e_only":
            for r in rs:
                per_rule_eonly[r].append(p)
print(f"{d.name}: E proofs parsed: e_only {n['e_only']}, both {n['both']}")
print(f"{'rule':26} {'e_only':>8} {'both':>8}  ratio  (all rules, plumbing marked *)")
allr = set(cnt["e_only"]) | set(cnt["both"])
lines = []
for r in allr:
    eo, bo = cnt["e_only"][r], cnt["both"][r]
    if eo + bo < a.min:
        continue
    fe, fb = eo / max(n["e_only"], 1), bo / max(n["both"], 1)
    lines.append((fe / max(fb, 1e-3), r, eo, fe, bo, fb))
for ratio, r, eo, fe, bo, fb in sorted(lines, reverse=True):
    mark = "*" if r in PLUMBING else " "
    print(f"{mark}{r:25} {eo:4} {fe:4.0%} {bo:4} {fb:4.0%}  {min(ratio, 99):5.1f}  "
          + " ".join(sorted(per_rule_eonly[r])[:6]))
