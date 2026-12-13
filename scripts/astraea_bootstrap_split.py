#!/usr/bin/env python3
"""Pool and test lists for the relevance bootstrap (Notes/neural_relevance_design.md,
section "Bootstrap without an external oracle").

    python3 scripts/astraea_bootstrap_split.py --tptp ~/.local/share/tptp/TPTP-v9.3.1 \
        --test test.txt --pool-size 250 --thf-size 50 --seed 1 --out pool.txt

The test list is fixed beforehand (one problem per line). The pool is drawn from
eligible TPTP FOF/TFF problems: status Theorem or Unsatisfiable, rating < 1, not
in an evaluation manifest, and no base name (the part before ^ + _ -) shared
with an evaluation manifest or with a test problem. Problems that include an
axiom file of a test problem come first (sharing the library is the point);
the rest of --pool-size is filled at random. --thf-size problems of the THF
training split (tptp_thf0_train.txt) are added, ITP first when a test problem
is an ITP problem. Only problem headers and include lines are read.
"""
import argparse
import random
import re
from pathlib import Path

MANIFESTS = Path(__file__).resolve().parent.parent / "benchmarks" / "manifests"
EVAL = ["tptp_thf0_smoke.txt", "tptp_thf0_dev.txt", "tptp_thf0_holdout.txt",
        "tptp_extended_dev.txt", "casc_j13_manifest.txt"]


def names(path):
    return [l.strip() for l in Path(path).read_text().splitlines() if l.strip()]


def base(name):
    return re.split(r"[\^+_\-]", name, maxsplit=1)[0]


def header(path):
    status = rating = None
    includes = []
    with open(path, errors="replace") as f:
        for line in f:
            if line.startswith("% Status"):
                status = line.split(":", 1)[1].strip()
            elif line.startswith("% Rating"):
                m = re.search(r"\d+\.\d+", line)
                rating = float(m.group()) if m else None
            elif line.startswith("include("):
                includes.append(line.split("'")[1])
    return status, rating, includes


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tptp", required=True)
    ap.add_argument("--test", required=True)
    ap.add_argument("--pool-size", type=int, default=250)
    ap.add_argument("--thf-size", type=int, default=50)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    root = Path(args.tptp)
    test = names(args.test)
    if any("holdout" in t for t in test):
        raise SystemExit("refusing holdout names")
    evaluation = set().union(*(set(names(MANIFESTS / m)) for m in EVAL))
    blocked = {base(n) for n in evaluation} | {base(t) for t in test}

    test_includes = set()
    for t in test:
        p = root / "Problems" / t[:3] / f"{t}.p"
        if p.exists():
            test_includes.update(header(p)[2])

    sharing, other = [], []
    for p in sorted((root / "Problems").glob("*/*.p")):
        name = p.stem
        if not re.search(r"[+_]", name) or "^" in name:
            continue  # FOF (+) and TFF (_) only; THF comes from the train split
        if name in evaluation or base(name) in blocked or name in test:
            continue
        status, rating, includes = header(p)
        if status not in ("Theorem", "Unsatisfiable") or rating is None or rating >= 1.0:
            continue
        (sharing if test_includes.intersection(includes) else other).append(name)

    rng = random.Random(args.seed)
    rng.shuffle(sharing)
    rng.shuffle(other)
    pool = (sharing + other)[: args.pool_size]

    thf = [n for n in names(MANIFESTS / "tptp_thf0_train.txt") if base(n) not in blocked]
    rng.shuffle(thf)
    if any(t.startswith("ITP") for t in test):
        thf.sort(key=lambda n: not n.startswith("ITP"))
    pool += thf[: args.thf_size]

    Path(args.out).write_text("\n".join(pool) + "\n")
    print(f"eligible sharing {len(sharing)}, other {len(other)}; pool {len(pool)} "
          f"({min(len(sharing), args.pool_size)} sharing a test library)")


if __name__ == "__main__":
    main()
