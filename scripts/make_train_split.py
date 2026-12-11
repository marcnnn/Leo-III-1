#!/usr/bin/env python3
"""Writes benchmarks/manifests/tptp_thf0_train.txt, the training split of the
learned clause evaluation (Astraea.Engine.ClauseModel).

Strict THF0 theorems with rating < 1 that are in none of the evaluation
manifests (Smoke, Dev, Holdout, extended Dev, CASC-J13). Problems that share a
base name with a Dev problem (AGT027^1 vs AGT027^2) are left out as well, so no
variant of an evaluation problem is trained on. Only manifest names are read.
"""
import csv
from pathlib import Path

MANIFESTS = Path(__file__).resolve().parent.parent / "benchmarks" / "manifests"
EXCLUDE = ["tptp_thf0_smoke.txt", "tptp_thf0_dev.txt", "tptp_thf0_holdout.txt",
           "tptp_extended_dev.txt", "casc_j13_manifest.txt"]


def names(file):
    return {l.strip() for l in (MANIFESTS / file).read_text().splitlines() if l.strip()}


def base(name):
    return name.split("^")[0]


def main():
    excluded = set().union(*(names(f) for f in EXCLUDE))
    dev_bases = {base(n) for n in names("tptp_thf0_dev.txt")}
    with open(MANIFESTS / "thf_catalog.csv", newline="") as f:
        rows = list(csv.DictReader(f))
    train = sorted(
        r["problem"] for r in rows
        if r["problem"] not in excluded
        and base(r["problem"]) not in dev_bases
        and r["status"] == "Theorem"
        and r["strict_thf0"] == "True"
        and r["has_th1"] == "False"
        and r["is_bugged"] == "False"
        and r["missing_include"] == "False"
        and float(r["rating"]) < 1.0
    )
    (MANIFESTS / "tptp_thf0_train.txt").write_text("\n".join(train) + "\n")
    print(f"{len(train)} training problems")


if __name__ == "__main__":
    main()
