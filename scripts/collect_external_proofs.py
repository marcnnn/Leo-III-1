#!/usr/bin/env python3
"""Collects E-HO and Vampire proofs for a split (armix), the teachers of the
learned clause evaluation.

    scripts/collect_external_proofs.py --split train --out ~/tmp/train_proofs \
        --limit 10 --jobs 12

For every problem E-HO runs first (`--proof-object`); Vampire only runs when E
gives no proof. Outputs go to `<out>/E_<problem>.out` and `<out>/V_<problem>.out`,
and `<out>/index.csv` records which prover proved what. Problems with an output
already present are skipped, so the script can be restarted.
"""
import argparse
import csv
import math
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HOME = Path.home()
REPO = Path(__file__).resolve().parent.parent
MANIFESTS = REPO / "benchmarks" / "manifests"
TPTP = Path(os.environ.get("TPTP", HOME / ".local/share/tptp/TPTP-v9.3.1"))


def eprover(path, limit):
    return [str(HOME / "tools/eprover-ho/bin/eprover-ho"), "-s", "--proof-object",
            "--auto-schedule", f"--cpu-limit={math.ceil(limit)}", str(path)]


def vampire(path, limit):
    return [str(HOME / "tools/vampire/bin/vampire"), "--mode", "casc",
            "-t", f"{math.ceil(limit * 10)}d", str(path)]


def proved(text):
    return ("SZS status Theorem" in text or "SZS status Unsatisfiable" in text) \
        and "SZS output start" in text


def run(argv, limit):
    env = dict(os.environ, TPTP=str(TPTP))
    try:
        out = subprocess.run(argv, capture_output=True, text=True, env=env,
                             timeout=limit + 5, cwd=str(TPTP))
        return out.stdout + out.stderr
    except subprocess.TimeoutExpired as e:
        return (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")


def job(row, out, limit):
    name = row["problem"]
    path = TPTP / row["rel_path"]
    for tag, adapter in (("E", eprover), ("V", vampire)):
        file = out / f"{tag}_{name}.out"
        if file.exists():
            text = file.read_text(errors="replace")
        else:
            text = run(adapter(path, limit), limit)
            file.write_text(text)
        if proved(text):
            return name, tag
    return name, ""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--split", default="train")
    ap.add_argument("--out", required=True)
    ap.add_argument("--limit", type=float, default=10)
    ap.add_argument("--jobs", type=int, default=12)
    args = ap.parse_args()

    if "holdout" in args.split:
        raise SystemExit("refusing the holdout split")
    out = Path(args.out).expanduser()
    out.mkdir(parents=True, exist_ok=True)
    names = [l.strip() for l in (MANIFESTS / f"tptp_thf0_{args.split}.txt").read_text().splitlines() if l.strip()]
    with open(MANIFESTS / "thf_catalog.csv", newline="") as f:
        catalog = {r["problem"]: r for r in csv.DictReader(f)}

    with ThreadPoolExecutor(args.jobs) as pool, open(out / "index.csv", "w") as idx:
        idx.write("problem,prover\n")
        for i, (name, tag) in enumerate(pool.map(lambda n: job(catalog[n], out, args.limit), names), 1):
            idx.write(f"{name},{tag}\n")
            idx.flush()
            if i % 100 == 0:
                print(f"{i}/{len(names)}", flush=True)


if __name__ == "__main__":
    main()
