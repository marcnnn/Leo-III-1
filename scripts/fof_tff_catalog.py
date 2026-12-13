#!/usr/bin/env python3
"""Catalogs TPTP FOF/TFF problems from their headers and draws a seeded sample
for the first-order yield comparison (Astraea vs E).

Same exclusion rule as make_train_split.py: no problem in an evaluation
manifest, and no problem whose base name (domain + number, e.g. SEU140) is the
base of any manifest problem (Smoke, Dev, Holdout, extended Dev, CASC-J13), so
no FOF/TFF sibling of an evaluation problem enters training data. Only manifest
names are read. Kept: status Theorem/Unsatisfiable, rating < 1.

usage: fof_tff_catalog.py TPTP_ROOT MANIFEST_DIR OUT_CSV [--sample N --seed S --out-list F]
"""
import argparse, csv, random, re, sys
from pathlib import Path

EXCLUDE = ["tptp_thf0_smoke.txt", "tptp_thf0_dev.txt", "tptp_thf0_holdout.txt",
           "tptp_extended_dev.txt", "casc_j13_manifest.txt"]
BASE = re.compile(r"^([A-Z]{3}\d{3})")


def base(name):
    m = BASE.match(name)
    return m.group(1) if m else name


def header(path):
    info = {}
    with open(path, errors="replace") as f:
        for line in f:
            if not line.strip():
                continue
            if not line.startswith("%"):
                break
            m = re.match(r"%\s*(Status|Rating|SPC)\s*:\s*(\S+)", line)
            if m and m.group(1) not in info:
                info[m.group(1)] = m.group(2)
    return info


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tptp"); ap.add_argument("manifests"); ap.add_argument("out")
    ap.add_argument("--sample", type=int, default=0); ap.add_argument("--seed", type=int, default=13)
    ap.add_argument("--out-list")
    a = ap.parse_args()
    md = Path(a.manifests)
    names = set()
    for f in EXCLUDE:
        names |= {l.strip() for l in (md / f).read_text().splitlines() if l.strip()}
    bases = {base(n) for n in names}
    rows = []
    for p in sorted(Path(a.tptp, "Problems").glob("*/*.p")):
        n = p.stem
        if "+" in n:
            form = "FOF"
        elif "_" in n:
            form = "TFF"
        else:
            continue
        h = header(p)
        spc = h.get("SPC", "")
        try:
            rating = float(h.get("Rating", "nan"))
        except ValueError:
            rating = float("nan")
        lang = spc.split("_")[0] if spc else form
        rows.append(dict(problem=n, domain=n[:3], form=form, lang=lang, spc=spc,
                         status=h.get("Status", ""), rating=rating,
                         arith="ARI" in spc, excluded=(n in names or base(n) in bases)))
    with open(a.out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader(); w.writerows(rows)
    elig = [r for r in rows if not r["excluded"] and r["status"] in ("Theorem", "Unsatisfiable")
            and r["rating"] < 1.0 and r["lang"] in ("FOF", "TF0", "CNF")]
    print(f"{len(rows)} FOF/TFF problems, {len(elig)} eligible", file=sys.stderr)
    for k in ("FOF", "TF0"):
        e = [r for r in elig if r["lang"] == k]
        print(f"  {k}: {len(e)} ({sum(r['arith'] for r in e)} arith)", file=sys.stderr)
    if a.sample:
        rnd = random.Random(a.seed)
        fof = [r for r in elig if r["lang"] == "FOF"]
        tf0 = [r for r in elig if r["lang"] == "TF0" and not r["arith"]]
        tfa = [r for r in elig if r["lang"] == "TF0" and r["arith"]]
        # 2/3 FOF, 2/9 TF0 without arithmetic, 1/9 TF0 with arithmetic
        nf, nt = a.sample * 2 // 3, a.sample * 2 // 9
        pick = rnd.sample(fof, nf) + rnd.sample(tf0, min(nt, len(tf0))) + \
            rnd.sample(tfa, min(a.sample - nf - nt, len(tfa)))
        Path(a.out_list).write_text("".join(f"{r['problem']}\t{r['lang']}{'A' if r['arith'] else ''}\t{r['rating']}\n" for r in sorted(pick, key=lambda r: r["problem"])))
        print(f"sampled {len(pick)} -> {a.out_list}", file=sys.stderr)


if __name__ == "__main__":
    main()
