#!/usr/bin/env python3
"""Cheap syntactic features of THF problems for learned strategy selection
(scripts/astraea_train_selector.exs).

    scripts/problem_text_features.py --split train --split dev --out feats.csv

Counts are taken from the problem text with its includes, once for the whole
problem and once for the conjecture alone, and stored as log(1 + count). Refuses
the holdout split.
"""
import argparse
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TPTP = Path.home() / ".local/share/tptp/TPTP-v9.3.1"

PATTERNS = {
    "lambda": r"\^\s*\[",
    "forall": r"!\s*\[",
    "exists": r"\?\s*\[",
    "type_forall": r"!>",
    "app": r"@",
    "var_app": r"\b[A-Z]\w*\s*@",
    "eq": r"(?<![!<=])=(?![>])",
    "neq": r"!=",
    "iff": r"<=>",
    "imp": r"=>",
    "neg": r"~",
    "choice": r"@@\+|@\+|@@-|@-",
    "pi_sigma": r"!!|\?\?",
    "bool_arg": r"\$o\s*>",
    "pred_type": r">\s*\$o",
    "fun_arg": r"\(\s*\$?\w+\s*>",
    "type_decl": r"\btype\s*,",
    "definition": r"\bdefinition\s*,",
    "axiom": r"\b(?:axiom|hypothesis|lemma)\s*,",
    "true_false": r"\$true|\$false",
    "ite_let": r"\$ite|\$let",
}

FORMULA = re.compile(r"thf\(\s*([^,]+),\s*(\w+)\s*,(.*?)\)\s*\.\s*$", re.S | re.M)


def strip_comments(text):
    return "\n".join(l for l in text.splitlines() if not l.lstrip().startswith("%"))


def read_with_includes(path, seen):
    text = strip_comments(path.read_text(errors="replace"))
    out = [text]
    for inc in re.findall(r"include\(\s*'([^']+)'", text):
        p = TPTP / inc
        if p not in seen and p.exists():
            seen.add(p)
            out.append(read_with_includes(p, seen))
    return "\n".join(out)


def counts(text):
    return [len(re.findall(p, text)) for p in PATTERNS.values()]


def type_order(text):
    """Deepest nesting of parenthesized arrow types, a proxy for type order."""
    best = 0
    for m in re.finditer(r":\s*([^:=]*?>[^.]*?)\)\s*\.", text):
        depth = cur = 0
        for ch in m.group(1):
            if ch == "(":
                cur += 1
                depth = max(depth, cur)
            elif ch == ")":
                cur -= 1
        best = max(best, depth)
    return best


def features(path):
    text = read_with_includes(path, set())
    conj = " ".join(m.group(3) for m in FORMULA.finditer(text) if m.group(2).strip() == "conjecture")
    whole = counts(text)
    c = counts(conj)
    return ([math.log1p(x) for x in whole] + [math.log1p(x) for x in c] +
            [math.log1p(len(text)), math.log1p(len(conj)), float(type_order(text))])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--split", action="append", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    if any("holdout" in s for s in args.split):
        raise SystemExit("refusing the holdout split")
    names = []
    for s in args.split:
        names += (ROOT / "benchmarks/manifests" / f"tptp_thf0_{s}.txt").read_text().split()
    cols = [f"all_{k}" for k in PATTERNS] + [f"conj_{k}" for k in PATTERNS] + ["size", "conj_size", "type_order"]
    with open(args.out, "w") as f:
        f.write("problem," + ",".join(cols) + "\n")
        for n in names:
            p = TPTP / "Problems" / n[:3] / f"{n}.p"
            f.write(n + "," + ",".join(f"{x:.4f}" for x in features(p)) + "\n")


if __name__ == "__main__":
    main()
