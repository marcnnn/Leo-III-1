#!/usr/bin/env python3
"""Runs an overnight comparative benchmark across CASC-J13 THF problems on armix.

Evaluates:
  1. Astraea (newest 16-wide portfolio with FluidSup, Stated Induction, DiscriminationTree,
              and optional competitive CASC racers)
  2. Leo-III 1.8.1 (stock, no external prover)
  3. ShotTx (multi-agent blackboard tableau prover for STT)

Matched external-prover configurations (both provers get the same external
provers and use them the same way, by cooperation during search, never by racing
them on the original problem):
  leo3_e / astraea_e        first-order E only, as in Leo-III's CASC entries
                            (`--atp e=eprover`, contrib/portfolio/run_portfolio)
  leo3_casc / astraea_casc  E-HO, Vampire and cvc5, the external provers of the
                            `astraea` competitive mode, all of them CASC THF entrants
Astraea cooperates from one portfolio worker, with Leo-III's encoding and defaults (15 s per
call, every 35 iterations, at most 2 calls at once) and, like Leo-III, accepts
external answers it cannot reconstruct (`trust_external`); the `verification`
column tells kernel-checked answers apart from trusted ones.

Problems are executed sequentially to avoid CPU cache and memory interference.
Real-time progress is streamed to CSV.
"""

import argparse
import csv
import json
import math
import os
import re
import signal
import subprocess
import sys
import threading
import time
from datetime import datetime
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
MANIFEST = REPO / "benchmarks" / "manifests" / "casc_j13_manifest.txt"
RESULTS_DIR = REPO / "benchmarks" / "results"

STATUS_RE = re.compile(r"^% SZS status (\w+)", re.M)

FIELDS = [
    "problem", "division", "prover", "timeout_s", "szs_status", "solved",
    "wall_s", "timestamp", "verification", "detail"
]

ANSWER_RE = re.compile(r"^% Astraea answer: (\w+)", re.M)

# External provers of the matched configurations: Astraea spec names and Leo-III
# `--atp name=path` arguments (Leo-III drives cvc5 through its cvc4 interface).
EXTERNALS = {
    "e": {"astraea": ["eprover"], "leo3": [("e", "tools/eprover/bin/eprover")]},
    "casc": {
        "astraea": ["eprover_ho", "vampire", "cvc5"],
        "leo3": [
            ("e", "tools/eprover-ho/bin/eprover-ho"),
            ("vampire", "tools/vampire/bin/vampire"),
            ("cvc4", "tools/cvc5/bin/cvc5"),
        ],
    },
}


def run_cmd_with_timeout(cmd, cwd, env, timeout_s):
    t0 = time.monotonic()
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        start_new_session=True,
    )
    killed = threading.Event()

    def kill_proc():
        killed.set()
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass

    timer = threading.Timer(timeout_s + 2.0, kill_proc)
    timer.start()
    try:
        out_bytes, _ = proc.communicate(timeout=timeout_s + 4.0)
        out = out_bytes.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        kill_proc()
        out = ""
    finally:
        timer.cancel()
        kill_proc()

    wall_s = time.monotonic() - t0
    m = STATUS_RE.search(out)
    if m:
        status = m.group(1)
    elif killed.is_set():
        status = "Timeout"
    else:
        status = "GaveUp"

    solved = 1 if status in ("Theorem", "Unsatisfiable", "ContradictoryAxioms") else 0
    a = ANSWER_RE.search(out)
    return {
        "status": status,
        "solved": solved,
        "wall_s": round(wall_s, 3),
        "verification": a.group(1) if a else "",
        "out_snippet": out[:300].replace("\n", " ").strip()
    }


def main():
    parser = argparse.ArgumentParser(description="Run CASC-J13 comparison benchmark")
    parser.add_argument("--timeout", type=float, default=30.0, help="Per-problem timeout in seconds (default: 30.0)")
    parser.add_argument("--limit", type=int, default=None, help="Limit number of problems to test (default: all 400)")
    parser.add_argument("--provers", nargs="+", default=["astraea", "leo3", "shottx"],
                        help="Provers to run (e.g. astraea, astraea_internal, leo3, shottx)")
    parser.add_argument("--astraea-mode", choices=["competitive", "internal", "cli"], default="competitive",
                        help="Astraea execution mode: competitive (wide-16 + external racers, default), internal (wide-16 pure LCF), or cli (legacy scheduled run)")
    parser.add_argument("--out", type=str, default=None, help="Output CSV path")
    args = parser.parse_args()

    tptp_root = os.environ.get("TPTP", os.path.expanduser("~/.local/share/tptp/TPTP-v9.3.1"))
    if not os.path.isdir(tptp_root):
        sys.exit(f"TPTP root directory not found at {tptp_root}")

    home = Path.home()
    env = dict(
        os.environ,
        TPTP=tptp_root,
        PATH=f"{home}/.asdf/shims:{home}/.cargo/bin:{home}/tools/jdk/bin:{home}/tools/leo3/bin:{home}/tools/eprover-ho/bin:{home}/tools/eprover/bin:{home}/tools/vampire/bin:{home}/tools/cvc5/bin:{os.environ.get('PATH', '')}",
        ELIXIR_ERL_OPTIONS="+fnu",
        LC_ALL="en_US.UTF-8",
        LANG="en_US.UTF-8"
    )

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    out_csv = Path(args.out) if args.out else (RESULTS_DIR / f"casc_j13_comparison_{int(args.timeout)}s_{stamp}.csv")
    out_json = out_csv.with_suffix(".json")

    problems = [l.strip() for l in MANIFEST.read_text().splitlines() if l.strip()]
    if args.limit:
        problems = problems[:args.limit]

    print(f"=== Starting CASC-J13 Comparative Benchmark ===")
    print(f"Problems: {len(problems)} (TNE: 100, TEQ: 300)")
    print(f"Timeout per problem: {args.timeout}s")
    print(f"Provers: {args.provers} (Astraea mode: {args.astraea_mode})")
    print(f"Output: {out_csv}")
    print("-" * 60)

    results = []
    with open(out_csv, "w", newline="", buffering=1) as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS)
        writer.writeheader()

        for idx, prob in enumerate(problems, 1):
            dom = prob[:3]
            prob_path = Path(tptp_root) / "Problems" / dom / f"{prob}.p"
            division = "TNE" if idx <= 100 else "TEQ"

            if not prob_path.exists():
                print(f"[{idx}/{len(problems)}] {prob} NOT FOUND at {prob_path}, skipping")
                continue

            print(f"[{idx}/{len(problems)}] ({division}) {prob}:")

            for prover in args.provers:
                if prover in ("astraea_e", "astraea_casc"):
                    timeout_ms = int(args.timeout * 1000)
                    names = EXTERNALS[prover.split("_", 1)[1]]["astraea"]
                    coop = ", ".join(f"{{:{n}, [timeout_ms: 15_000, encoding: :leo3]}}" for n in names)
                    elixir_expr = (
                        f'alias Astraea.Portfolio;\n'
                        f'coop = [cooperate: [{coop}], cooperate_interval: 35, cooperate_max_jobs: 2];\n'
                        f'strategies = Portfolio.wide_strategies(16) |> List.update_at(0, fn {{n, o}} -> {{n, o ++ coop}} end);\n'
                        f'path = "{prob_path}";\n'
                        f'opts = [tptp_root: "{tptp_root}", timeout_ms: {timeout_ms}, trust_external: true, strategies: strategies];\n'
                        f'res = Portfolio.prove_file(path, opts);\n'
                        f'kind = case res do\n'
                        f'  {{:proved, _, %{{external_assist: _}}}} -> "lcf_external_assist"\n'
                        f'  {{:proved, _, _}} -> "lcf"\n'
                        f'  {{:proved_external, _}} -> "trusted_external"\n'
                        f'  _ -> "none"\n'
                        f'end;\n'
                        f'status_str = res |> Portfolio.szs_status() |> Atom.to_string() |> Macro.camelize();\n'
                        f'IO.puts("% SZS status #{{status_str}} for #{{Path.basename(path)}}");\n'
                        f'IO.puts("% Astraea answer: #{{kind}}")\n'
                    )
                    cmd = ["mix", "run", "-e", elixir_expr]
                    cwd = REPO / "astraea"
                elif prover in ("leo3_e", "leo3_casc"):
                    atps = EXTERNALS[prover.split("_", 1)[1]]["leo3"]
                    cmd = ["leo3", str(prob_path), "-t", str(max(1, int(math.ceil(args.timeout)))), "-p"]
                    for name, rel in atps:
                        cmd += ["--atp", f"{name}={home / rel}"]
                    cwd = REPO
                elif prover in ("astraea", "astraea_competitive", "astraea_internal"):
                    mode = "internal" if prover == "astraea_internal" else ("competitive" if prover == "astraea_competitive" else args.astraea_mode)
                    timeout_ms = int(args.timeout * 1000)
                    if mode == "cli":
                        cmd = [
                            "mix", "run", "-e",
                            f'Astraea.CLI.main(["{prob_path}", "-t", "{int(math.ceil(args.timeout))}"])'
                        ]
                    else:
                        comp_flag = "true" if mode == "competitive" else "false"
                        elixir_expr = (
                            f'alias Astraea.{{Portfolio, TptpCorpus}};\n'
                            f'root = "{tptp_root}";\n'
                            f'path = "{prob_path}";\n'
                            f'opts = [tptp_root: root, timeout_ms: {timeout_ms}, competitive: {comp_flag}, strategies: Portfolio.wide_strategies(16)];\n'
                            f'res = Portfolio.prove_file(path, opts);\n'
                            f'status_str = res |> Portfolio.szs_status() |> Atom.to_string() |> Macro.camelize();\n'
                            f'IO.puts("% SZS status #{{status_str}} for #{{Path.basename(path)}}")\n'
                        )
                        cmd = ["mix", "run", "-e", elixir_expr]
                    cwd = REPO / "astraea"
                elif prover == "leo3":
                    cmd = [
                        "leo3", str(prob_path),
                        "-t", str(max(1, int(math.ceil(args.timeout)))),
                        "-p"
                    ]
                    cwd = REPO
                elif prover == "shottx":
                    cmd = [
                        str(home / "ShotTx" / "shot_tx"),
                        "--szs",
                        "-t", str(int(args.timeout * 1000)),
                        str(prob_path)
                    ]
                    cwd = home / "ShotTx"
                else:
                    continue

                res = run_cmd_with_timeout(cmd, cwd, env, args.timeout)
                row = {
                    "problem": prob,
                    "division": division,
                    "prover": prover,
                    "timeout_s": args.timeout,
                    "szs_status": res["status"],
                    "solved": res["solved"],
                    "wall_s": res["wall_s"],
                    "timestamp": datetime.now().isoformat(),
                    "verification": res["verification"],
                    "detail": res["out_snippet"]
                }
                writer.writerow(row)
                results.append(row)

                mark = "✓ SOLVED" if res["solved"] else f"✗ {res['status']}"
                print(f"    {prover:<8}: {mark:<12} ({res['wall_s']}s) {res['verification']}")

    # Summarize
    summary = {}
    for prover in args.provers:
        p_res = [r for r in results if r["prover"] == prover]
        tne_solved = sum(r["solved"] for r in p_res if r["division"] == "TNE")
        teq_solved = sum(r["solved"] for r in p_res if r["division"] == "TEQ")
        tot_solved = sum(r["solved"] for r in p_res)
        avg_time = sum(r["wall_s"] for r in p_res if r["solved"]) / max(1, tot_solved)
        summary[prover] = {
            "total_tested": len(p_res),
            "total_solved": tot_solved,
            "tne_solved": tne_solved,
            "teq_solved": teq_solved,
            "avg_solve_time_s": round(avg_time, 2),
            "verified_solved": sum(r["solved"] for r in p_res if r["verification"].startswith("lcf")),
            "trusted_solved": sum(r["solved"] for r in p_res if r["verification"] == "trusted_external")
        }

    with open(out_json, "w") as f:
        json.dump(summary, f, indent=2)

    print("\n=== FINAL BENCHMARK SUMMARY ===")
    for prover, stats in summary.items():
        print(f"{prover:<8}: Total={stats['total_solved']}/{stats['total_tested']} (TNE: {stats['tne_solved']}/100, TEQ: {stats['teq_solved']}/300) AvgSolveTime={stats['avg_solve_time_s']}s")


if __name__ == "__main__":
    main()
