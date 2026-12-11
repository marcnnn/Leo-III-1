#!/usr/bin/env python3
"""Runs reference provers and Astraea on a TPTP split under identical conditions
(WP1 of Notes/benchmark_and_gap_plan.md) and writes one CSV row per problem and run.

    scripts/reference_eval.py --provers eprover-ho vampire astraea --track 1core \
        --limit 2.5 --repeats 3 --split dev --out benchmarks/results/ref_dev.csv

Every prover is started once per problem as an OS process, pinned with
`taskset -c` to its own cores, and killed (whole process group, SIGKILL) when the
wall-clock limit from process start runs out, so JVM and BEAM start-up count
against the limit. A problem counts as answered if the SZS status line was printed
before the kill. CPU time is user + sys of the process tree from wait4().

Tracks: `1core` gives every problem one core (concurrency 14), `Ncore` gives it
--cores cores (default 4, concurrency 14 / cores) and tells the prover to use them.

The 1-minute load is sampled at the start, the end and every 60 s. The load also
counts the provers' own helper processes and threads, so validity is decided by
foreign CPU instead: the CPU time of all processes outside the harness's own
process sessions, read from /proc. A run whose foreign CPU averaged more than one
core is marked INVALID in its `valid` column (`foreign_cores` gives the value).

Only the smoke and dev splits are accepted, unless --final is given together with
the manifest's sha256 from manifest_lock.json.

--dry-run prints the command of every adapter for the first problem and exits.
--self-test checks the SZS parsing on recorded outputs.
"""

import argparse
import csv
import hashlib
import json
import math
import os
import queue
import re
import signal
import subprocess
import sys
import threading
import time
import uuid
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HOME = Path.home()
REPO = Path(__file__).resolve().parent.parent
MANIFESTS = REPO / "benchmarks" / "manifests"
SPLITS = {"smoke": "tptp_thf0_smoke.txt", "dev": "tptp_thf0_dev.txt"}
TOTAL_CORES = os.cpu_count() or 1

STATUS_RE = re.compile(r"^[%#]?\s*SZS status (\w+)", re.M)
THEOREM = {"Theorem", "Unsatisfiable", "ContradictoryAxioms"}
NON_THEOREM = {"CounterSatisfiable", "Satisfiable"}

FIELDS = [
    "run_id", "prover", "version", "track", "cores", "limit_s", "repeat", "problem",
    "expected_status", "rating", "szs_status", "solved", "unsound", "wall_ms", "cpu_ms",
    "load_start", "load_end", "foreign_cores", "valid", "lcf_verified",
]


def tool(*parts):
    return str(HOME.joinpath("tools", *parts))


# Each adapter returns (argv, extra environment) for a problem, a limit in seconds
# and a core count. The flags are the ones checked in WP2 (thesis log).
def eprover_ho(path, limit, cores):
    argv = [tool("eprover-ho", "bin", "eprover-ho"), "-s", f"--cpu-limit={math.ceil(limit)}"]
    argv.append("--auto-schedule" if cores == 1 else f"--auto-schedule={cores}")
    return argv + [path], {}


def vampire(path, limit, cores):
    argv = [tool("vampire", "bin", "vampire"), "--mode", "casc", "-t", f"{math.ceil(limit * 10)}d"]
    if cores > 1:
        argv += ["--cores", str(cores)]
    return argv + [path], {}


def zipperposition(path, limit, cores):
    # The CASC portfolio script of Zipperposition (WP2), with its own parallelism.
    script = os.environ.get("ZIP_PORTFOLIO", str(HOME / "tools" / "zipperposition" / "portfolio.sh"))
    return [script, path, str(math.ceil(limit)), str(cores)], {}


def leo3(path, limit, cores):
    # Leo-III takes whole seconds; the harness kills it at the real limit.
    return [tool("leo3", "bin", "leo3"), path, "-t", str(math.ceil(limit))], {}


def astraea(path, limit, cores):
    release = os.environ.get("ASTRAEA_RELEASE", str(HOME / "tmp" / "astraea-bench" / "astraea" / "_build" / "prod" / "rel" / "astraea"))
    argv = [str(Path(release) / "bin" / "astraea"), path, "-t", f"{limit:g}", "-n", str(cores)]
    # Dirty schedulers and async threads limited to the cores the problem gets.
    return argv, {"ELIXIR_ERL_OPTIONS": f"+fnu +S {cores}:{cores} +SDcpu {cores}:{cores} +SDio 1 +A 1"}


ADAPTERS = {
    "eprover-ho": eprover_ho,
    "vampire": vampire,
    "zipperposition": zipperposition,
    "leo3": leo3,
    "astraea": astraea,
}

VERSION_CMDS = {
    "eprover-ho": [tool("eprover-ho", "bin", "eprover-ho"), "--version"],
    "vampire": [tool("vampire", "bin", "vampire"), "--version"],
    "leo3": [tool("leo3", "bin", "leo3"), "--version"],
}


def version(prover):
    if prover == "astraea":
        release = os.environ.get("ASTRAEA_RELEASE", "")
        commit = subprocess.run(["git", "-C", str(REPO), "rev-parse", "--short", "HEAD"],
                                capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "-C", str(REPO), "status", "--porcelain", "astraea/lib"],
                               capture_output=True, text=True).stdout.strip()
        return f"{commit}{'+dirty' if dirty else ''}{' ' + release if release else ''}"
    if prover == "zipperposition":
        return os.environ.get("ZIP_VERSION", "unknown")
    try:
        out = subprocess.run(VERSION_CMDS[prover], capture_output=True, text=True, timeout=30)
        return (out.stdout + out.stderr).strip().splitlines()[0]
    except (OSError, subprocess.TimeoutExpired, IndexError):
        return "unknown"


def szs_status(output):
    statuses = STATUS_RE.findall(output)
    return statuses[0] if statuses else ""


def load1():
    try:
        return float(Path("/proc/loadavg").read_text().split()[0])
    except OSError:
        return os.getloadavg()[0]


OWN_SESSIONS = set()


def foreign_cpu_ticks():
    """CPU ticks of all processes outside the harness and the provers it started."""
    own = OWN_SESSIONS | {os.getsid(0)}
    total = 0
    for d in Path("/proc").iterdir() if Path("/proc/stat").exists() else []:
        if not d.name.isdigit():
            continue
        try:
            fields = (d / "stat").read_text().rsplit(")", 1)[1].split()
        except OSError:
            continue
        # After the command: state ppid pgrp session ... utime(12) stime(13)
        if int(fields[3]) not in own:
            total += int(fields[11]) + int(fields[12])
    return total


def load_entries(split, final_hash):
    manifest = MANIFESTS / SPLITS.get(split, split)
    if split not in SPLITS:
        lock = json.loads((MANIFESTS / "manifest_lock.json").read_text())
        digest = hashlib.sha256(manifest.read_bytes()).hexdigest()
        if not final_hash or final_hash != digest or digest not in json.dumps(lock):
            sys.exit(f"refusing split {split}: only smoke and dev, or --final with the locked sha256")
    names = [l.strip() for l in manifest.read_text().splitlines() if l.strip()]
    with open(MANIFESTS / "thf_catalog.csv", newline="") as f:
        catalog = {row["problem"]: row for row in csv.DictReader(f)}
    return [catalog[n] for n in names]


def run_one(argv, env, cwd, limit, cpus):
    if cpus and sys.platform.startswith("linux"):
        argv = ["taskset", "-c", ",".join(map(str, cpus))] + argv
    t0 = time.monotonic()
    proc = subprocess.Popen(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, start_new_session=True)
    OWN_SESSIONS.add(proc.pid)
    chunks = []
    reader = threading.Thread(target=lambda: chunks.append(proc.stdout.read()), daemon=True)
    reader.start()

    def kill():
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    timer = threading.Timer(limit, kill)
    timer.start()
    _, _, usage = os.wait4(proc.pid, 0)
    wall = time.monotonic() - t0
    timer.cancel()
    kill()  # descendants that outlived the leader
    OWN_SESSIONS.discard(proc.pid)
    reader.join(5)
    output = b"".join(c for c in chunks if c).decode(errors="replace")
    cpu = usage.ru_utime + usage.ru_stime
    return output, wall, cpu


def evaluate(args):
    entries = load_entries(args.split, args.final)
    if args.limit_problems:
        entries = entries[: args.limit_problems]
    cores = 1 if args.track == "1core" else args.cores
    concurrency = args.concurrency or max(1, TOTAL_CORES // cores)
    tptp = os.environ.get("TPTP", str(HOME / ".local" / "share" / "tptp" / "TPTP-v9.3.1"))
    env = dict(os.environ, TPTP=tptp)
    run_id = args.run_id or time.strftime("%Y%m%d_%H%M%S_") + uuid.uuid4().hex[:6]

    if args.dry_run:
        path = str(Path(tptp) / entries[0]["rel_path"])
        for name in args.provers:
            argv, extra = ADAPTERS[name](path, args.limit, cores)
            print(name, " ".join(f"{k}={v}" for k, v in extra.items()), " ".join(argv))
        return

    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    fresh = not out.exists()
    sink = open(out, "a", newline="")
    writer = csv.DictWriter(sink, fieldnames=FIELDS)
    if fresh:
        writer.writeheader()
    lock = threading.Lock()

    core_sets = queue.Queue()
    for i in range(concurrency):
        core_sets.put(list(range(i * cores, (i + 1) * cores)) if i * cores + cores <= TOTAL_CORES else None)

    for prover in args.provers:
        ver = version(prover)
        for rep in range(1, args.repeats + 1):
            loads = [load1()]
            ticks0, t_start = foreign_cpu_ticks(), time.monotonic()
            stop = threading.Event()

            def sample():
                while not stop.wait(60):
                    loads.append(load1())

            sampler = threading.Thread(target=sample, daemon=True)
            sampler.start()
            rows = []

            def job(entry):
                path = str(Path(tptp) / entry["rel_path"])
                argv, extra = ADAPTERS[prover](path, args.limit, cores)
                cpus = core_sets.get()
                try:
                    output, wall, cpu = run_one(argv, dict(env, **extra), tptp, args.limit, cpus)
                finally:
                    core_sets.put(cpus)
                status = szs_status(output)
                expected = entry["status"]
                solved = status in THEOREM and expected not in NON_THEOREM
                if args.keep_output:
                    d = Path(args.keep_output) / f"{prover}_{args.track}_{args.limit:g}_r{rep}"
                    d.mkdir(parents=True, exist_ok=True)
                    (d / f"{entry['problem']}.out").write_text(output)
                row = {
                    "run_id": run_id, "prover": prover, "version": ver, "track": args.track,
                    "cores": cores, "limit_s": args.limit, "repeat": rep,
                    "problem": entry["problem"], "expected_status": expected,
                    "rating": entry["rating"], "szs_status": status, "solved": solved,
                    "unsound": status in THEOREM and expected in NON_THEOREM,
                    "wall_ms": round(wall * 1000), "cpu_ms": round(cpu * 1000),
                    # Astraea prints Theorem only for kernel-checked refutations.
                    "lcf_verified": solved if prover == "astraea" else "",
                }
                with lock:
                    rows.append(row)
                    if len(rows) % 25 == 0:
                        print(f"  {prover} r{rep}: {len(rows)}/{len(entries)} "
                              f"solved={sum(r['solved'] for r in rows)} load={load1():.1f}", flush=True)
                return row

            with ThreadPoolExecutor(concurrency) as pool:
                list(pool.map(job, entries))
            stop.set()
            loads.append(load1())
            # Processes that ended during the run drop out of the second sample, so
            # this is a lower bound; long-running foreign jobs are what it is for.
            foreign = max(0, foreign_cpu_ticks() - ticks0) / os.sysconf("SC_CLK_TCK") / (time.monotonic() - t_start)
            valid = foreign <= 1.0
            for row in rows:
                row.update(load_start=loads[0], load_end=loads[-1], foreign_cores=round(foreign, 2), valid=valid)
                writer.writerow(row)
            sink.flush()
            unsound = [r["problem"] for r in rows if r["unsound"]]
            print(f"{prover} {args.track} {args.limit:g}s r{rep}: solved {sum(r['solved'] for r in rows)}"
                  f"/{len(rows)}, unsound {len(unsound)} {unsound}, load max {max(loads):.1f}, foreign {foreign:.2f} cores"
                  f"{'' if valid else ' INVALID'}", flush=True)
    sink.close()


def self_test():
    cases = {
        "% SZS status Theorem for SYO026^1\n% SZS output start Proof": "Theorem",
        "# SZS status Theorem\n# SZS output start CNFRefutation": "Theorem",
        "% Detected a higher-order problem\n% SZS status CounterSatisfiable for X": "CounterSatisfiable",
        "% SZS status Timeout for X": "Timeout",
        "SZS status Unsatisfiable": "Unsatisfiable",
        "% Time limit reached!\n": "",
    }
    for text, want in cases.items():
        got = szs_status(text)
        assert got == want, (text, got, want)
    print(f"self-test: {len(cases)} cases passed")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--provers", nargs="+", choices=sorted(ADAPTERS), default=["astraea"])
    p.add_argument("--track", choices=["1core", "Ncore"], default="1core")
    p.add_argument("--cores", type=int, default=4, help="cores per problem on the Ncore track")
    p.add_argument("--concurrency", type=int, default=None, help="default: cpu_count / cores")
    p.add_argument("--limit", type=float, default=2.5, help="wall-clock limit in seconds")
    p.add_argument("--repeats", type=int, default=1)
    p.add_argument("--split", default="dev")
    p.add_argument("--final", default=None, help="sha256 of a locked manifest other than smoke/dev")
    p.add_argument("--limit-problems", type=int, default=None)
    p.add_argument("--out", default=str(REPO / "benchmarks" / "results" / "reference.csv"))
    p.add_argument("--keep-output", default=None, help="directory for raw prover outputs")
    p.add_argument("--run-id", default=None)
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args()
    if args.self_test:
        self_test()
    else:
        evaluate(args)


if __name__ == "__main__":
    main()
