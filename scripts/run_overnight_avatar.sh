#!/usr/bin/env bash
# ============================================================================
# Overnight AVATAR evaluation on armix (see Notes/avatar_overnight_plan.md)
# ============================================================================
# Runs the AVATAR ablation and the new portfolio baselines one after another,
# never in parallel, so their timings do not disturb each other. Before each step
# it waits until the 1-minute load is at most --load-max (other users' jobs), but
# no longer than --max-wait minutes. Everything lands in
# benchmarks/results/avatar_night_<stamp>/ with a load log sampled every minute.
#
# Usage:
#   scripts/run_overnight_avatar.sh --preflight      # compile, fast tests, one smoke run
#   scripts/run_overnight_avatar.sh [--start-at HH:MM] [--load-max 7] [--max-wait 60]
#
# Start detached so it survives the ssh session:
#   tmux new-session -d -s avatar-night 'scripts/run_overnight_avatar.sh --start-at 22:30'
# ============================================================================

set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(dirname "$SCRIPT_DIR")"
ASTRAEA_DIR="$ROOT_DIR/astraea"

export TPTP="${TPTP:-$HOME/.local/share/tptp/TPTP-v9.3.1}"
export PATH="$HOME/.asdf/shims:$HOME/.asdf/bin:$HOME/.local/bin:$PATH"
export ELIXIR_ERL_OPTIONS="+fnu"

PREFLIGHT=false
START_AT=""
LOAD_MAX=7
MAX_WAIT=60

while [ $# -gt 0 ]; do
  case "$1" in
    --preflight) PREFLIGHT=true ;;
    --start-at) START_AT="$2"; shift ;;
    --load-max) LOAD_MAX="$2"; shift ;;
    --max-wait) MAX_WAIT="$2"; shift ;;
    *) echo "unknown option $1"; exit 2 ;;
  esac
  shift
done

load1() {
  if [ -r /proc/loadavg ]; then cut -d' ' -f1 /proc/loadavg; else sysctl -n vm.loadavg | awk '{print $2}'; fi
}

log() { echo "[$(date '+%F %T')] $*"; }

cd "$ASTRAEA_DIR"

if $PREFLIGHT; then
  log "preflight in $ROOT_DIR (load $(load1))"
  elixir --version | tail -1
  mix deps.get && mix compile || { log "compile failed"; exit 1; }
  mix test test/astraea/avatar_fuzz_test.exs test/astraea/prover_avatar_test.exs \
    test/astraea/engine/cdcl_sat_test.exs || { log "tests failed"; exit 1; }
  mix run ../scripts/astraea_avatar_ablation.exs smoke 4 --runs 1 --timeout 500 \
    --csv /tmp/avatar_preflight.csv --force || { log "smoke ablation failed"; exit 1; }
  log "preflight passed"
  exit 0
fi

if [ -n "$START_AT" ]; then
  wait_s=$(( $(date -d "$START_AT" +%s) - $(date +%s) ))
  [ "$wait_s" -lt 0 ] && wait_s=$(( wait_s + 86400 ))
  log "sleeping ${wait_s}s until $START_AT"
  sleep "$wait_s"
fi

STAMP="$(date +%Y%m%d_%H%M)"
OUT="$ROOT_DIR/benchmarks/results/avatar_night_$STAMP"
mkdir -p "$OUT"
exec > >(tee -a "$OUT/run.log") 2>&1

( while true; do echo "$(date '+%T') $(load1)" >> "$OUT/load.log"; sleep 60; done ) &
SAMPLER=$!
trap 'kill $SAMPLER 2>/dev/null' EXIT

{
  echo "host $(hostname), $(nproc 2>/dev/null) cores"
  elixir --version | tail -1
  cat "$ROOT_DIR/PROVENANCE" 2>/dev/null || git -C "$ROOT_DIR" rev-parse HEAD 2>/dev/null || echo "no provenance"
} > "$OUT/provenance.txt"

log "results in $OUT"
mix compile || { log "compile failed"; exit 1; }

wait_for_quiet() {
  local deadline=$(( $(date +%s) + MAX_WAIT * 60 ))
  while awk -v l="$(load1)" -v m="$LOAD_MAX" 'BEGIN { exit !(l > m) }'; do
    if [ "$(date +%s)" -ge "$deadline" ]; then
      log "load $(load1) still above $LOAD_MAX after ${MAX_WAIT} min; starting anyway"
      return
    fi
    sleep 60
  done
}

# step NAME CMD...: waits for a quiet machine, runs CMD, keeps its output in NAME.out
step() {
  local name="$1"; shift
  wait_for_quiet
  log "START $name (load $(load1))"
  if "$@" > "$OUT/$name.out" 2>&1; then
    log "DONE  $name"
  else
    log "FAIL  $name (exit $?), see $name.out"
  fi
  tail -n 25 "$OUT/$name.out" | grep -E "solved|wrong|WRONG|crash|false proofs|vs off" || true
}

EVAL=(mix run ../scripts/astraea_eval_split.exs dev)

# Most important first, so a short night still yields the AVATAR answer.
step ablation_dev_2500 mix run ../scripts/astraea_avatar_ablation.exs dev 7 --runs 2 \
  --csv "$OUT/ablation_dev_2500.csv" --force

for r in 1 2; do
  step "portfolio4_2500_r$r" "${EVAL[@]}" 3 --csv "$OUT/portfolio4_2500_r$r.csv"
done
for r in 1 2; do
  step "wide16_2500_r$r" "${EVAL[@]}" 1 --width 16 --csv "$OUT/wide16_2500_r$r.csv"
done
for r in 1 2; do
  step "wide18_2500_r$r" "${EVAL[@]}" 1 --width 18 --csv "$OUT/wide18_2500_r$r.csv"
done
for r in 1 2; do
  step "portfolio4_10000_r$r" "${EVAL[@]}" 3 --timeout 10000 --csv "$OUT/portfolio4_10000_r$r.csv"
done
step wide16_10000_r1 "${EVAL[@]}" 1 --width 16 --timeout 10000 --csv "$OUT/wide16_10000_r1.csv"

log "all steps finished"
touch "$OUT/DONE"
