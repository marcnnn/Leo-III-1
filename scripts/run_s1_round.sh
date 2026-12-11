#!/usr/bin/env bash
# One round of the System-One training loop on armix (Notes/nx_proof_guidance_plan.md, section 5):
# trace the training split with the current model (none in round 0), from the copy in
# ~/Projects/opensource/Leo-III-s1. Training happens on the Mac
# (scripts/astraea_train_clause_model.exs), the Dev evaluation with scripts/reference_eval.py.
#
#   scripts/run_s1_round.sh <round> [model.etf] [extra astraea_traces.exs args]
set -euo pipefail
round=$1
model=${2:-}
shift $(( $# >= 2 ? 2 : 1 ))
export PATH=$HOME/.asdf/shims:$PATH MIX_ENV=prod ELIXIR_ERL_OPTIONS="+fnu"
cd "$(dirname "$0")/../astraea"
out=$HOME/tmp/traces/r$round
mkdir -p "$out"
uptime | tee "$out/load_start.txt"
args=(--split train --proofs "$HOME/tmp/train_proofs" --out "$out" --jobs 12)
[[ -n "$model" ]] && args+=(--model "$model")
mix run ../scripts/astraea_traces.exs "${args[@]}" "$@" 2>&1 | tee "$out/run.log"
uptime | tee "$out/load_end.txt"
echo ROUNDDONE
