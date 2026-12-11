#!/usr/bin/env bash
# Starts `mix bench.run` on the Allegro login node; arguments go to the task.
#   benchmarks/flame_bench/run.sh --manifests tptp_thf0_smoke --timeout 10 --nodes 1
# The SLURM jobs inherit this environment (sbatch --export=ALL), so the runners
# use the same asdf Erlang/Elixir as this parent.
set -euo pipefail
cd "$(dirname "$0")"
source ~/.asdf/asdf.sh 2>/dev/null || true
export PATH=$HOME/.asdf/shims:$HOME/.asdf/bin:$PATH
export ASDF_ERLANG_VERSION=${ASDF_ERLANG_VERSION:-27.1.2}
export ASDF_ELIXIR_VERSION=${ASDF_ELIXIR_VERSION:-1.20.5-otp-27}
export BENCH_ROOT=${BENCH_ROOT:-$HOME/bench}
export TPTP=${TPTP:-$BENCH_ROOT/tptp/TPTP-v9.3.1}
export SLURM_FLAME_HOST=$(ip -f inet addr show ib0 | awk '/inet/ {print $2}' | cut -d/ -f1)
mix deps.get >/dev/null
# Every runner installs flame and the backend with Mix.install; jobs that start
# together race on an empty cache and fail. Installing the same deps here first
# leaves them nothing to fetch. The runners ask for the backend by its own
# version (Hex), whatever the parent got it from, so the cache key must match.
flame_vsn=$(sed -n 's/.*"flame": {:hex, :flame, "\([^"]*\)".*/\1/p' mix.lock)
backend_vsn=$(sed -n 's/^ *@version "\([^"]*\)".*/\1/p' deps/flame_slurm_backend/mix.exs | head -1)
elixir -e "Mix.install([{:flame, \"$flame_vsn\"}, {:flame_slurm_backend, \"$backend_vsn\"}], consolidate_protocols: false)"
exec mix bench.run "$@"
