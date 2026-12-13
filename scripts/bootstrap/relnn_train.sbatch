#!/bin/bash
# Train one bootstrap round's ranker on allegro (EXLA on CPU). The login node
# kills processes after 10 CPU minutes and micro caps memory at 2 GB, so this
# runs on gpushort with 4 CPUs and 16 GB. The partition demands one GPU;
# EXLA stays on the CPU (EXLA_CPU_ONLY), so the GPU is idle.
#   sbatch relnn_train.sbatch ROUND      (writes $B/models/r<ROUND>.{rank,md,log})
#SBATCH -p gpushort
#SBATCH -N 1
#SBATCH --cpus-per-gpu=4
#SBATCH --gres=gpu:1
#SBATCH --mem=16G
#SBATCH -t 00:59:00
#SBATCH --nice=1000
#SBATCH -J relnn_train
#SBATCH -o /data/scratch/marcni/relnn/boot/logs/%x_%j.log
set -euo pipefail
R=/data/scratch/marcni/relnn
B=$R/boot
ROUND=$1
export PATH=/data/scratch/marcni/llmc/otp/bin:/data/scratch/marcni/llmc/elixir/bin:$PATH
export MIX_HOME=$R/env/mix HEX_HOME=$R/env/hex MIX_INSTALL_DIR=$R/env/mix-install
export XLA_CACHE_DIR=$R/env/xla EXLA_CPU_ONLY=1 RELNN_EXLA_PIN=1 ELIXIR_ERL_OPTIONS="+fnu"
cd $B
mkdir -p models
/usr/bin/time -v elixir $R/repo/scripts/astraea_bootstrap_train.exs --prep prep --results res \
  --pool relevance_bootstrap_pilot_pool.txt --test relevance_bootstrap_pilot_test.txt \
  --seed $ROUND --out-rank models/r$ROUND.rank --report models/r$ROUND.md > models/r$ROUND.log 2>&1
