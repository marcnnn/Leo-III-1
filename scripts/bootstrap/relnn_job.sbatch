#!/bin/bash
# One array job of the relevance bootstrap on allegro micro (1 CPU per task).
#   sbatch --array=0-(N-1) relnn_job.sbatch prepare LIST
#   sbatch --array=0-(N-1) relnn_job.sbatch prove LIST SOURCE TAG BUDGET_MS [RANK_FILE]
# Each array task takes every N-th problem of LIST. Paths are under
# /data/scratch/marcni/relnn (home is over quota). See Notes/neural_relevance_design.md.
#SBATCH -p micro
#SBATCH -N 1
#SBATCH -c 1
#SBATCH --mem-per-cpu=2000
#SBATCH -t 00:59:00
#SBATCH --nice=1000
#SBATCH -J relnn_boot
#SBATCH -o /data/scratch/marcni/relnn/boot/logs/%x_%A_%a.log
set -euo pipefail
export LC_ALL=C
R=/data/scratch/marcni/relnn
B=$R/boot
REL=$R/tools/astraea_opt12b/bin/astraea_release
export TPTP=$B/tptp
STEP=$1; LIST=$2
NT=${SLURM_ARRAY_TASK_COUNT:-1}; ID=${SLURM_ARRAY_TASK_ID:-0}
mkdir -p $B/chunks $B/prep $B/res
CHUNK=$B/chunks/${SLURM_ARRAY_JOB_ID:-local}_$ID.txt
awk -v n=$NT -v i=$ID 'NR%n==i' $LIST > $CHUNK
cd $R/repo/astraea
REQ='for f <- ~w(features baselines), do: Code.require_file("lib/astraea/relevance/#{f}.ex")'
case $STEP in
  prepare)
    $REL eval "$REQ; System.argv([\"--list\", \"$CHUNK\", \"--out\", \"$B/prep\"]); Code.eval_file(\"../scripts/astraea_bootstrap_prepare.exs\")"
    ;;
  prove)
    SOURCE=$3; TAG=$4; BUDGET=$5; RANK=${6:-}
    EXTRA=""; [ -n "$RANK" ] && EXTRA=", \"--rank\", \"$RANK\""
    KS=${KS:-8,16,32,64,u64}
    $REL eval "$REQ; System.argv([\"--list\", \"$CHUNK\", \"--prep\", \"$B/prep\", \"--source\", \"$SOURCE\", \"--ks\", \"$KS\", \"--budget\", \"$BUDGET\", \"--tag\", \"$TAG\", \"--minimize\", \"--out\", \"$B/res/$TAG/$ID.jsonl\"$EXTRA]); Code.eval_file(\"../scripts/astraea_bootstrap_prove.exs\")"
    ;;
esac
