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
set -uo pipefail
export LC_ALL=C ELIXIR_ERL_OPTIONS="+fnu"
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
# One release process per problem: a problem that exceeds the 2 GB cap is killed
# alone (status "crashed") and the rest of the chunk still runs. Every release
# call reads /dev/null, or it would eat the chunk list.
ONE=$B/chunks/${SLURM_ARRAY_JOB_ID:-local}_${ID}_one.txt
while read -r P; do
  echo "$P" > $ONE
  case $STEP in
    prepare)
      $REL eval "$REQ; System.argv([\"--list\", \"$ONE\", \"--out\", \"$B/prep\"]); Code.eval_file(\"../scripts/astraea_bootstrap_prepare.exs\")" < /dev/null \
        || echo "$P" >> $B/prep_failed.txt
      ;;
    prove)
      SOURCE=$3; TAG=$4; BUDGET=$5; RANK=${6:-}
      EXTRA=""; [ -n "$RANK" ] && EXTRA=", \"--rank\", \"$RANK\""
      KS=${KS:-8,16,32,64,u64}
      OUT=$B/res/$TAG/$ID.jsonl; mkdir -p $B/res/$TAG
      [ -f $B/prep/$P.etf ] || { echo "{\"problem\":\"$P\",\"tag\":\"$TAG\",\"source\":\"$SOURCE\",\"status\":\"no_prep\"}" >> $OUT; continue; }
      $REL eval "$REQ; System.argv([\"--list\", \"$ONE\", \"--prep\", \"$B/prep\", \"--source\", \"$SOURCE\", \"--ks\", \"$KS\", \"--budget\", \"$BUDGET\", \"--tag\", \"$TAG\", \"--minimize\", \"--out\", \"$OUT\"$EXTRA]); Code.eval_file(\"../scripts/astraea_bootstrap_prove.exs\")" < /dev/null \
        || echo "{\"problem\":\"$P\",\"tag\":\"$TAG\",\"source\":\"$SOURCE\",\"status\":\"crashed\"}" >> $OUT
      ;;
  esac
done < $CHUNK
