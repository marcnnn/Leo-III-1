#!/bin/bash
# usage: PROVERS="astraea eprover" TPTPROOT=... sbatch --array=0-(N-1) --export=ALL,PROVERS,TPTPROOT egap_run_slurm.sh LIST OUTDIR TIMEOUT
# Allegro micro partition: 1 CPU and 2 GB per task (MaxCPUsPerNode=1), so each
# array task runs its share of LIST sequentially. Paths are the snapshots in
# /data/scratch/marcni/egap/tools. One JSON line per (problem, prover).
#SBATCH -p micro
#SBATCH -N 1
#SBATCH -c 1
#SBATCH --mem-per-cpu=2000
#SBATCH -t 00:30:00
#SBATCH -J egap_fo
#SBATCH -o /data/scratch/marcni/egap/logs/%x_%A_%a.log
export LC_ALL=C
LIST=$1; OUT=$2; TO=$3; SLOTS=1
E=/data/scratch/marcni/egap/tools/eprover
A=/data/scratch/marcni/egap/tools/astraea_opt12b/bin/astraea
export TPTP=${TPTPROOT:-/data/scratch/marcni/egap/pack/TPTP}
mkdir -p $OUT/out
NT=${SLURM_ARRAY_TASK_COUNT:-1}; ID=${SLURM_ARRAY_TASK_ID:-0}
one() {
  p=$1; core=$2; f=$TPTP/Problems/${p:0:3}/$p.p
  for prov in ${PROVERS:-astraea eprover}; do
    if [ $prov = eprover ]; then cmd=($E --auto-schedule=1 -s --proof-object --cpu-limit=$TO $f)
    elif [ $prov = eprover_ho ]; then cmd=(/data/scratch/marcni/egap/tools/eprover-ho --auto-schedule=1 -s --proof-object --cpu-limit=$TO $f)
    elif [[ $prov == s:* ]]; then cmd=(${A}_release eval "Code.eval_file(\"/data/scratch/marcni/egap/egap_strategy.exs\")" $f ${prov#s:} $((TO*1000)))
    else cmd=($A $f -t $TO -p); fi
    s=$(date +%s.%N)
    timeout -k 5 $((TO+10)) "${cmd[@]}" > $OUT/out/${prov#s:}_$p.out 2>&1
    rc=$?; e=$(date +%s.%N)
    st=$(grep -m1 -oE '^[%#] SZS status [A-Za-z]+' $OUT/out/${prov#s:}_$p.out | awk '{print $4}')
    pr=$(grep -c -E '^[%#] SZS output start' $OUT/out/${prov#s:}_$p.out)
    printf '{"problem":"%s","prover":"%s","status":"%s","proof":%s,"wall_s":%.3f,"rc":%d,"node":"%s"}\n' \
      $p $prov "${st:-none}" $pr $(echo "$e - $s" | bc) $rc $(hostname) >> $OUT/res_$ID.jsonl
    gzip -f $OUT/out/${prov#s:}_$p.out
  done
}
export -f one; export OUT TO E A TPTP ID PROVERS
awk -v n=$NT -v i=$ID 'NR%n==i {print $1}' $LIST | \
  awk -v s=$SLOTS '{print $1, (NR-1)%s}' | xargs -P $SLOTS -n 2 bash -c 'one "$0" "$1"'
