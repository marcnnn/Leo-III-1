#!/bin/bash
# Local counterpart of egap_run_slurm.sh for a shared workstation (armix):
# SLOTS parallel runs, each pinned to one core with taskset, niced, one JSON line
# per (problem, prover). No memory cap (allegro micro caps at 2 GB).
# usage: SLOTS=10 PROVERS="astraea eprover_ho" A=... EHO=... E=... TPTP=... egap_run_local.sh LIST OUTDIR TIMEOUT
export LC_ALL=C
LIST=$1; OUT=$2; TO=$3; SLOTS=${SLOTS:-8}
mkdir -p $OUT/out
one() {
  p=$1; core=$2; f=$TPTP/Problems/${p:0:3}/$p.p
  for prov in ${PROVERS:-astraea eprover}; do
    [ -f $OUT/out/${prov}_$p.out.gz ] && continue
    case $prov in
      eprover) cmd=($E --auto-schedule=1 -s --proof-object --cpu-limit=$TO $f) ;;
      eprover_ho) cmd=($EHO --auto-schedule=1 -s --proof-object --cpu-limit=$TO $f) ;;
      *) cmd=($A $f -t $TO -p) ;;
    esac
    s=$(date +%s.%N)
    nice -n 5 timeout -k 5 $((TO+10)) taskset -c $core "${cmd[@]}" > $OUT/out/${prov}_$p.out 2>&1
    rc=$?; e=$(date +%s.%N)
    st=$(grep -m1 -oE '^[%#] SZS status [A-Za-z]+' $OUT/out/${prov}_$p.out | awk '{print $4}')
    pr=$(grep -c -E '^[%#] SZS output start' $OUT/out/${prov}_$p.out)
    printf '{"problem":"%s","prover":"%s","status":"%s","proof":%s,"wall_s":%.3f,"rc":%d,"node":"%s"}\n' \
      $p $prov "${st:-none}" $pr $(echo "$e - $s" | bc) $rc $(hostname) >> $OUT/res_$core.jsonl
    gzip -f $OUT/out/${prov}_$p.out
  done
}
export -f one; export OUT TO E EHO A TPTP PROVERS
# Slot k runs every SLOTS-th problem sequentially on core k (static split).
for k in $(seq 0 $((SLOTS-1))); do
  awk -v n=$SLOTS -v k=$k '(NR-1)%n==k {print $1}' $LIST | while read p; do one $p $k < /dev/null; done &
done
wait
