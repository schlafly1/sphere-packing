#!/bin/sh
# Full global run at R_d = R* - 1e-10 (4096 chunks) + independent verification of chunks, table, and shell.
# THREADS (default: all cores), CAP (default 2e9), K0/K1 (chunk range, default 0..4095).
set -e
cd "$(dirname "$0")"
R=1.0634400234777521; TAB=tab_rf_d.tab; CAND=n4_cand.txt; IMG=cand_images.txt; RHO=0.15; D0=12
THREADS=${THREADS:-$(nproc)}; CAP=${CAP:-2000000000}; K0=${K0:-0}; K1=${K1:-4096}
mkdir -p certs logs
echo "start $(date)" | tee logs/run.log
OMP_NUM_THREADS=$THREADS ./n4glob run $R $TAB $CAND $IMG $RHO $D0 $K0 $K1 $CAP certs >> logs/run.log 2>> logs/run.err || true
tail -1 logs/run.err
echo "check $(date)" | tee logs/check.log
OMP_NUM_THREADS=$THREADS ./n4global_check chunks $R $TAB $CAND $IMG $RHO certs $D0 $K0 $K1 | tee -a logs/check.log
OMP_NUM_THREADS=$THREADS ./n4global_check table $R $TAB | tee -a logs/check.log
[ -f local/shell_015.cert ] || THREADS=$THREADS sh local/make_shell.sh
sh local/check_local.sh | tee -a logs/check.log
echo "done $(date)" | tee -a logs/check.log
