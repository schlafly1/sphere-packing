#!/bin/sh
# regenerate_local_cert.sh WORK_DIR [-j N] [--tasks "736 942"] [--upto problem|tasks|all]
#
# Rebuild the N=6 local collar certificate (wleaf format) from a fresh clone of sphere-packing:
#   1. unpack the arb local tree (n6/local/data -> n6/local/local25/cert_W2.5_wc2.5);
#   2. clone realfp (https://github.com/schlafly1/realfp) into WORK_DIR/realfp at 10a6f77; the producers use realfp 10a6f77 deliberately to reproduce the recorded campaign data, while lean-n6 pins 1b64833.
#      Build realfp's C interval kernels + CORE-MATH and wprod (local/wleaf/mk.sh);
#      needs gcc, git and the Lean v4.36.0 toolchain (elan) for lean.h and libleanshared;
#   3. generate the problem file local25w.problem and check its sha256 (847257a4...);
#   4. export the arb tasks to WORK_DIR/tasks;
#   5. produce the 10 Stage-1 slabs and the 1,024 task trees with wprod (v4 = local/wleaf/wprod.c), N in parallel,
#      each tree checked by rfg_check_w as it is written; rejected tasks are retried with stronger flags
#      (task 868 needs --fdepth 26 --slabsearch 24 --active 48 and gets them directly);
#   6. assemble WORK_DIR/final/local25w.hex and check the whole tree once with rfg_check_w on the full problem box.
#
# IMPORTANT: the regenerated hex will NOT be bit-for-bit identical to the committed certificate (the committed one
# mixes producer versions v1/v3/v4, see local/wleaf/provenance.json, and search choices differ). It must still be
# ACCEPTED by the checker; that acceptance is what matters. The exact hex that Lean checks is restored by
# scripts/unpack_local_cert.sh (sha256 1bd88fa2...ee88c).
#
# Cost (4-vCPU machine): problem generation a few minutes; the 1,024 tasks took about 2 h with 5 workers, dominated
# by task 935 (the center, about 74 min alone); whole-tree check about 25 min.
set -eu
N6=$(cd "$(dirname "$0")/.." && pwd); W=$N6/local/wleaf
[ $# -ge 1 ] || { sed -n 2p "$0"; exit 2; }
WORK=$1; shift
J=4; TASKS=all; UPTO=all
while [ $# -gt 0 ]; do
  case $1 in
    -j) J=$2; shift 2;;
    --tasks) TASKS=$2; shift 2;;
    --upto) UPTO=$2; shift 2;;
    *) echo "unknown option $1" >&2; exit 2;;
  esac
done
REALFP_COMMIT=10a6f77a27cbd12a6318419138ac1131904808cb
PROBLEM_SHA=847257a4b972027aa4a9bb81c069196f5613fb1ede4bb95713e57f2c297e61b5
mkdir -p "$WORK"; cd "$WORK"
export ARB_TREE=$N6/local/local25/cert_W2.5_wc2.5 LOCAL25=$N6/local/local25

echo "== 1. arb tree"
[ -f "$ARB_TREE/top.pkl" ] || sh "$N6/scripts/unpack_arb_tree.sh"

echo "== 2. realfp $REALFP_COMMIT and wprod"
[ -d realfp/.git ] || git clone --quiet https://github.com/schlafly1/realfp realfp
git -C realfp checkout --quiet "$REALFP_COMMIT"
[ -x clib/wprod ] || REALFP=$PWD/realfp sh "$W/mk.sh"

echo "== 3. problem file"
if [ ! -f local25w.problem ] || [ "$(sha256sum local25w.problem | cut -d' ' -f1)" != "$PROBLEM_SHA" ]; then
  python3 "$W/run_gen.py" local25w.problem "$J" > gen.log
fi
echo "$PROBLEM_SHA  local25w.problem" | sha256sum -c -
[ "$UPTO" = problem ] && exit 0

echo "== 4. tasks"
if [ "$TASKS" = all ]; then python3 "$W/export_tasks.py" tasks all; LIST=$(seq 0 1023)
else python3 "$W/export_tasks.py" tasks "$(echo $TASKS | tr ' ' ',')"; LIST=$TASKS; fi

run() {  # run DIR FLAGS... < task list
  d=$1; shift
  xargs -P "$J" -I{} sh -c "nice -n 19 ./clib/wprod local25w.problem tasks $d {} $* >> $d/run.log 2>> $d/err.log"
}
rejected() { python3 -c "
import json,sys,os
for t in sys.argv[2:]:
    f='%s/t%05d.json'%(sys.argv[1],int(t))
    if not os.path.exists(f) or not json.load(open(f)).get('accepted'): print(t)" "$@"; }

echo "== 5a. Stage-1 slabs"
if [ "$TASKS" = all ]; then
  python3 "$W/stage1_boxes.py" > /dev/null
  cmp stage1_slabs.f64 "$W/stage1_slabs.f64" && echo "stage1 slabs identical to the committed ones"
  mkdir -p stage1
  seq 0 9 | xargs -P "$J" -I{} sh -c "nice -n 19 ./clib/wprod local25w.problem tasks stage1 --search stage1_slabs.f64 {} --sdepth 80 >> stage1/run.log 2>> stage1/err.log"
  python3 -c "
import json; bad=[s for s in range(10) if not json.load(open('stage1/s%04d.json'%s)).get('accepted')]
print('stage1 rejected:', bad); raise SystemExit(1 if bad else 0)"
fi

echo "== 5b. task trees (wprod v4, -j $J)"
mkdir -p full
echo "$LIST" | tr ' ' '\n' | grep -vx 868 | grep . | run full --fdepth 20 --slabsearch 18 || true
echo "$LIST" | tr ' ' '\n' | grep -x 868 | run full --fdepth 26 --slabsearch 24 --active 48 || true
R1=$(rejected full $LIST)
[ -n "$R1" ] && { echo "retry (active 48): $R1"; echo "$R1" | tr ' ' '\n' | run full --fdepth 26 --slabsearch 24 --active 48 || true; }
R2=$(rejected full $LIST)
[ -n "$R2" ] && { echo "retry (active 0, the v3 setting): $R2"; echo "$R2" | tr ' ' '\n' | run full --fdepth 20 --slabsearch 18 --active 0 || true; }
R3=$(rejected full $LIST)
[ -n "$R3" ] && { echo "still rejected: $R3" >&2; exit 1; }
echo "all requested tasks accepted: $(echo $LIST | wc -w)"
[ "$UPTO" = tasks ] || [ "$TASKS" != all ] && exit 0

echo "== 6. assemble and whole-tree check"
mkdir -p final
python3 "$W/assemble2.py" full final/local25w.hex
WPROD_CHECKROOT=final/local25w.hex ./clib/wprod local25w.problem tasks final --l0 0 | tee final/check.json
grep -q '"accepted": 1' final/check.json
sha256sum final/local25w.hex
echo "regenerated certificate accepted (it differs bit-for-bit from the committed one; that is expected)"
