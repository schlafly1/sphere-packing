#!/bin/sh
# run_full.sh - all 1,024 local25 tasks through wprod (producer + rfg_check_w), resumable per task (a task with
# full/tNNNNN.json is skipped), nice 19, NP workers (default 4). Task 935 runs separately (pilot) and is copied.
cd "$(dirname "$0")"
NP=$1; [ -z "$NP" ] && NP=4
mkdir -p full
for t in 942 736 934 935; do f=$(printf "t%05d" $t); [ -f pilot/$f.json ] && [ ! -f full/$f.json ] && cp pilot/$f.hex pilot/$f.json full/; done
ls -S tasks/*.bin | sed 's/.*t0*\([0-9][0-9]*\)\.bin/\1/' | grep -vx 935 > full/order.txt
xargs -P $NP -n 1 nice -n 19 ./clib/wprod_v3 local25w.problem tasks full --fdepth 20 --slabsearch 18 < full/order.txt >> full/run.log 2>> full/err.log
echo done $(date) >> full/run.log
