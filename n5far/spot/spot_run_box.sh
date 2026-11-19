#!/bin/bash
# kernel spot checks: emit every 37th leaf piece of 40 random box units (seed 20261116), check each file with `decide +kernel`
cd /workspace/n5_lean_far/spot
[ -s units.txt ] || ls /workspace/n5_rfar/work_top/out/*.cert.xz | sed 's#.*/##; s#.cert.xz##' | python3 -c "
import sys,random; u=[l.strip() for l in sys.stdin]; random.seed(20261116); print('\n'.join(random.sample(u,40)))" > units.txt
cd .. && source <(sed -n "6,10p" build.sh) && cd spot
n=0
for u in $(cat units.txt); do
  n=$((n+1)); f=S$n.lean
  [ -n "$(grep "^$n " results.txt 2>/dev/null)" ] && continue
  # emit through a FIFO and keep only the first 60 emitted pieces (n5check stops on SIGPIPE), so huge units can't fill the disk
  rm -f fifo$n; mkfifo fifo$n
  (echo "import N5Far.Main"; echo "open N5Far N5Far.Iv"; echo "set_option maxRecDepth 100000"; echo; awk "/^-- /{c++} c>60{exit} {print}" fifo$n) > $f &
  xz -dc /workspace/n5_rfar/work_top/out/$u.cert.xz | nice -n 10 ../dist/n5check-x86_64 --maxfix 10 --emit fifo$n 11 > out$n.json 2>/dev/null
  wait; rm -f fifo$n
  k=$(grep -c '^theorem' $f)
  s=$(date +%s)
  (cd .. && timeout 7200 nice -n 10 $LEAN spot/$f) > log$n.txt 2>&1; rc=$?
  echo "$n $u theorems=$k rc=$rc errors=$(grep -c 'error' log$n.txt) sec=$(( $(date +%s)-s ))" >> results.txt
done
echo SPOT_DONE >> results.txt
