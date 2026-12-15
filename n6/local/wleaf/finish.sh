#!/bin/sh
# finish.sh - wait for an accepted task-935 tree (pilot2 v3, pilot3 v4, pilot4 v4 --active 48), copy it to full/,
# assemble the whole local certificate (assemble2.py) and check it with rfg_check_w on the problem box at l0 = 0.
cd "$(dirname "$0")"
L=final/finish.log; mkdir -p final
echo "start $(date)" >> $L
while :; do
  for p in pilot2 pilot3 pilot4; do
    if [ -f $p/t00935.json ] && grep -q '"accepted": 1' $p/t00935.json; then W=$p; break 2; fi
  done
  n=0; for p in pilot2 pilot3 pilot4; do [ -f $p/t00935.json ] && n=$((n+1)); done
  if [ $n -eq 3 ]; then echo "all three 935 runs rejected $(date)" >> $L; exit 1; fi
  sleep 30
done
echo "935 accepted in $W $(date)" >> $L; cat $W/t00935.json >> $L
cp $W/t00935.hex $W/t00935.json full/
echo "935 from $W" >> full/run.log; cat full/t00935.json >> full/run.log
/usr/bin/time -v nice -n 19 python3 assemble2.py full final/local25w.hex >> $L 2> final/assemble.time
echo "assembled $(date)" >> $L
sha256sum final/local25w.hex >> $L; ls -l final/local25w.hex >> $L
WPROD_CHECKROOT=final/local25w.hex /usr/bin/time -v nice -n 19 ./clib/wprod_v4 local25w.problem tasks final --l0 0 >> $L 2> final/check.time
echo "check exit $? $(date)" >> $L
