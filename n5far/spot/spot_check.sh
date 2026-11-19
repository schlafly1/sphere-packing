#!/bin/bash
# Level 3 spot check: re-check random pieces of random certificate units with the Lean KERNEL (`decide +kernel`),
# independently of the compiled run.
#
# usage: n5far/spot/spot_check.sh CERT_DIR [UNITS] [PIECES] [EVERY] [SEED]
#   CERT_DIR  directory of downloaded unit certificates (*.cert.xz)
#   UNITS     number of random units (default 6)
#   PIECES    kernel pieces kept per unit (default 20)
#   EVERY     emit every EVERY-th leaf piece of a unit (default 11)
#   SEED      random seed (default: current time; record it)
# Needs: the main project built (`cd lean && lake build`), and `lean/n5check/.lake/build/bin/n5check`
# (`cd lean/n5check && lake build`). Writes work/S<n>.lean, work/log<n>.txt and work/results.txt here.
# Memory: some pieces need up to about 12 GB of RAM in the kernel; run one at a time.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../.." && pwd)"
CERTS="$(cd "$1" && pwd)"; NU="${2:-6}"; NP="${3:-20}"; EV="${4:-11}"; SEED="${5:-$(date +%s)}"
BIN="$ROOT/lean/n5check/.lake/build/bin/n5check"
[ -x "$BIN" ] || { echo "build the checker first: cd lean/n5check && lake build"; exit 2; }
W="$HERE/work"; mkdir -p "$W"; cd "$W"
echo "seed=$SEED units=$NU pieces=$NP every=$EV certs=$CERTS" >> results.txt
ls "$CERTS"/*.cert.xz | sed 's#.*/##; s#\.cert\.xz$##' | python3 -c "
import sys,random; u=[l.strip() for l in sys.stdin]; random.seed($SEED); print('\n'.join(random.sample(u,min($NU,len(u)))))" > units.txt
n=0; bad=0
for u in $(cat units.txt); do
  n=$((n+1)); f="$W/S$n.lean"
  rm -f fifo$n; mkfifo fifo$n
  (printf 'import N5Far.Main\nopen N5Far N5Far.Iv\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
   awk "/^-- /{c++} c>$NP{exit} {print}" fifo$n) > "$f" &
  xz -dc "$CERTS/$u.cert.xz" | "$BIN" --maxfix 10 --emit fifo$n "$EV" > out$n.json 2>/dev/null
  wait; rm -f fifo$n
  k=$(grep -c '^theorem' "$f"); s=$(date +%s)
  (cd "$ROOT/lean" && lake env lean "$f") > log$n.txt 2>&1; rc=$?
  e=$(grep -c 'error' log$n.txt); [ $rc -ne 0 ] || [ "$e" -ne 0 ] && bad=$((bad+1))
  echo "$n $u theorems=$k rc=$rc errors=$e sec=$(( $(date +%s)-s ))" | tee -a results.txt
done
echo "SPOT_DONE units=$n rejected=$bad" | tee -a results.txt
[ $bad -eq 0 ]
