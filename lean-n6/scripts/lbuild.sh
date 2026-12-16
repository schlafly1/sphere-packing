#!/bin/bash
# lake build with a 9 GB RSS watchdog on lean processes (ulimit -v breaks Lean's thread creation).
cd "$(dirname "$0")/.."   # the lean-n6 directory (was hard-coded /var/tmp/n6lean)
export PATH=$HOME/.elan/bin:$PATH
export LEAN_NUM_THREADS=3
( while true; do
    for pid in $(pgrep -u $(id -u) -x lean); do
      rss=$(awk '/VmRSS/{print $2}' /proc/$pid/status 2>/dev/null)
      if [ -n "$rss" ] && [ "$rss" -gt 9000000 ]; then echo "WATCHDOG kill $pid rss=$rss" >&2; kill -9 $pid; fi
    done; sleep 1; done ) &
WD=$!
timeout ${TMO:-560} lake build "$@"
rc=$?
kill $WD 2>/dev/null
exit $rc
