#!/bin/bash
# As lbuild.sh, in directory $LDIR (default: this checkout's realfp package
# .lake/packages/realfp_mathlib/RealFPMathlib; override with LDIR).
cd "${LDIR:-$(dirname "$0")/../.lake/packages/realfp_mathlib/RealFPMathlib}"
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
