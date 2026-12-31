#!/usr/bin/env bash
# Four-squares pilot campaign (stage 4). Usage: run_pilot.sh DIR [JOBS] [extra init args...]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
# Migrated from realfp grid/pilot/foursq/. The realfp checkout (REALFP) is REALFP_DIR if set, else the
# current directory if it is a realfp root or a RealFPMathlib/ directory inside one.
if [ -n "${REALFP_DIR:-}" ]; then R=$REALFP_DIR
elif [ -f "$PWD/grid/build.sh" ]; then R=$PWD
elif [ -f "$PWD/../grid/build.sh" ]; then R=$(cd "$PWD/.." && pwd)
else echo "run_pilot.sh: realfp checkout not found; set REALFP_DIR to the realfp repository root" >&2; exit 2; fi
if [ ! -f "$R/grid/build.sh" ] && [ -f "$R/../grid/build.sh" ]; then R=$(cd "$R/.." && pwd); fi
[ -f "$R/grid/build.sh" ] || { echo "run_pilot.sh: $R is not a realfp checkout" >&2; exit 2; }
R=$(cd "$R" && pwd)
G=${REALFP_GRID:-$R/grid/build/realfp-grid}
dir=$1; jobs=${2:-$(nproc)}; shift; [ $# -gt 0 ] && shift
[ -d "$dir" ] || "$G" campaign init "$dir" "$here/foursq.problem" "$@"
/usr/bin/time -v "$G" campaign run "$dir" --jobs "$jobs" 2>&1 | grep -v 'chunks (' 
"$G" campaign status "$dir"
