#!/bin/bash
# n5native/assemble.sh: final assembly of the N = 5 proof from cell modules built elsewhere (dist/dispatch.py).
# Only needed for the distributed route; on one machine, `cd lean && lake build N5NativeProof` does everything.
#
# Prerequisites:
#   * all 600 cell modules C<k> (or their gc2 replacement G<k>, see lean/N5Native/FullR1/v2.json) as
#     .olean/.ilean in n5native/asm/olean/N5Native/FullR1/ (the dispatcher puts them there; ARM- and x86-built
#     cell .olean files are byte-identical);
#   * in lean/: `lake build N5NativeSound N5Native.Final N5Native.FinalUnique N5Native.Assemble` (the N5Pilot
#     chain: hours, about 14.5 GB of RAM for one module).
# Elaborates T0..T36, Root and N5 directly with `lean` (Lake would rebuild the foreign cell modules: their traces
# hash the host's dynlibs), with LEAN_PATH = the asm/olean overlay + the project's Lake path. The overlay must also
# link the project's own N5Native .olean files (done below). Ends with `#print axioms n5 / n5_unique`.
# Run from anywhere: nice -n 19 bash n5native/assemble.sh
set -e -o pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; LEANDIR="$HERE/../lean"; cd "$LEANDIR"
A="$HERE/asm/olean"; O="$A/N5Native/FullR1"; mkdir -p "$O"
need=$(grep -ho "import N5Native.FullR1.[CG][0-9]*" N5Native/FullR1/T*.lean | sed 's/.*\.//' | sort -u)
miss=0; for m in $need; do [ -f "$O/$m.olean" ] || { echo "missing $m"; miss=$((miss+1)); }; done
[ $miss = 0 ] || { echo "$miss cell modules missing"; exit 1; }
# the project's N5Native modules (built by Lake) next to the cell modules, so one root finds all of N5Native
for f in .lake/build/lib/lean/N5Native/*.olean .lake/build/lib/lean/N5Native/*.ilean; do ln -sf "$PWD/$f" "$A/N5Native/"; done
LEANBIN="$(lake env which lean)"
export LEAN_PATH="$A:$(lake env printenv LEAN_PATH)"
for f in $(ls N5Native/FullR1/T*.lean | sort -V) N5Native/FullR1/Root.lean N5Native/FullR1/N5.lean; do
  m=$(basename $f .lean); echo "$(date '+%F %T') $m"
  t0=$(date +%s); "$LEANBIN" -DautoImplicit=false -DmaxHeartbeats=0 $f -o $O/$m.olean -i $O/$m.ilean || { echo "FAILED $m"; exit 1; }
  echo "$m $(( $(date +%s) - t0 )) s"
done 2>&1 | tee "$HERE/asm/assemble.log"
