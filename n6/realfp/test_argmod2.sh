#!/usr/bin/env bash
# Build realfp's directed-rounding kernels in a temp dir and check the C argMod2 reference against
# Lean's results (DRAFT, N=6 minimal build).
# Migrated from realfp grid/n6/. Needs a realfp checkout (its c/ sources): set REALFP_DIR, or run
# from the realfp repository root.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
R=${REALFP_DIR:-$PWD}
if [ ! -f "$R/c/interval64.c" ] && [ -f "$R/../c/interval64.c" ]; then R=$(cd "$R/.." && pwd); fi
[ -f "$R/c/interval64.c" ] || { echo "test_argmod2.sh: realfp checkout not found; set REALFP_DIR to the realfp repository root" >&2; exit 2; }
R=$(cd "$R" && pwd); T=$(mktemp -d)
F="-O2 -ffp-contract=off -frounding-math -fno-math-errno"
gcc -c $F -DIV64_FORCE_RNERR $R/c/interval64.c -o $T/interval64.o
gcc -c $F $R/c/iv64_transc.c -o $T/iv64_transc.o
for f in exp log sin cos atan atan2 tan asin acos sinh cosh tanh log2; do gcc -c $F -mfma $R/c/coremath/$f.c -o $T/cm_$f.o; done
gcc -c $F -mfma -I$R/c/coremath/log10 $R/c/coremath/log10/log10.c -o $T/cm_log10.o
gcc -c $F -mfma -I$R/c/coremath/pow $R/c/coremath/pow/pow.c -o $T/cm_pow.o
gcc $F -I"$R/RealFPMathlib" -o $T/t $here/test_argmod2.c $T/*.o -lquadmath -lm
$T/t $here/argmod2_vectors.txt
rm -rf $T
