#!/bin/sh
# mk.sh - build wprod (the local-certificate producer, which also contains realfp's checker rfg_check_w)
# into ./clib of the CURRENT directory (the work directory). No lake build is needed.
#   REALFP      root of a realfp checkout containing RealFPMathlib/c/grid_w.c (default ./realfp).
#               regenerate_local_cert.sh clones https://github.com/schlafly1/realfp and checks out 10a6f77
#               (the producers use realfp 10a6f77 deliberately to reproduce the recorded campaign data, while lean-n6 pins 1b64833).
#   LEAN_PREFIX Lean v4.36.0 toolchain prefix (default: $(lean --print-prefix)); wprod links libleanshared and
#               uses lean.h because grid_w.c/grid_x.c are written against Lean's C runtime.
set -eu
S=$(cd "$(dirname "$0")" && pwd)               # n6/local/wleaf (wprod.c)
N6=$(cd "$S/../.." && pwd)                      # n6/ (gpu_stub.c lives in global/producer-src)
R=$(cd "${REALFP:-$PWD/realfp}" && pwd); C=$R/RealFPMathlib/c
T=${LEAN_PREFIX:-$(lean --print-prefix)}
[ -f "$C/grid_w.c" ] || { echo "mk.sh: $C/grid_w.c not found (realfp too old?)" >&2; exit 1; }
mkdir -p clib; cd clib
F="-fPIC -O2 -ffp-contract=off -frounding-math -fno-math-errno"
gcc -c $F -DIV64_FORCE_RNERR "$R/c/interval64.c" -o interval64.o
gcc -c $F "$R/c/iv64_transc.c" -o iv64_transc.o
for f in exp log sin cos atan atan2 tan asin acos sinh cosh tanh log2; do gcc -c $F -mfma "$R/c/coremath/$f.c" -o cm_$f.o; done
gcc -c $F -mfma -I"$R/c/coremath/log10" "$R/c/coremath/log10/log10.c" -o cm_log10.o
gcc -c $F -mfma -I"$R/c/coremath/pow" "$R/c/coremath/pow/pow.c" -o cm_pow.o
rm -f librfk.a; ar rcs librfk.a *.o
cd ..
gcc -O2 -ffp-contract=off -frounding-math -fno-math-errno -mfma -I"$T/include" -I"$C" -I"$R/c" -o clib/wprod "$S/wprod.c" \
  "$N6/global/producer-src/gpu_stub.c" clib/librfk.a -L"$T/lib/lean" -lleanshared -Wl,-rpath,"$T/lib/lean" -lquadmath -lm -lpthread
echo "built $PWD/clib/wprod against realfp $(git -C "$R" rev-parse --short HEAD 2>/dev/null || echo '?')"
