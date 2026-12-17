#!/bin/sh
# Build realfp's directed-rounding kernels (copied verbatim from schlafly1/realfp HEAD c/) into librf.a.
# Portable backend: RN + exact error term (no -mavx512f), CORE-MATH transcendental functions under RD/RU.
set -e
cd "$(dirname "$0")"
CC=${CC:-gcc}
F="-O2 -ffp-contract=off -frounding-math -fno-math-errno"
mkdir -p obj
for f in c/coremath/acos.c c/coremath/asin.c c/coremath/atan.c c/coremath/atan2.c c/coremath/cos.c c/coremath/sin.c c/coremath/exp.c c/coremath/log.c c/coremath/tan.c c/coremath/sinh.c c/coremath/cosh.c c/coremath/tanh.c c/coremath/log2.c c/coremath/log10/log10.c c/coremath/pow/pow.c; do
  $CC $F -c $f -o obj/$(basename $f .c).o
done
$CC $F -DIV64_FORCE_RNERR -Ic -c c/interval64.c -o obj/interval64.o
$CC $F -Ic -c c/iv64_transc.c -o obj/iv64_transc.o
rm -f librf.a; ar rcs librf.a obj/*.o
echo built librf.a
