#!/bin/sh
# Build wprod against the wip-wleaf clone (read-only), realfp's interval kernels and CORE-MATH. No lake.
set -e
cd "$(dirname "$0")"
R=$PWD/realfp; C=$R/RealFPMathlib/c; T=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0
mkdir -p clib; cd clib
F="-fPIC -O2 -ffp-contract=off -frounding-math -fno-math-errno"
gcc -c $F -DIV64_FORCE_RNERR $R/c/interval64.c -o interval64.o
gcc -c $F $R/c/iv64_transc.c -o iv64_transc.o
for f in exp log sin cos atan atan2 tan asin acos sinh cosh tanh log2; do gcc -c $F -mfma $R/c/coremath/$f.c -o cm_$f.o; done
gcc -c $F -mfma -I$R/c/coremath/log10 $R/c/coremath/log10/log10.c -o cm_log10.o
gcc -c $F -mfma -I$R/c/coremath/pow $R/c/coremath/pow/pow.c -o cm_pow.o
rm -f librfk.a; ar rcs librfk.a *.o
cd ..
gcc -O2 -ffp-contract=off -frounding-math -fno-math-errno -mfma -I$T/include -I$C -I$R/c -o clib/wprod wprod.c /workspace/n6proto/producer/src/gpu_stub.c clib/librfk.a -L$T/lib/lean -lleanshared -Wl,-rpath,$T/lib/lean -lquadmath -lm -lpthread
echo built clib/wprod
