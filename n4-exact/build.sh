#!/bin/sh
# Build the realfp kernels (rf/librf.a) and the four N=4 programs. Run setup.sh first.
set -e
cd "$(dirname "$0")"
CC=${CC:-gcc}
[ -f rf/c/interval64.c ] || { echo "rf/c missing: run sh setup.sh first"; exit 1; }
sh rf/build_rf.sh
F="-O2 -ffp-contract=off -frounding-math -fno-math-errno"
$CC $F -fopenmp -I. -o n4glob n4glob.c rf/librf.a -lm
$CC $F -fopenmp -I. -o n4global_check n4global_check.c rf/librf.a -lm
$CC $F -fopenmp -I. -o local/n4shell local/n4shell.c rf/librf.a -lm
$CC $F -I. -o local/n4shell_check local/n4shell_check.c rf/librf.a -lm
echo "built n4glob n4global_check local/n4shell local/n4shell_check"
