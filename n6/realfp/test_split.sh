#!/usr/bin/env bash
# Test the C sr = 2 split rule against the Python reference vectors (DRAFT, N=6 minimal build).
# Migrated from realfp grid/n6/. Needs a realfp checkout (RealFPMathlib/c/rfx_split.h): set
# REALFP_DIR, or run from the realfp repository root (or its RealFPMathlib/ directory).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
R=${REALFP_DIR:-$PWD}
if [ -f "$R/c/rfx_split.h" ]; then M=$R; else M=$R/RealFPMathlib; fi
[ -f "$M/c/rfx_split.h" ] || { echo "test_split.sh: realfp checkout not found; set REALFP_DIR to the realfp repository root" >&2; exit 2; }
out=$(mktemp)
${CC:-cc} -O2 -ffp-contract=off -frounding-math -I"$M" -o "$out" $here/test_split.c
"$out" $here/split_vectors.txt
rm -f "$out"
