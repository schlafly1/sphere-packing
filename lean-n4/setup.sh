#!/usr/bin/env bash
# Fetch the Mathlib v4.36.0 build cache for lean-n4, then optionally build.  Lake clones realfp e1cf52c and
# Mathlib fc4f59e into .lake/packages on first use.  Needs about 6 GB of disk for the Mathlib cache.
#   bash setup.sh            # cache only
#   bash setup.sh build      # cache, then lake build and the axiom audit
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
if [ "$#" -gt 0 ] && [ "$1" = build ]; then
  lake build
  lake build FourSqExactAxioms 2>&1 | tee audit/print_axioms_output.local.txt
fi
