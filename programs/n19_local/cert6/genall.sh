#!/bin/bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Regenerate the 64 branch certificates lean/N19Opt/Kz/C/B*.lean (B000000 always; others only if missing).
cd "$(dirname "$0")"
for i in $(seq 0 63); do
  bits=$(python3 -c "print(''.join(str(($i>>(5-j))&1) for j in range(6)))")
  [ -f ../../../lean/N19Opt/Kz/C/B$bits.lean ] && [ "$bits" != "000000" ] && continue
  python3 kzgen_full.py $bits 2>&1 | tail -2
done
echo GENALLDONE
