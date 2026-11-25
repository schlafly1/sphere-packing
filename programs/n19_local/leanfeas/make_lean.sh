#!/bin/bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Regenerate Statement.lean, Glue.lean, BoxCheck.lean for radius R (e.g. 3/20000) and the Feasible packing.
set -e
R=${1:-1/10000}; RTXT=${2:-10⁻⁴}
cd "$(dirname "$0")"
P=${PY:-python3}
$P gen_statement_data.py
$P - "$R" "$RTXT" <<'PY'
import json, sys
from fractions import Fraction
R = Fraction(sys.argv[1]); k = next(k for k in range(40) if (R * 10 ** k).denominator == 1)
d = json.load(open('statement_data.json')); t = open('Statement.lean.template').read()
t = t.replace('__QUATS__', d['quats']).replace('__WHAT__', d['what']).replace('__ULOW__', d['uLow'])
t = t.replace('__RLEAN__', '%d / 10 ^ %d' % (R * 10 ** k, k)).replace('__RTXT__', sys.argv[2])
open('../../../lean/N19Opt/Statement.lean', 'w').write(t)
PY
$P gen_glue.py "$R"
