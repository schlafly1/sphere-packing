#!/bin/sh
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Rerun the N=19 local-optimality certificate (about 3 s).
set -e
cd "$(dirname "$0")"
PY=${PY:-python3}                                    # needs python-flint (arb), numpy, scipy (prep only)
[ "$1" = "--prep" ] && $PY prep.py               # optional: regenerate data.json from ../analysis/user_polished.json
$PY newton.py                                    # high-precision Newton -> xtilde.json (center of the box)
$PY verify.py | tee verify.log                   # interval certificate -> cert_result.json
