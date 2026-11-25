#!/bin/bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Explicit-radius certificate for the N=19 local maximum (Python + python-flint arb; about 20-60 min).
# usage: run_cert2.sh R rho   (defaults 1/10000 1)
set -e
cd "$(dirname "$0")"
P=${PY:-python3}
R=${1:-1/10000}; RHO=${2:-1}
$P boxcheck2.py "$R"
$P explicit2.py "$R" "$RHO"
