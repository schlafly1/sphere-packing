#!/usr/bin/env bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Build the N19Opt library (N = 19 collar theorem, see programs/n19_local/README.md) with at most
# P (default 3) Lean processes for the 64 heavy branch modules N19Opt.Br.B*. Each one needs about 4 GB
# of RAM and 2-3 minutes; Lake has no job limit option, so the branch modules are built one `lake build`
# per module through `xargs -P`. Total: about 2.4 CPU-hours, about 50 minutes wall time with P = 3.
#
# Usage: scripts/build_n19opt.sh            (about 13 GB free RAM; P=2 needs about 9 GB, P=1 about 5 GB)
set -euo pipefail
cd "$(dirname "$0")/../lean"
P=${P:-3}
# 1. The light shared dependencies (statement, box check, Taylor models, SOS checker, constraint data).
lake build N19Opt.BoxCheck N19Opt.BrCommon N19Opt.CData N19Opt.Feasible N19Opt.FCData
# 2. The constraint Taylor-model checks (about 25 s and 1.2 GB each).
for k in 0 1 2 3 4 5 6; do lake build N19Opt.CChk$k; done
# 3. The 64 branch modules, P at a time.
ls N19Opt/Br/*.lean | sed 's#N19Opt/Br/\(.*\)\.lean#\1#' | xargs -P "$P" -I{} lake build N19Opt.Br.{}
# 4. Everything else (BranchCert, FeasCollar, Collar): light.
lake build N19Opt
echo "N19Opt built."
