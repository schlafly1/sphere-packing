#!/usr/bin/env bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Build the N19Opt library (N = 19 collar theorems, see programs/n19_local/README.md). It has three families of
# 64 heavy branch modules; Lake has no job limit option, so they are built one `lake build` per module through
# `xargs -P`:
#   N19Opt.Br.B*     (epsilon-bound, collar_optimum)     2-3 min, about 4 GB each;   P  (default 3) at a time
#   N19Opt.Sh.Br.S*  (localization, collar_localized)    2-4 min, up to 9 GB each;   PS (default 1) at a time
#   N19Opt.Kz.C.B*   (uniqueness, collar_unique)         5-10 min, about 10 GB each; PK (default 1) at a time
# Total about 20 CPU-hours. On a 128 GB machine, P=9 PS=9 PK=9 takes about 1.5 hours; with the defaults on a
# 16 GB machine expect about 15 hours. Set STAGE=1 to stop after the epsilon-bound part (the old N19Opt build).
#
# Usage: [P=3] [PS=1] [PK=1] scripts/build_n19opt.sh
set -euo pipefail
cd "$(dirname "$0")/../lean"
P=${P:-3}; PS=${PS:-1}; PK=${PK:-1}
# 1. Epsilon-bound: shared dependencies, constraint checks, 64 branch modules, then the light rest.
lake build N19Opt.BoxCheck N19Opt.BrCommon N19Opt.CData N19Opt.Feasible N19Opt.FCData
for k in 0 1 2 3 4 5 6; do lake build N19Opt.CChk$k; done
ls N19Opt/Br/*.lean | sed 's#N19Opt/Br/\(.*\)\.lean#\1#' | xargs -P "$P" -I{} lake build N19Opt.Br.{}
lake build N19Opt.BranchCert N19Opt.Collar
if [ "${STAGE:-}" = 1 ]; then echo "N19Opt stage 1 built."; exit 0; fi
# 2. Localization: shell constraint checks, 64 shell branch modules, ShellCert, Strict.
lake build N19Opt.Sh.Cons N19Opt.Sh.BoxCheck N19Opt.Sh.Common N19Opt.Sh.CData
for k in 0 1 2 3 4 5 6; do lake build N19Opt.Sh.CChk$k; done
ls N19Opt/Sh/Br/*.lean | sed 's#N19Opt/Sh/Br/\(.*\)\.lean#\1#' | xargs -P "$PS" -I{} lake build N19Opt.Sh.Br.{}
lake build N19Opt.Sh.Strict
# 3. Uniqueness: interval slopes, jets, Krawczyk and growth checkers, then the 64 branch certificates.
lake build N19Opt.Kz.Final N19Opt.Kz.KSplit N19Opt.Kz.Pack N19Opt.Kz.Tab
ls N19Opt/Kz/C/*.lean | sed 's#N19Opt/Kz/C/\(.*\)\.lean#\1#' | xargs -P "$PK" -I{} lake build N19Opt.Kz.C.{}
# 4. Everything else (AllCerts: all_ok, collar_unique; Attained: collar_strict_max, collar_isolated; Beats): light.
lake build N19Opt
echo "N19Opt built."
