#!/usr/bin/env bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The four hand-written sources of this package do not use Lean's module system, and Palomar requires
# every .lean file in a submitted repository to be a module, so they are stored as .lean1 files with
# unchanged contents (as for the N = 5 sources, see ../scripts/restore_n5.sh).
#   restore.sh          rename FourSqRealfp/*.lean1 to .lean
#   restore.sh --undo   rename them back to .lean1
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/FourSqRealfp"
names=(Axioms Cover Final Numeric)
if [ "${1:-}" = "--undo" ]; then from=lean; to=lean1; else from=lean1; to=lean; fi
for n in "${names[@]}"; do
  [ -e "$n.$from" ] || { echo "restore.sh: missing $n.$from" >&2; exit 1; }
  [ ! -e "$n.$to" ] || { echo "restore.sh: refusing to overwrite $n.$to" >&2; exit 1; }
done
for n in "${names[@]}"; do mv "$n.$from" "$n.$to"; done
echo "renamed ${#names[@]} files from .$from to .$to"
