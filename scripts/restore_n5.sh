#!/usr/bin/env bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The N = 5 proof uses native_decide, so it is outside the Palomar comparison. Its Lean sources do not use
# Lean's module system, and Palomar requires every .lean file in a submitted repository to be a module, so
# they are stored as .lean1 files with unchanged contents. This script renames them back to .lean so that
# the N = 5 libraries (N5Pilot, N5Comp, N5Far, N5F64, N5NativeCode, N5NativeSound, N5NativeProof,
# N5NativeTools) and the scripts in n5native/ can be built and run.
#
#   scripts/restore_n5.sh          rename every tracked .lean1 file to .lean
#   scripts/restore_n5.sh --undo   rename them back to .lean1
#
# Uses plain mv, so git sees the renames as working-tree changes. Run from anywhere.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
dirs=(lean/N5Pilot lean/N5Far lean/N5F64 lean/N5Native n5native/dist programs/rp2_n3)
if [ "${1:-}" = "--undo" ]; then from=lean; to=lean1; else from=lean1; to=lean; fi
files=()
while IFS= read -r -d '' f; do files+=("$f"); done < <(find "${dirs[@]}" -type f -name "*.$from" -print0)
# Check every target first, so that a conflict leaves the tree untouched.
for f in "${files[@]}"; do
  g="${f%.$from}.$to"
  if [ -e "$g" ]; then echo "refusing to overwrite $g (nothing renamed)" >&2; exit 1; fi
done
for f in "${files[@]}"; do mv "$f" "${f%.$from}.$to"; done
echo "renamed ${#files[@]} files from .$from to .$to"
