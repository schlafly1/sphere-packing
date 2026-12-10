#!/usr/bin/env bash
# Check out realfp 7920c89 into .lake/realfp.  Optionally (REALFP_PACKAGES=DIR) reuse an existing
# Lake packages directory of realfp_mathlib at the same revisions (Mathlib v4.36.0, already built).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$here/.lake"
[ -d "$here/.lake/realfp" ] || git clone -q https://github.com/schlafly1/realfp.git "$here/.lake/realfp"
git -C "$here/.lake/realfp" checkout -q 7920c8941f3086686f3ac461a7dd21f0330e7308
if [ -n "${REALFP_PACKAGES:-}" ] && [ ! -e "$here/.lake/packages" ]; then
  mkdir -p "$here/.lake/packages"
  for p in "$REALFP_PACKAGES"/*; do ln -s "$p" "$here/.lake/packages/$(basename "$p")"; done
fi
