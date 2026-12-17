#!/bin/sh
# Fetch realfp's directed-rounding C kernels at the pinned commit into rf/c (not vendored in git).
# Pinned commit: realfp 10a6f77 (realfp main, the commit lean-n6 and n6/scripts pin for the C kernels).
# Copyright (c) 2026 Roger Schlafly. Apache-2.0.
set -e
cd "$(dirname "$0")"
REALFP_COMMIT=10a6f77a27cbd12a6318419138ac1131904808cb
[ -d rf/realfp/.git ] || git clone --quiet https://github.com/schlafly1/realfp rf/realfp
git -C rf/realfp fetch --quiet origin || true
git -C rf/realfp checkout --quiet "$REALFP_COMMIT"
rm -rf rf/c
for f in $(awk '{print $2}' checksums/rf_kernels.sha256); do
  mkdir -p "rf/$(dirname "$f")"; cp "rf/realfp/$f" "rf/$f"
done
cp rf/realfp/LICENSE rf/LICENSE.realfp
(cd rf && sha256sum -c --quiet ../checksums/rf_kernels.sha256)
echo "rf/c populated from realfp $REALFP_COMMIT (sha256 verified)"
