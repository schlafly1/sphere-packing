#!/bin/sh
# Regenerate the weighted-leaf shell certificate (rho_in = 0.0212 <= rho_cert, rho_out = 0.15, top split depth 6).
# Deterministic; expected sha256 in checksums/SHA256SUMS (local/shell_015.cert).
set -e
cd "$(dirname "$0")/.."
OMP_NUM_THREADS=${THREADS:-$(nproc)} ./local/n4shell run n4_cand.txt 0.0212 0.15 6 local/shell_015.cert
sha256sum local/shell_015.cert
