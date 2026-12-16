#!/bin/sh
# verify_campaign_inputs.sh BULK_DIR - check every file that realfp's grid/n6/gen_ndfull.py reads
# (list: ../checksums/campaign_inputs.sha256, lines "sha256  relative-path  bytes").
set -eu
B=${1:?usage: verify_campaign_inputs.sh BULK_DIR}
L=$(cd "$(dirname "$0")/.." && pwd)/checksums/campaign_inputs.sha256
cd "$B" && awk '{print $1"  "$2}' "$L" | sha256sum -c --quiet && echo "campaign inputs OK ($(wc -l < "$L") files)"
