#!/bin/sh
# regenerate_campaign.sh WORK [-j N] [--stage problem|tables|bulk|cap|near|fine|all] [--sample K] [--seed S]
#
# Rebuilds the N=6 global campaign data byte for byte from this repository: clones realfp into WORK/realfp at 10a6f77 (the producers use realfp 10a6f77 deliberately to reproduce the recorded campaign data, while lean-n6 pins 1b64833),
# builds the producers (n6prod, n6prod_near, n6prod_fine) into WORK/clib, then runs the campaign in its original order
# with its original parameters (pass 0, 187 bulk shards, 5 cap-root reruns, 5 near roots, 12 fine chains).
# Output: WORK/bulk (for gen_ndfull.py --bulk) and WORK/tables (for gen_tabcert.py / gen_finecert.py), checked file by
# file against ../checksums/campaign_inputs.sha256, tab_jobs.sha256 and fine_jobs.sha256.
# --sample K reruns K random jobs per stage (one cap root) and checks them, instead of the full run.
# Full run: about 22 CPU-hours (see ../README.md); -j sets parallel jobs (default: cores - 1). Producers run at nice 19.
# Needs gcc (with libquadmath), git, python3 with numpy and mpmath, and about 4 GB of disk.
set -eu
[ $# -ge 1 ] || { sed -n 2,12p "$0"; exit 2; }
H=$(cd "$(dirname "$0")" && pwd)
W=$1
python3 "$H/regen_campaign.py" "$@"
full=1; prev=
for a in "$@"; do
  [ "$a" = --sample ] && full=0
  [ "$prev" = --stage ] && [ "$a" != all ] && full=0
  prev=$a
done
[ $full = 1 ] && sh "$H/verify_campaign_inputs.sh" "$W/bulk"
exit 0
