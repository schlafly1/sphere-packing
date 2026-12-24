#!/usr/bin/env bash
# Generate FourSqRealfp/Pilot4c (realfp's campaign theorem, about 59 MB, not committed) from a
# complete realfp four-squares campaign directory (format 4c, the w2 settings of
# foursq/run_widest.sh, formerly realfp grid/pilot/foursq/run_widest.sh), with realfp's own checker scripts at 7920c89.
# Usage: gen_pilot.sh CAMPAIGN_DIR [REALFP_CHECKOUT]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
C=$(cd "$1" && pwd)
R=${2:-$here/.lake/realfp}
OUT=$here/FourSqRealfp/Pilot4c
[ -e "$OUT" ] && { echo "gen_pilot.sh: $OUT exists" >&2; exit 1; }
python3 "$R/grid/campaign_chain_check.py" "$C" --out "$here/chain.json" > /dev/null
head -c 300 "$here/chain.json"; echo
python3 "$R/grid/campaign_lean.py" "$C" "$OUT" FourSqRealfp.Pilot4c --group-jobs 400
du -sh "$OUT"
