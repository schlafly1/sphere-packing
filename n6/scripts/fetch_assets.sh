#!/bin/sh
# fetch_assets.sh DATA_DIR - download the N=6 data assets and check them against ../checksums.
# PROPOSED: the release n6-data-v1 does not exist yet (see ../README.md). Set BASE to use another mirror.
set -eu
D=${1:?usage: fetch_assets.sh DATA_DIR}
BASE=${BASE:-https://github.com/schlafly1/sphere-packing/releases/download/n6-data-v1}
HERE=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$D" && cd "$D"
for a in ASSETS.sha256 local25w.hex.xz n6-campaign-part1.tar n6-campaign-part2.tar n6-tables.tar local25-arb-tree.tar; do
  if [ ! -f "$a" ]; then curl -fL --retry 3 -o "$a.part" "$BASE/$a"; mv -f "$a.part" "$a"; fi
done
sha256sum -c ASSETS.sha256
[ -f local25w.hex ] || xz -dk local25w.hex.xz
echo "1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c  local25w.hex" | sha256sum -c -
for t in n6-campaign-part1.tar n6-campaign-part2.tar n6-tables.tar local25-arb-tree.tar; do tar -xf "$t"; done
sh "$HERE/scripts/verify_campaign_inputs.sh" "$D/bulk"
(cd tables/tabjobs && sha256sum -c --quiet "$HERE/checksums/tab_jobs.sha256")
(cd tables/finejobs && sha256sum -c --quiet "$HERE/checksums/fine_jobs.sha256")
(cd cert_W2.5_wc2.5 && sha256sum -c --quiet "$HERE/checksums/local25_arb_tree.sha256")
grep -E '^[0-9a-f]{64}  (tab_d2.table|tab_fine_v2.refine) ' "$HERE/checksums/SHA256SUMS" | awk '{print $1"  tables/"$2}' | sha256sum -c -
echo "all N=6 assets verified in $D"
