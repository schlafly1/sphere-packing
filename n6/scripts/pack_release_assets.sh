#!/bin/sh
# pack_release_assets.sh OUT_DIR - pack the hosted N=6 global-campaign assets (not run yet: the release
# n6-data-v1 has not been created; creating it needs Roger's approval).
#   N6PROTO   producer working tree (contains producer/bulk, producer/data/tab_d2.table, producer/data/fine/)
#   TABJOBS   directory of the 50 pair-table job files (realfp grid/n6/tab.py jobs; list in checksums/tab_jobs.sha256)
#   FINEJOBS  directory of the 66 fine job files (realfp grid/n6/fine_jobs.py; list in checksums/fine_jobs.sha256)
set -eu
O=${1:?usage: pack_release_assets.sh OUT_DIR}; mkdir -p "$O"
HERE=$(cd "$(dirname "$0")/.." && pwd)
P=${N6PROTO:?set N6PROTO}; TJ=${TABJOBS:?set TABJOBS}; FJ=${FINEJOBS:?set FINEJOBS}
# campaign: exactly the files gen_ndfull.py reads, split into two tars (check each is under 2 GiB)
awk '{print "bulk/"$2}' "$HERE/checksums/campaign_inputs.sha256" > "$O/campaign.list"
n=$(wc -l < "$O/campaign.list"); h=$((n / 2))
head -n $h "$O/campaign.list" > "$O/c1.list"; tail -n +$((h + 1)) "$O/campaign.list" > "$O/c2.list"
tar -C "$P/producer" -cf "$O/n6-campaign-part1.tar" -T "$O/c1.list"
tar -C "$P/producer" -cf "$O/n6-campaign-part2.tar" -T "$O/c2.list"
T=$(mktemp -d); mkdir -p "$T/tables"
cp "$P/producer/data/tab_d2.table" "$P/producer/data/fine/tab_fine_v2.refine" "$T/tables/"
cp -r "$TJ" "$T/tables/tabjobs"; cp -r "$FJ" "$T/tables/finejobs"
tar -C "$T" -cf "$O/n6-tables.tar" tables
rm -rf "$T" "$O"/*.list
(cd "$O" && sha256sum n6-campaign-part*.tar n6-tables.tar > ASSETS.sha256)
ls -l "$O"
