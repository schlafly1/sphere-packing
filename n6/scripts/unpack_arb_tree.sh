#!/bin/sh
# unpack_arb_tree.sh [DEST] - restore the arb local tree cert_W2.5_wc2.5/ (input of export_tasks.py, stage1_boxes.py,
# assemble2.py) from the parts n6/local/data/local25_arb_tree.tar.xz.partNN; verifies every sha256.
# Default DEST: n6/local/local25 (giving n6/local/local25/cert_W2.5_wc2.5/, the scripts' default ARB_TREE).
set -eu
N6=$(cd "$(dirname "$0")/.." && pwd); D=$N6/local/data
DEST=${1:-$N6/local/local25}
grep -E ' local25_arb_tree.tar.xz.part[0-9]+$' "$D/SHA256SUMS" | (cd "$D" && sha256sum -c --quiet -)
mkdir -p "$DEST"
cat "$D"/local25_arb_tree.tar.xz.part* | python3 -c "import lzma,sys,shutil; shutil.copyfileobj(lzma.open(sys.stdin.buffer), sys.stdout.buffer, 1<<24)" | tar -C "$DEST" -xf -
(cd "$DEST/cert_W2.5_wc2.5" && sha256sum -c --quiet "$N6/checksums/local25_arb_tree.sha256")
echo "arb tree OK: $DEST/cert_W2.5_wc2.5 ($(ls "$DEST/cert_W2.5_wc2.5" | wc -l) files)"
