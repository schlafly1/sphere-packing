#!/bin/bash
# Put math's wleaf certificate at certs/local25w.hex (gitignored) and check its sha256.
# Source: $LOCAL25W_SRC; default: the compressed certificate committed in this repository at
# ../n6/local/data/local25w.hex.xz (committed on sphere-packing main since 4c5cac1; not on
# wip-lean-n6 itself), or the restored plain file
# ../n6/local/data/local25w.hex if it is present. LOCAL25W_SRC may name a plain .hex or an .xz file
# (decompressed with python3's lzma module, as n6/scripts/unpack_local_cert.sh does).
set -e
cd "$(dirname "$0")/.."
DATA=../n6/local/data
if [ -n "$LOCAL25W_SRC" ]; then
  SRC="$LOCAL25W_SRC"
elif [ -f "$DATA/local25w.hex" ]; then
  SRC="$DATA/local25w.hex"
else
  SRC="$DATA/local25w.hex.xz"
fi
SHA=1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c
mkdir -p certs
if [ ! -f certs/local25w.hex ] || [ "$(sha256sum certs/local25w.hex | cut -d' ' -f1)" != "$SHA" ]; then
  if [ ! -f "$SRC" ]; then
    echo "fetch_local25w.sh: certificate source not found: $SRC" >&2
    echo "  (expected ../n6/local/data/local25w.hex.xz in this repository, or set LOCAL25W_SRC)" >&2
    exit 1
  fi
  case "$SRC" in
    *.xz) python3 -c "import lzma,shutil,sys; shutil.copyfileobj(lzma.open(sys.argv[1]), sys.stdout.buffer, 1<<24)" "$SRC" > certs/local25w.hex.tmp ;;
    *) cp "$SRC" certs/local25w.hex.tmp ;;
  esac
  mv certs/local25w.hex.tmp certs/local25w.hex
fi
echo "$SHA  certs/local25w.hex" | sha256sum -c -
