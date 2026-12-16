#!/bin/sh
# unpack_local_cert.sh [OUT] - restore the EXACT local wleaf certificate that Lean checks (N6.LocalW.cert_ok)
# from n6/local/data/local25w.hex.xz and verify its sha256. Default OUT: n6/local/data/local25w.hex.
# Then: cd lean-n6 && LOCAL25W_SRC=<OUT> sh scripts/fetch_local25w.sh   (puts it at lean-n6/certs/local25w.hex)
set -eu
N6=$(cd "$(dirname "$0")/.." && pwd); D=$N6/local/data
OUT=${1:-$D/local25w.hex}
SHA=1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c
grep ' local25w.hex.xz$' "$D/SHA256SUMS" | (cd "$D" && sha256sum -c --quiet -)
python3 -c "import lzma,shutil,sys; shutil.copyfileobj(lzma.open(sys.argv[1]), open(sys.argv[2]+'.tmp','wb'), 1<<24)" "$D/local25w.hex.xz" "$OUT"
mv -f "$OUT.tmp" "$OUT"
echo "$SHA  $OUT" | sha256sum -c -
