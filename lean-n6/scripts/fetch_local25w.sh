#!/bin/bash
# Put math's wleaf certificate at certs/local25w.hex (gitignored) and check its sha256.
# Source: $LOCAL25W_SRC, default the box copy /workspace/n6proto/wleaf/final/local25w.hex.
set -e
cd "$(dirname "$0")/.."
SRC="${LOCAL25W_SRC:-/workspace/n6proto/wleaf/final/local25w.hex}"
SHA=1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c
mkdir -p certs
if [ ! -f certs/local25w.hex ] || [ "$(sha256sum certs/local25w.hex | cut -d' ' -f1)" != "$SHA" ]; then
  cp "$SRC" certs/local25w.hex.tmp
  mv certs/local25w.hex.tmp certs/local25w.hex
fi
echo "$SHA  certs/local25w.hex" | sha256sum -c -
