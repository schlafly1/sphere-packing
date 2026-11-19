#!/bin/bash
# Cross-build an aarch64 n5check from the lake IR of lean/n5check (same Lean code) with zig and the official
# aarch64 Lean runtime. Set LEAN_AARCH64 (unpacked lean-4.35.0-rc2-linux_aarch64), ZIG (zig binary) and, for
# libc++.a/libc++abi.a/libunwind.a, BUILD_DIR. Run `cd lean/n5check && lake build` first.
set -e
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
L="${LEAN_AARCH64:?set LEAN_AARCH64}"; Z="${ZIG:-zig}"; B="${BUILD_DIR:-$PWD}"
IR="$ROOT/lean/n5check/.lake/build/ir"
cd "$B"
$Z cc -target aarch64-linux-gnu.2.27 -O3 -DNDEBUG -fno-strict-aliasing -I $L/include -c $IR/N5Check.c -o N5Check.o
$Z cc -target aarch64-linux-gnu.2.27 -O3 -DNDEBUG -fno-strict-aliasing -I $L/include -c $IR/N5Far/Comp.c -o Comp.o
$Z cc -target aarch64-linux-gnu.2.27 -o n5check-aarch64 N5Check.o Comp.o -L $L/lib/lean -Wl,--start-group -lInit -lleanrt -lStd -Wl,--end-group ./libc++.a ./libc++abi.a ./libunwind.a $L/lib/libgmp.a $L/lib/libuv.a -lpthread -ldl -lrt -lm
sha256sum n5check-aarch64 "$ROOT/lean/n5check/.lake/build/bin/n5check"
