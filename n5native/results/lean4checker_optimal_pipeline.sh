#!/bin/bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Driver used for the leanchecker --fresh replay of N5Native.Optimal on spark-2251,
# 22 November 2026 (see lean4checker.txt and lean4checker_optimal_spark.log).
# Host paths are as on that machine. The successful run was RESUME=1 after an
# earlier run whose step 1 did not build N5Native.Sound2 (fixed below).
# spark port of /workspace/n5native/l4c/opt/pipeline.sh (box).
# Tree: git archive of schlafly1/sphere-packing 8ee8da8, lean/ subdir.
# Cells: ~/n5lean/sp/n5native/asm/olean (600 C*/G* oleans, sha256 == box copies).
set -euo pipefail
ROOT=$HOME/l4c-optimal
TC=$HOME/n5lean/tc/lean-4.35.0-rc2-linux_aarch64/bin
export PATH=$TC:/usr/local/bin:/usr/bin:/bin
LEAN=$ROOT/src/lean
CELLS=$HOME/n5lean/sp/n5native/asm/olean
OVERLAY=$ROOT/opt-asm/olean
LOG=$ROOT/pipeline.log
TM=$ROOT/tm.py
log() { echo "$(date '+%F %T %Z') $*" | tee -a "$LOG"; }
fail() { log "FAILED: $*"; echo 1 > "$ROOT/rc"; exit 1; }
trap 'echo $? > "$ROOT/rc.trap"' EXIT
rm -f "$ROOT/rc" "$ROOT/mode.txt"
log "pipeline start on $(hostname) $(uname -m)"
lean --version | tee -a "$LOG"

# RESUME=1 skips steps 0 and 1 (already done) and starts at step 2.
RESUME=${RESUME:-0}
cd "$LEAN"
if [ "$RESUME" != 1 ]; then
# --- 0. dependencies ---
log "step 0: lake exe cache get"
python3 "$TM" lake exe cache get 2>&1 | tee -a "$LOG"
[ "${PIPESTATUS[0]}" = 0 ] || fail "cache get"

# --- 1. build (parallel is fine: 121 GB RAM) ---
log "step 1: lake build N5Pilot chain + N5Native targets (incl. Sound2) + SphereTriangles.N5Optimal"
python3 "$TM" nice -n 10 lake build \
  N5Pilot.AC.FarChain N5Pilot.AC.Chain N5Pilot.AC.Unique \
  SphereTriangles.N5Optimal \
  N5Native.Final N5Native.FinalUnique N5Native.Assemble N5Native.RootData \
  N5Native.Sound2 \
  2>&1 | tee -a "$LOG"
[ "${PIPESTATUS[0]}" = 0 ] || fail "step 1 lake build"
log "step 1 done"
else
log "RESUME=1: skipping steps 0 and 1"
fi

# --- 2. overlay + assemble T*, Root, N5, Optimal ---
log "step 2: assemble into $OVERLAY"
rm -rf "$OVERLAY"; mkdir -p "$OVERLAY/N5Native/FullR1"
n=0
for f in "$CELLS"/N5Native/FullR1/*.{olean,ilean}; do
  [ -e "$f" ] || continue
  bn=$(basename "$f")
  case $bn in
    T*.olean|T*.ilean|Root.olean|Root.ilean|N5.olean|N5.ilean|X0.*) continue ;;
  esac
  ln -sfn "$f" "$OVERLAY/N5Native/FullR1/$bn"; n=$((n+1))
done
log "linked $n cell files ($(ls $OVERLAY/N5Native/FullR1/*.olean | wc -l) oleans)"
for f in "$LEAN"/.lake/build/lib/lean/N5Native/*.{olean,ilean}; do
  [ -e "$f" ] || continue
  ln -sfn "$f" "$OVERLAY/N5Native/$(basename "$f")"
done
# T*/Root/N5/Optimal import these non-cell N5Native modules; fail early if missing.
for m in Sound2 Assemble Final FinalUnique; do
  [ -f "$OVERLAY/N5Native/$m.olean" ] || fail "overlay missing N5Native/$m.olean"
done
log "overlay check ok: Sound2 Assemble Final FinalUnique present"
export LEAN_PATH="$OVERLAY:$(cd "$LEAN" && lake env printenv LEAN_PATH)"
LEANBIN="$TC/lean"
cd "$LEAN"
for f in $(ls N5Native/FullR1/T*.lean | sort -V) N5Native/FullR1/Root.lean N5Native/FullR1/N5.lean N5Native/Optimal.lean; do
  m=$(basename "$f" .lean); d=$(dirname "$f")
  mkdir -p "$OVERLAY/$d"
  out="$OVERLAY/$d/$m.olean"; ile="$OVERLAY/$d/$m.ilean"
  rm -f "$out" "$ile"
  log "elaborating $d/$m"
  python3 "$TM" "$LEANBIN" -DautoImplicit=false -DmaxHeartbeats=0 "$f" -o "$out" -i "$ile" 2>&1 | tee -a "$LOG"
  [ -f "$out" ] || fail "$m (no olean)"
done
log "step 2 done; Optimal.olean=$(ls -l $OVERLAY/N5Native/Optimal.olean)"

# --- 3. leanchecker ---
cd "$ROOT"
log "leanchecker: $(which leanchecker)"
log "step 3a: leanchecker -v --fresh N5Native.Optimal"
set +e
python3 "$TM" nice -n 10 leanchecker -v --fresh N5Native.Optimal 2>&1 | tee -a "$LOG" "$ROOT/fresh-optimal.log"
rc=${PIPESTATUS[0]}
set -e
if [ "$rc" = 0 ]; then
  log "step 3a SUCCESS --fresh N5Native.Optimal rc=0"
  echo fresh > "$ROOT/mode.txt"; echo 0 > "$ROOT/rc"; exit 0
fi
log "step 3a failed rc=$rc; falling back to non-fresh"
log "step 3b: leanchecker -v N5Native.Optimal"
set +e
python3 "$TM" nice -n 10 leanchecker -v N5Native.Optimal 2>&1 | tee -a "$LOG" "$ROOT/nonfresh-optimal.log"
rc=${PIPESTATUS[0]}
set -e
log "step 3b done rc=$rc"
if [ "$rc" = 0 ]; then echo nonfresh > "$ROOT/mode.txt"; fi
echo "$rc" > "$ROOT/rc"
exit "$rc"
