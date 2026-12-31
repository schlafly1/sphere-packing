#!/bin/bash
# Historical checkpoint helper (development of lean-n6 in a separate working copy): copy the tracked files of a
# lean-n6 working copy SRC (committed there by the caller) into lean-n6/ of the sphere-packing checkout DST.
# It does not commit or push; review and commit the result in DST yourself.
# Usage: SRC=/path/to/lean-n6-work DST=/path/to/sphere-packing scripts/push.sh
set -eu
: "${SRC:?set SRC to the lean-n6 working copy}"
: "${DST:?set DST to the sphere-packing checkout}"
files=$(mktemp)
trap 'rm -f "$files"' EXIT
git -C "$SRC" ls-files > "$files"
tar -C "$SRC" -cf - -T "$files" | tar -C "$DST/lean-n6" -xf -
echo "copied $(wc -l < "$files") files from $SRC to $DST/lean-n6"
