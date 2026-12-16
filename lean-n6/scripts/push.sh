#!/bin/bash
# Checkpoint push: commit in /var/tmp/n6lean (done by caller), copy tracked files to lean-n6/ of the
# sphere-packing checkout (branch wip-lean-n6), commit and push that branch only.
set -e
MSG="$1"
cd /var/tmp/n6lean
git ls-files > /tmp/n6files.txt
cd /var/tmp/n6plan/sphere-packing
test "$(git branch --show-current)" = wip-lean-n6
tar -C /var/tmp/n6lean -cf - -T /tmp/n6files.txt | tar -C lean-n6 -xf -
git add lean-n6
git -c user.name="Grok Bot" -c user.email=bot@localhost commit -q -m "$MSG"
git push -q origin wip-lean-n6:wip-lean-n6
git log --oneline -1
