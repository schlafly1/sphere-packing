#!/bin/sh
# rerun_v4.sh - rerun the tasks rejected by wprod_v3 with wprod_v4 (active-edge candidates); the v3 json/hex go to full/rej_v3/
cd "$(dirname "$0")"
mkdir -p full/rej_v3
python3 - > full/rerun.txt <<'PY'
import json,glob,shutil,os
for f in sorted(glob.glob('full/t*.json')):
    d=json.load(open(f))
    if not d['accepted']:
        print(d['task']); shutil.move(f,'full/rej_v3/')
        h=f[:-5]+'.hex'
        if os.path.exists(h): shutil.move(h,'full/rej_v3/')
PY
xargs -P 4 -n 1 nice -n 19 ./clib/wprod_v4 local25w.problem tasks full --fdepth 20 --slabsearch 18 < full/rerun.txt >> full/run.log 2>> full/err.log
echo rerun done $(date) >> full/run.log
