#!/bin/bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# hostctl.sh WDIR CMD ... : box-side control of hostworker.py (status | queue K.. | fetch K.. | ack K.. | jobs N | putsrc M < src | start)
W=$1; cmd=$2; shift 2; cd $W || exit 1
case $cmd in
 status) python3 - <<'P'
import os, json, glob
pid = open('worker.pid').read().strip() if os.path.exists('worker.pid') else ''
alive = bool(pid) and os.path.exists(f'/proc/{pid}') and 'hostworker' in open(f'/proc/{pid}/cmdline').read()
d = lambda x: sorted(f.split('/')[-1].rsplit('.', 1)[0] for f in glob.glob(x))
print(json.dumps({'alive': alive, 'jobs': open('JOBS').read().strip() if os.path.exists('JOBS') else None,
  'pause': os.path.exists('PAUSE'), 'q': sorted(os.listdir('q')), 'done': d('done/*.json'), 'fail': d('fail/*.json'),
  'load': open('/proc/loadavg').read().split()[0], 'avail_mb': [int(l.split()[1])//1024 for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0]}))
P
 ;;
 queue) for k in "$@"; do : > q/$k; done; echo queued $# ;;
 fetch) tar cz $(for k in "$@"; do echo done/$k.olean done/$k.ilean done/$k.json; done) | base64 -w0 ;;
 ack) mkdir -p acked; for k in "$@"; do mv done/$k.* acked/; done; echo acked $# ;;
 jobs) echo $1 > JOBS; echo jobs $1 ;;
 putsrc) cat > N5Native/FullR1/$1.lean.tmp && mv N5Native/FullR1/$1.lean.tmp N5Native/FullR1/$1.lean; echo put $1 ;;
 start) if [ -f worker.pid ] && grep -q hostworker /proc/$(cat worker.pid)/cmdline 2>/dev/null; then echo already; else nohup setsid python3 hostworker.py $W > worker.out 2>&1 < /dev/null & echo started; fi ;;
esac
