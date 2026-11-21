#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""hostworker.py WDIR : build queued cell modules N5Native.FullR1.C<k> with `nice -n 19 lake build`.
Queue: WDIR/q/C<k> (dropped by the box dispatcher). Slots: WDIR/JOBS (re-read every loop; 0 = pause new
work, running builds finish). PAUSE file = same as JOBS 0. Results: WDIR/done/C<k>.{olean,ilean,json} or
WDIR/fail/C<k>.json, build log WDIR/logs/C<k>.log. Resumable: a module whose build was interrupted is rebuilt."""
import os, sys, time, json, subprocess, glob, shutil, resource
W = os.path.abspath(sys.argv[1]); os.chdir(W)
for d in ['q', 'done', 'fail', 'logs']: os.makedirs(d, exist_ok=True)
TC = open('TCBIN').read().strip()
env = dict(os.environ, PATH=TC + ':' + os.environ['PATH'])
open('worker.pid', 'w').write(str(os.getpid()))
log = open('worker.log', 'a')
def L(s): log.write(time.strftime('%Y-%m-%d %H:%M:%S ') + s + '\n'); log.flush()
def jobs():
    if os.path.exists('PAUSE'): return 0
    try: return max(0, int(open('JOBS').read().split()[0]))
    except Exception: return 1
live = {}
L(f'start pid {os.getpid()}')
while True:
    for k, (p, t0, lf) in list(live.items()):
        r = os.wait4(p.pid, os.WNOHANG)
        if r[0] == 0: continue
        rc = os.waitstatus_to_exitcode(r[1]); ru = r[2]; lf.close()
        info = {'m': k, 'rc': rc, 'wall': round(time.time() - t0, 1), 'cpu': round(ru.ru_utime + ru.ru_stime, 1),
                'maxrss_mb': round(ru.ru_maxrss / 1024), 'host': os.uname().nodename, 'arch': os.uname().machine,
                'end': time.strftime('%Y-%m-%d %H:%M:%S')}
        b = f'.lake/build/lib/lean/N5Native/FullR1/{k}'
        if rc == 0 and os.path.exists(b + '.olean'):
            shutil.copy(b + '.olean', f'done/{k}.olean'); shutil.copy(b + '.ilean', f'done/{k}.ilean')
            json.dump(info, open(f'done/{k}.json.tmp', 'w')); os.replace(f'done/{k}.json.tmp', f'done/{k}.json')
        else:
            json.dump(info, open(f'fail/{k}.json', 'w'))
        try: os.remove(f'q/{k}')
        except FileNotFoundError: pass
        L(json.dumps(info)); del live[k]
    q = sorted(os.listdir('q'), key=lambda s: int(s[1:]) if s[1:].isdigit() else 0)
    for k in q:
        if len(live) >= jobs(): break
        if k in live: continue
        if os.path.exists(f'done/{k}.json'): os.remove(f'q/{k}'); continue
        lf = open(f'logs/{k}.log', 'w')
        p = subprocess.Popen(['nice', '-n', '19', 'lake', 'build', f'N5Native.FullR1.{k}'], stdout=lf, stderr=subprocess.STDOUT,
                             env=env, preexec_fn=lambda: os.nice(19))
        live[k] = (p, time.time(), lf); L(f'launch {k} pid {p.pid}')
    if os.path.exists('STOP') and not live: L('STOP'); break
    time.sleep(5)
