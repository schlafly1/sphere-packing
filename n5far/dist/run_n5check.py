#!/usr/bin/env python3
"""Compiled Lean checker driver for one host (stdlib only).

usage: run_n5check.py run    [--certs DIR] [-j N]   # resumable; reads JOBS each loop; PAUSE file stops new units
       run_n5check.py status [--certs DIR]
Outputs: out/<unit>.json (one JSON line from n5check), run.log (one line per unit), n5check.pid
"""
import os, sys, time, json, glob, subprocess, argparse
HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, 'n5check')
OUT = os.path.join(HERE, 'out')
ARGS = ['--maxfix', '10']

def units(certs):
    fs = glob.glob(os.path.join(certs, '*.cert.xz'))
    us = [os.path.basename(f)[:-8] for f in fs]
    def size(u):
        try: return os.path.getsize(os.path.join(certs, u + '.cert.xz'))
        except OSError: return 0
    return sorted(us, key=size)          # small first

def jobs(default):
    try: return max(0, int(open(os.path.join(HERE, 'JOBS')).read().split()[0]))
    except Exception: return default

def rfar_sec(certs, u):
    try: return json.load(open(os.path.join(certs, u + '.json'))).get('sec', 0.0)
    except Exception: return 0.0

def status(certs):
    us = units(certs); done = ok = bad = 0; sec = 0.0; fails = []; rdone = 0.0; rleft = 0.0
    for u in us:
        p = os.path.join(OUT, u + '.json')
        if not os.path.exists(p): rleft += rfar_sec(certs, u); continue
        done += 1; rdone += rfar_sec(certs, u)
        try:
            d = json.loads(open(p).readline())
            sec += d.get('sec', 0)
            if d.get('ok') and not d.get('fails'): ok += 1
            else: bad += 1; fails.append(u)
        except Exception: bad += 1; fails.append(u)
    running = len(glob.glob(os.path.join(OUT, '*.tmp')))
    ratio = sec / rdone if rdone > 0 else None
    j = jobs(-1)
    eta_h = round(rleft * ratio / max(j, 1) / 3600, 1) if ratio else None
    print(json.dumps({'total': len(us), 'done': done, 'ok': ok, 'fail': bad, 'running': running,
                      'cpu_sec': round(sec), 'ratio_vs_rfar': round(ratio, 2) if ratio else None,
                      'rfar_sec_left': round(rleft), 'eta_h_at_jobs': eta_h, 'jobs': j,
                      'paused': os.path.exists(os.path.join(HERE, 'PAUSE')), 'fails': fails[:20]}))

def run(certs, j0):
    os.makedirs(OUT, exist_ok=True)
    open(os.path.join(HERE, 'n5check.pid'), 'w').write(str(os.getpid()))
    for t in glob.glob(os.path.join(OUT, '*.tmp')): os.remove(t)
    todo = [u for u in units(certs) if not os.path.exists(os.path.join(OUT, u + '.json'))]
    live = {}
    log = open(os.path.join(HERE, 'run.log'), 'a')
    while todo or live:
        for u, (p, t0) in list(live.items()):
            if p.poll() is not None:
                tmp = os.path.join(OUT, u + '.json.tmp')
                okline = ''
                try: okline = open(tmp).readline()[:160]
                except Exception: pass
                if okline.startswith('{'):
                    os.replace(tmp, os.path.join(OUT, u + '.json'))
                else:
                    os.replace(tmp, os.path.join(OUT, u + '.err'))
                log.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')} {u} rc={p.returncode} {round(time.time()-t0,1)}s {okline[:120]}\n"); log.flush()
                del live[u]
        paused = os.path.exists(os.path.join(HERE, 'PAUSE'))
        while todo and not paused and len(live) < jobs(j0):
            u = todo.pop(0)
            cert = os.path.join(certs, u + '.cert.xz')
            tmp = open(os.path.join(OUT, u + '.json.tmp'), 'w')
            p = subprocess.Popen(f"xz -dc '{cert}' | nice -n 19 '{BIN}' {' '.join(ARGS)}", shell=True,
                                 stdout=tmp, stderr=subprocess.DEVNULL, preexec_fn=lambda: os.nice(19))
            tmp.close(); live[u] = (p, time.time())
        if paused and not live: break
        time.sleep(1)
    log.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')} RUN_EXIT todo={len(todo)}\n"); log.close()

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('cmd'); ap.add_argument('--certs', default=os.path.join(HERE, '..', 'rfar_bundle', 'work', 'out'))
    ap.add_argument('-j', type=int, default=2); a = ap.parse_args()
    if a.cmd == 'run': run(a.certs, a.j)
    else: status(a.certs)
