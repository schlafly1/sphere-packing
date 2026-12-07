# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Print progress of a certified four-squares run.

usage:
  python n4_monitor.py [outdir]
default outdir: C:\\sd\\grok\\n4cert\\run   (or ./cert_out)
"""
from __future__ import annotations
import json, os, sys, time

DEFAULTS = [
    r'C:\sd\grok\n4cert\run',
    os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert_out'),
]


def fmt_dur(s):
    if s is None:
        return '?'
    s = int(s)
    h, r = divmod(s, 3600)
    m, r = divmod(r, 60)
    return f'{h}h {m:02d}m {r:02d}s'


def main():
    outdir = sys.argv[1] if len(sys.argv) > 1 else None
    if not outdir:
        outdir = next((p for p in DEFAULTS if os.path.exists(os.path.join(p, 'status.json'))), DEFAULTS[0])
    status_path = os.path.join(outdir, 'status.json')
    pid_path = os.path.join(os.path.dirname(outdir.rstrip('\\/')), 'run.pid')
    if os.path.basename(outdir) != 'run':
        # also try sibling / parent
        alt = os.path.join(os.path.dirname(outdir), 'run.pid')
        if os.path.exists(alt):
            pid_path = alt
    parent = os.path.dirname(outdir.rstrip('\\/'))
    for cand in (os.path.join(parent, 'run.pid'), os.path.join(outdir, 'run.pid'),
                 r'C:\sd\grok\n4cert\run.pid'):
        if os.path.exists(cand):
            pid_path = cand
            break

    print(f'outdir = {outdir}')
    print(f'status = {status_path}  exists={os.path.exists(status_path)}')
    if os.path.exists(pid_path):
        pid = open(pid_path, encoding='utf-8').read().strip()
        print(f'pid file = {pid_path}  pid={pid}')
        if sys.platform == 'win32':
            import subprocess
            r = subprocess.run(['tasklist', '/FI', f'PID eq {pid}', '/FO', 'CSV', '/NH'],
                               capture_output=True, text=True)
            alive = pid in r.stdout and 'No tasks' not in r.stdout
            print(f'process alive = {alive}  {r.stdout.strip()[:200]}')
        else:
            try:
                os.kill(int(pid), 0)
                print('process alive = True')
            except Exception:
                print('process alive = False')
    if not os.path.exists(status_path):
        print('no status.json yet')
        return 1
    st = json.load(open(status_path, encoding='utf-8'))
    print(f"phase = {st.get('phase')}  pass = {st.get('pass_index')}")
    print(f"eta (tolerance) = {st.get('eta')}  RT = {st.get('RT')}")
    print(f"workers = {st.get('workers')}  priority = {st.get('priority')}")
    print(f"started = {st.get('started')}  updated = {st.get('updated')}")
    print(f"nodes = {st.get('nodes')}  rate = {st.get('nodes_per_sec')}")
    if st.get('nodes_per_sec'):
        print(f"  ({st['nodes_per_sec']:.2f} nodes/s this process)")
    print(f"chunks_total = {st.get('chunks_total')}  already = {st.get('chunks_already')}  todo = {st.get('chunks_todo')}")
    done = st.get('done') or {}
    for k, v in done.items():
        print(f"  done[{k}] = {len(v)}")
    print(f"survivors_open (running tally) = {st.get('survivors_open')}")
    if st.get('eta_seconds') is not None:
        print(f"ETA this pass = {fmt_dur(st.get('eta_seconds'))}")
    last = st.get('last_chunk')
    if last:
        print(f"last chunk = {last}")
    print(f"conclusion = {st.get('conclusion')}")
    # log tails
    for log in (os.path.join(parent, 'logs', 'run.out'),
                os.path.join(outdir, 'run.out'),
                r'C:\sd\grok\n4cert\logs\run.out'):
        if os.path.exists(log):
            lines = open(log, encoding='utf-8', errors='replace').read().splitlines()
            print(f'--- last 8 lines of {log} ---')
            for ln in lines[-8:]:
                print(ln)
            break
    return 0


if __name__ == '__main__':
    sys.exit(main())
