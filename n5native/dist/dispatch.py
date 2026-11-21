#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""dispatch.py run|status|once : box-side dynamic handout of the 600 cell modules N5Native.FullR1.C<k>.
hosts.json: {host: {"wdir":..., "jobs": N, "enabled": bool, "ssh": "ssh-alias", "wsl": bool}}; edit it any time
(re-read each loop) to add a host, change slots, or disable one. "box" runs locally; other hosts are reached by
`ssh` (through `wsl -e` when "wsl" is true, as for the Windows hosts of our run). Each host keeps <= jobs+1 modules queued+running.
Artifacts land in ../asm/olean/N5Native/FullR1/ (+ results/C<k>.json); state in state.json (resumable: rerun `run`).
reassign HOST: give a dead host's unfinished modules back to the pool."""
import json, os, sys, time, subprocess, base64, io, tarfile, shutil
D = os.path.dirname(os.path.abspath(__file__)); os.chdir(D)
LEAN = os.path.abspath('../../lean')      # the repository's Lean project
ASM = os.path.abspath('../asm/olean/N5Native/FullR1'); os.makedirs(ASM, exist_ok=True); os.makedirs('results', exist_ok=True)
AUTOV2 = True   # a failed C<k> is retried as G<k> (genAndChk2) automatically (tools/genv2.py)
PLAN = json.load(open(f'{LEAN}/N5Native/FullR1/plan.json'))
def L(s):
    with open('dispatch.log', 'a') as f: f.write(time.strftime('%Y-%m-%d %H:%M:%S ') + s + '\n')
def load():
    if os.path.exists('state.json'): return json.load(open('state.json'))
    mods = PLAN['modules']
    order = sorted(mods, key=lambda k: (-mods[k]['est_s'], int(k[1:])))
    return {'mods': {k: {'est': mods[k]['est_s'], 'ncells': len(mods[k]['cells']), 'st': 'pending', 'host': None} for k in order}, 'seen': {}}
def save(S): json.dump(S, open('state.json.tmp', 'w'), indent=0); os.replace('state.json.tmp', 'state.json')
def ctl(h, cfg, *args, timeout=120, inp=None):
    w = cfg['wdir']; cmd = f"bash {w}/hostctl.sh {w} " + ' '.join(args)
    if h == 'box': c = ['bash', '-c', cmd]
    else:
        tgt = cfg.get('ssh', h); rc = f"wsl -e {cmd}" if cfg.get('wsl', False) else cmd
        c = ['ssh', '-4', '-o', 'BatchMode=yes', '-o', 'ConnectTimeout=20', tgt, rc]
    r = subprocess.run(c, capture_output=True, text=True, timeout=timeout, input=inp)
    return r.stdout.strip()
def step(S):
    H = json.load(open('hosts.json'))
    for h, cfg in H.items():
        if not cfg.get('enabled', True): continue
        try: st = json.loads(ctl(h, cfg, 'status').splitlines()[-1])
        except Exception as e: L(f'{h} unreachable/status error: {e!r}'[:300]); continue
        S['seen'][h] = {'t': time.strftime('%Y-%m-%d %H:%M:%S'), **{k: st[k] for k in ['alive', 'jobs', 'load', 'avail_mb']}, 'q': len(st['q'])}
        if not st['alive']: L(f'{h} worker not alive')
        done = [k for k in st['done'] if k in S['mods'] and S['mods'][k]['st'] != 'done']
        for i in range(0, len(done), 20):
            ks = done[i:i + 20]
            try:
                raw = base64.b64decode(ctl(h, cfg, 'fetch', *ks, timeout=600))
                tf = tarfile.open(fileobj=io.BytesIO(raw)); tmp = f'fetch_tmp_{h}'; shutil.rmtree(tmp, ignore_errors=True); tf.extractall(tmp)
                for k in ks:
                    info = json.load(open(f'{tmp}/done/{k}.json'))
                    shutil.move(f'{tmp}/done/{k}.olean', f'{ASM}/{k}.olean'); shutil.move(f'{tmp}/done/{k}.ilean', f'{ASM}/{k}.ilean')
                    json.dump(info, open(f'results/{k}.json', 'w'))
                    S['mods'][k].update(st='done', host=h, wall=info['wall'], cpu=info['cpu'], rss=info['maxrss_mb']); L(f'{h} done {k} {info}')
                ctl(h, cfg, 'ack', *ks); save(S)
            except Exception as e: L(f'{h} fetch error {ks}: {e!r}'[:300])
        for k in st['fail']:
            if k in S['mods'] and S['mods'][k]['st'] != 'fail':
                S['mods'][k].update(st='fail', host=h); L(f'{h} FAIL {k}')
                if k.startswith('C') and AUTOV2:
                    g = 'G' + k[1:]
                    r = subprocess.run(['python3', f'{D}/../tools/genv2.py', 'FullR1', k], cwd=LEAN, capture_output=True, text=True)
                    L(f'genv2 {k}: rc={r.returncode} {r.stdout.strip()[-200:]} {r.stderr.strip()[-200:]}')
                    if r.returncode == 0 and g not in S['mods']:
                        S['mods'][g] = {'est': S['mods'][k]['est'], 'ncells': S['mods'][k].get('ncells'), 'st': 'pending', 'host': None, 'v2of': k}
                        L(f'added {g} (gc2 retry of {k})')
        mine = [k for k, m in S['mods'].items() if m['host'] == h and m['st'] == 'q']
        lost = [k for k in mine if k not in st['q'] and k not in st['done']]
        if lost: ctl(h, cfg, 'queue', *lost); L(f'{h} requeued {lost}')
        want = int(cfg['jobs']) + 1 - len(mine)
        if want > 0:
            new = sorted([k for k, m in S['mods'].items() if m['st'] == 'pending'], key=lambda k: 0 if k.startswith('G') else 1)[:want]
            if new:
                for k in new:
                    if k.startswith('G'):
                        ctl(h, cfg, 'putsrc', k, inp=open(f'{LEAN}/N5Native/FullR1/{k}.lean').read())
                ctl(h, cfg, 'queue', *new)
                for k in new: S['mods'][k].update(st='q', host=h, t_assign=time.time())
                L(f'{h} assigned {new}')
        save(S)
    c = {}
    for m in S['mods'].values(): c[m['st']] = c.get(m['st'], 0) + 1
    dn = [m for m in S['mods'].values() if m['st'] == 'done']
    pr = {'t': time.strftime('%Y-%m-%d %H:%M:%S %Z'), 'counts': c, 'est_h_done': round(sum(m['est'] for m in dn) / 3600, 1),
          'est_h_total': round(sum(m['est'] for m in S['mods'].values()) / 3600, 1),
          'cpu_h_done': round(sum(m.get('cpu', 0) for m in dn) / 3600, 2), 'hosts': S['seen'],
          'per_host_done': {h: sum(1 for m in dn if m['host'] == h) for h in S['seen']}}
    json.dump(pr, open('progress.json', 'w'), indent=1)
    L('progress ' + json.dumps({k: pr[k] for k in ['counts', 'est_h_done', 'cpu_h_done', 'per_host_done']}))
if __name__ == '__main__':
    cmd = sys.argv[1]; S = load()
    if cmd == 'once': step(S)
    elif cmd == 'run':
        open('dispatch.pid', 'w').write(str(os.getpid()))
        while not os.path.exists('STOP'): step(S); time.sleep(120)
    elif cmd == 'addv2':      # addv2 C<k>: (dispatcher stopped) add G<k> for an already-failed C<k>
        k = sys.argv[2]; g = 'G' + k[1:]
        subprocess.run(['python3', f'{D}/../tools/genv2.py', 'FullR1', k], cwd=LEAN, check=True)
        S['mods'][g] = {'est': S['mods'][k]['est'], 'ncells': S['mods'][k].get('ncells'), 'st': 'pending', 'host': None, 'v2of': k}
        save(S); print('added', g)
    elif cmd == 'reassign':
        n = 0
        for k, m in S['mods'].items():
            if m['host'] == sys.argv[2] and m['st'] == 'q': m.update(st='pending', host=None); n += 1
        save(S); print('reassigned', n)
    print(open('progress.json').read() if os.path.exists('progress.json') else '')
