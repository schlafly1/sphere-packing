#!/usr/bin/env python3
"""N=6 bulk (pass 1) driver, D4.  usage: nice -n 19 python3 bulk/run_bulk.py [WORKERS] [--shards a:b]
One pass-1 chunk v5 per root (root order), sharded into runs of SHARD consecutive roots. Each shard:
n6prod (cuts, nodecap CAP) -> lean's C checker (clib/verify_lean, every closed tree) -> mpmath selfcheck spot check
-> per-root chunk files + manifest.json (written last; a shard with a manifest is done, others are redone on restart)."""
import os, sys, json, hashlib, subprocess, random, time, struct, shutil, threading
import numpy as np
from concurrent.futures import ThreadPoolExecutor
B = os.path.dirname(os.path.abspath(__file__)); P = os.path.dirname(B)
PROB = P + '/data/lean/n6.problem'; TABF = P + '/data/tab_d2.table.f64'; TABT = P + '/data/tab_d2.table'
ROOTS = B + '/roots/cuts.open.f64'; DEPTHS = B + '/roots/cuts.open.depth'
NEAR = {7035, 7042, 7043, 8643, 8651}   # need the 2.5 degree collar stage (pass 2); not searched here
SHARD = 250; CAP = 10_000_000
ROWS_SHA = '226e6edd9d72aba2e5f2dd0f7cee6180c4c38bd7446bb6ecd687f20398c076a0'
def fnv64(b):
    h = 0xcbf29ce484222325
    for x in b: h = ((h ^ x) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return '%016x' % h
PFNV = fnv64(open(PROB, 'rb').read())
R = np.fromfile(ROOTS, '<f8'); DEP = np.fromfile(DEPTHS, '<i4'); N = len(DEP); D = R.size // (2 * N); R = R.reshape(N, 2 * D)
def f2b(x): return struct.pack('>d', float(x)).hex()
lock = threading.Lock()
def log(msg):
    with lock:
        with open(B + '/progress.log', 'a') as f: f.write(time.strftime('%H:%M:%S ') + msg + '\n')

def chunk_text(k, rec):
    L = ['# realfp-grid chunk v5', '# draft 2', '# problem fnv ' + PFNV, f'# campaign pass 1 index {k}',
         '# rows n6_best.json sha256 ' + ROWS_SHA, f'root #{k}', 'box ' + ' '.join(f2b(x) for x in R[k]), 'top 0']
    L += [rec, 'end 1 0' if rec.startswith('job') else 'end 0 1']
    body = ('\n'.join(L) + '\n').encode()
    return body + f'# sha256 {hashlib.sha256(body).hexdigest()}\n'.encode()

def run_shard(s):
    d = f'{B}/shards/s{s:03d}'; mf = d + '/manifest.json'
    if os.path.exists(mf): return json.load(open(mf))
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    k0, k1 = s * SHARD, min(N, (s + 1) * SHARD); t0 = time.time()
    cuts = sorted(k for k in NEAR if k0 <= k < k1); ranges = []; a = k0
    for k in cuts:
        if a < k: ranges.append((a, k))
        a = k + 1
    if a < k1: ranges.append((a, k1))
    lines = {}; tot = dict(nodes=0, bits=0, secs=0.0)
    for (a, b) in ranges:
        o = f'{d}/r{a}'
        j = json.loads(subprocess.run([P + '/clib/n6prod', PROB, TABF, ROOTS, str(a), str(b), o, '--depths', DEPTHS, '--nodecap', str(CAP)],
                                      check=True, capture_output=True, text=True).stdout)
        for line in open(o + '.trees'):
            w = line.split(); f = dict(zip(w[0:-2:2], w[1:-2:2])); hx = w[-1] if w[-2] == 'hex' else ''
            lines[int(f['root'])] = (line.rstrip('\n'), f, hx)
    closed = [k for k in sorted(lines) if lines[k][1]['ok'] == '1']; unres = []
    for k in range(k0, k1):
        if k in NEAR: unres.append((k, 'near'))
        elif lines[k][1]['ok'] != '1': unres.append((k, 'cap' if int(lines[k][1]['nodes']) > CAP else 'fail'))
    for k in closed: tot['nodes'] += int(lines[k][1]['nodes']); tot['bits'] += int(lines[k][1]['bits']); tot['secs'] += float(lines[k][1]['secs'])
    cpu_unres = sum(float(lines[k][1]['secs']) for k, why in unres if k in lines); nodes_unres = sum(int(lines[k][1]['nodes']) for k, why in unres if k in lines)
    with open(d + '/all.trees', 'w') as f:
        for k in closed: f.write(lines[k][0] + '\n')
    vr = subprocess.run([P + '/clib/verify_lean', PROB, TABT, d + '/all.trees', ROOTS], capture_output=True, text=True).stdout
    last = [l for l in vr.splitlines() if l.startswith('lean rfg_check_x')][-1]; w = last.split()
    vt, va, vrj = int(w[2]), int(w[4]), int(w[6]); vok = (vt == va == len(closed) and vrj == 0)
    rnd = random.Random(1000 + s); small = [k for k in closed if int(lines[k][1]['nodes']) <= 50000]
    pick = sorted(rnd.sample(small, min(2, len(small)))); sc = None
    if pick:
        with open(d + '/sc.trees', 'w') as f:
            for k in pick: f.write(lines[k][0] + '\n')
        so = subprocess.run(['python3', P + '/src/selfcheck.py', PROB, TABT, d + '/sc.trees', '--roots', ROOTS, '--depths', DEPTHS,
                             '--max-leaves-per-root', '150', '--seed', str(s)], capture_output=True, text=True).stdout.strip().splitlines()
        import ast; sc = ast.literal_eval(so[-1]); sc['roots_idx'] = pick
    scok = sc is None or sc['bad'] == 0
    man = []
    for k in range(k0, k1):
        rec = f'job {int(DEP[k])} {lines[k][2]}' if k in lines and lines[k][1]['ok'] == '1' else f'open {int(DEP[k])}'
        body = chunk_text(k, rec); fn = f'p1_{k:06d}.chunk'; open(f'{d}/{fn}', 'wb').write(body)
        man.append(dict(k=k, file=fn, sha256=hashlib.sha256(body).hexdigest(), status='closed' if rec.startswith('job') else dict(unres)[k],
                        nodes=int(lines[k][1]['nodes']) if k in lines else 0, bits=int(lines[k][1]['bits']) if rec.startswith('job') else 0))
    with open(d + '/stats.txt', 'w') as f:
        for k in sorted(lines): f.write(lines[k][0].split(' hex ')[0] + '\n')
    mtxt = ''.join(f"{m['k']} {m['file']} {m['sha256']} {m['status']} {m['nodes']} {m['bits']}\n" for m in man)
    open(d + '/manifest.txt', 'w').write(mtxt)
    out = dict(shard=s, roots=[k0, k1], problem_fnv=PFNV, rows_sha256=ROWS_SHA, closed=len(closed), unresolved=unres,
               nodes=tot['nodes'], bits=tot['bits'], cpu_secs_closed=round(tot['secs'], 2), cpu_secs_unresolved=round(cpu_unres, 2),
               nodes_unresolved=nodes_unres, chunk_bytes=sum(os.path.getsize(f'{d}/{m["file"]}') for m in man),
               verify_lean=dict(tested=vt, accepted=va, rejected=vrj, ok=vok, line=last), selfcheck=sc, selfcheck_ok=scok,
               manifest_txt_sha256=hashlib.sha256(mtxt.encode()).hexdigest(), wall=round(time.time() - t0, 1))
    if vok and scok:
        for fn in os.listdir(d):
            if fn.startswith('r') and (fn.endswith('.trees')) or fn == 'all.trees': os.remove(f'{d}/{fn}')
    json.dump(out, open(mf + '.tmp', 'w'), indent=1); os.replace(mf + '.tmp', mf)
    log(f"s{s:03d} closed {len(closed)} unres {unres} nodes {tot['nodes']} bits {tot['bits']} cpu {tot['secs'] + cpu_unres:.0f}s verify {va}/{vt} sc {sc and sc['bad']} wall {out['wall']}s")
    return out

if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 4
    ns = (N + SHARD - 1) // SHARD; a, b = 0, ns
    if '--shards' in sys.argv: a, b = map(int, sys.argv[sys.argv.index('--shards') + 1].split(':'))
    log(f'start W={W} shards {a}:{b} of {ns}, N={N}, problem fnv {PFNV}')
    with ThreadPoolExecutor(W) as ex:
        for r in ex.map(run_shard, range(a, b)): pass
    log('all done')
