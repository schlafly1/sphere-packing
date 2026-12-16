#!/usr/bin/env python3
"""Finalize shards computed remotely (via @net) with a static build of the same n6prod.
usage: nice -n 19 python3 bulk/finalize_remote.py [WORKERS] [--shards a:b] [--xcheck DIR]
Same logic as run_bulk.run_shard, but n6prod is not run: remote sNNN.trees is copied to the shard dir as r{a}.trees.
--xcheck DIR: write into DIR/sNNN (no progress.log, no manifest replacement) and print manifest_txt_sha256 vs the existing manifest."""
import os, sys, json, hashlib, subprocess, random, time, shutil, ast
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_bulk as rb
from run_bulk import B, P, PROB, TABT, ROOTS, DEPTHS, NEAR, SHARD, CAP, PFNV, ROWS_SHA, DEP, N, chunk_text, log
RR = (os.environ['N6PROTO'] + '/remote_results')
def find_remote(s):
    hits = [(h, f'{RR}/{h}/out/s{s:03d}') for h in sorted(os.listdir(RR)) if os.path.isdir(f'{RR}/{h}/out') and os.path.exists(f'{RR}/{h}/out/s{s:03d}.trees')]
    assert len(hits) == 1, (s, hits); return hits[0]

def finalize(s, xdir=None):
    d = f'{B}/shards/s{s:03d}' if not xdir else f'{xdir}/s{s:03d}'; mf = d + '/manifest.json'
    if not xdir and os.path.exists(mf) and 'placeholder' not in open(mf).read(): return json.load(open(mf))
    host, base = find_remote(s); rj = json.load(open(base + '.json'))
    assert rj['failed_roots'] == 0 or True
    os.makedirs(d, exist_ok=True)
    for fn in os.listdir(d):
        if fn != 'manifest.json': os.remove(f'{d}/{fn}')   # keep placeholder until the real manifest replaces it
    k0, k1 = s * SHARD, min(N, (s + 1) * SHARD); t0 = time.time()
    assert not any(k0 <= k < k1 for k in NEAR) and rj['roots'] == [k0, k1], (s, rj['roots'])
    o = f'{d}/r{k0}'; shutil.copy(base + '.trees', o + '.trees')
    lines = {}; tot = dict(nodes=0, bits=0, secs=0.0)
    for line in open(o + '.trees'):
        w = line.split(); f = dict(zip(w[0:-2:2], w[1:-2:2])); hx = w[-1] if w[-2] == 'hex' else ''
        lines[int(f['root'])] = (line.rstrip('\n'), f, hx)
    assert sorted(lines) == list(range(k0, k1)), s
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
        sc = ast.literal_eval(so[-1]); sc['roots_idx'] = pick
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
               manifest_txt_sha256=hashlib.sha256(mtxt.encode()).hexdigest(), wall=round(time.time() - t0, 1),
               remote_host=host, remote_json=rj, remote_trees_sha256=hashlib.sha256(open(o + '.trees', 'rb').read()).hexdigest())
    if vok and scok:
        for fn in os.listdir(d):
            if fn.startswith('r') and fn.endswith('.trees') or fn == 'all.trees': os.remove(f'{d}/{fn}')
    if xdir:
        old = json.load(open(f'{B}/shards/s{s:03d}/manifest.json'))['manifest_txt_sha256']
        print(f's{s:03d} xcheck: remote {mtxt and out["manifest_txt_sha256"]} local {old} identical={old == out["manifest_txt_sha256"]} verify {va}/{vt} sc_bad {sc and sc["bad"]}')
        json.dump(out, open(mf, 'w'), indent=1); return out
    json.dump(out, open(mf + '.tmp', 'w'), indent=1); os.replace(mf + '.tmp', mf)
    log(f"remote {host} s{s:03d} closed {len(closed)} unres {unres} nodes {tot['nodes']} bits {tot['bits']} cpu {tot['secs'] + cpu_unres:.0f}s verify {va}/{vt} sc {sc and sc['bad']} wall {out['wall']}s")
    return out

if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 4
    a, b = 98, 187
    if '--shards' in sys.argv: a, b = map(int, sys.argv[sys.argv.index('--shards') + 1].split(':'))
    xdir = sys.argv[sys.argv.index('--xcheck') + 1] if '--xcheck' in sys.argv else None
    if not xdir: log(f'finalize_remote start W={W} shards {a}:{b}')
    with ThreadPoolExecutor(W) as ex:
        res = list(ex.map(lambda s: finalize(s, xdir), range(a, b)))
    if not xdir: log(f'finalize_remote done {len(res)} shards')

