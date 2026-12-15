#!/usr/bin/env python3
"""Finalize cap-root reruns: bulk/caproots/out/capK.trees -> verify_lean + selfcheck spot check -> caproots/chunks/p1_KKKKKK.chunk + manifest.{txt,json}.
Original shard manifests are not modified. usage: python3 bulk/finalize_caproots.py K [K ...]"""
import os, sys, json, hashlib, subprocess, ast
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run_bulk import B, P, PROB, TABT, ROOTS, DEPTHS, PFNV, ROWS_SHA, DEP, chunk_text
C = B + '/caproots'; os.makedirs(C + '/chunks', exist_ok=True)
res = []
for k in map(int, sys.argv[1:]):
    tf = f'{C}/out/cap{k}.trees'; j = json.load(open(f'{C}/out/cap{k}.json'))
    line = open(tf).read().strip(); w = line.split(); f = dict(zip(w[0:-2:2], w[1:-2:2])); hx = w[-1] if w[-2] == 'hex' else ''
    assert int(f['root']) == k and j['roots'] == [k, k + 1]
    e = dict(k=k, ok=f['ok'] == '1', nodes=int(f['nodes']), bits=int(f['bits']), cpu_secs=float(f['secs']), nodecap=int(j.get('nodecap', 0)) if 'nodecap' in j else None)
    if e['ok']:
        vr = subprocess.run([P + '/clib/verify_lean', PROB, TABT, tf, ROOTS], capture_output=True, text=True).stdout
        last = [l for l in vr.splitlines() if l.startswith('lean rfg_check_x')][-1]; x = last.split()
        e['verify_lean'] = dict(tested=int(x[2]), accepted=int(x[4]), rejected=int(x[6]), line=last)
        so = subprocess.run(['python3', P + '/src/selfcheck.py', PROB, TABT, tf, '--roots', ROOTS, '--depths', DEPTHS,
                             '--max-leaves-per-root', '150', '--seed', str(k)], capture_output=True, text=True).stdout.strip().splitlines()
        e['selfcheck'] = ast.literal_eval(so[-1])
        if e['verify_lean']['accepted'] == 1 and e['verify_lean']['rejected'] == 0 and e['selfcheck']['bad'] == 0:
            body = chunk_text(k, f'job {int(DEP[k])} {hx}'); fn = f'p1_{k:06d}.chunk'; open(f'{C}/chunks/{fn}', 'wb').write(body)
            e['file'] = 'chunks/' + fn; e['sha256'] = hashlib.sha256(body).hexdigest(); e['chunk_bytes'] = len(body)
    e['trees_sha256'] = hashlib.sha256(open(tf, 'rb').read()).hexdigest(); e['status'] = 'closed' if 'sha256' in e else 'unresolved'
    res.append(e); print(e)
old = json.load(open(C + '/manifest.json')) if os.path.exists(C + '/manifest.json') else {}
allr = {r['k']: r for r in old.get('roots', [])}; allr.update({r['k']: r for r in res})
R = [allr[k] for k in sorted(allr)]
mt = ''.join(f"{r['k']} {r.get('file', '-')} {r.get('sha256', '-')} {r['status']} {r['nodes']} {r['bits']}\n" for r in R)
open(C + '/manifest.txt', 'w').write(mt)
json.dump(dict(problem_fnv=PFNV, rows_sha256=ROWS_SHA, note='cap-root reruns; originals stay in shard manifests as status cap', roots=R,
               manifest_txt_sha256=hashlib.sha256(mt.encode()).hexdigest()), open(C + '/manifest.json', 'w'), indent=1)

