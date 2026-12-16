#!/usr/bin/env python3
"""Aggregate the bulk: re-hash every chunk against its shard manifest, cross-check each chunk's box and depth against the
pass-0 root list bulk/pass0/cuts.roots (draft 2 text), and write bulk/SUMMARY.json and bulk/MANIFESTS.txt."""
import os, json, hashlib, glob, re
B = os.path.dirname(os.path.abspath(__file__))
rt = open(B + '/pass0/cuts.roots').read().split('\n')
body = '\n'.join(rt[:-2]) + '\n'; trailer = rt[-2]
assert trailer == '# sha256 ' + hashlib.sha256(body.encode()).hexdigest(), 'roots trailer'
ls = [l for l in rt if l and not l.startswith('#')]
assert ls[0] == 'realfp-grid-roots 1' and ls[1] == 'draft 2'
N = int(ls[4].split()[1]); roots = ls[5:5 + N]; assert len(roots) == N
S = dict(nodes=0, bits=0, chunk_bytes=0, cpu_closed=0.0, cpu_unres=0.0, closed=0, chunks=0, verify_tested=0, verify_accepted=0,
         verify_rejected=0, sc_roots=0, sc_leaves=0, sc_checked=0, sc_bad=0)
unres = []; shards = []; bad = []
for mf in sorted(glob.glob(B + '/shards/s*/manifest.json')):
    d = os.path.dirname(mf); m = json.load(open(mf)); shards.append(m['shard'])
    S['nodes'] += m['nodes']; S['bits'] += m['bits']; S['chunk_bytes'] += m['chunk_bytes']; S['cpu_closed'] += m['cpu_secs_closed']
    S['cpu_unres'] += m['cpu_secs_unresolved']; S['closed'] += m['closed']; unres += m['unresolved']
    v = m['verify_lean']; S['verify_tested'] += v['tested']; S['verify_accepted'] += v['accepted']; S['verify_rejected'] += v['rejected']
    if m['selfcheck']: S['sc_roots'] += m['selfcheck']['roots']; S['sc_leaves'] += m['selfcheck']['leaves']; S['sc_checked'] += m['selfcheck']['checked']; S['sc_bad'] += m['selfcheck']['bad']
    mt = open(d + '/manifest.txt').read(); assert hashlib.sha256(mt.encode()).hexdigest() == m['manifest_txt_sha256']
    for line in mt.splitlines():
        k, fn, sh, st, nodes, bits = line.split(); k = int(k)
        c = open(f'{d}/{fn}', 'rb').read(); S['chunks'] += 1
        if hashlib.sha256(c).hexdigest() != sh: bad.append((k, 'sha')); continue
        t = c.decode().split('\n'); bx = [l for l in t if l.startswith('box ')][0][4:]
        rec = [l for l in t if l.startswith('job ') or l.startswith('open ')][0].split()
        dep, rb = roots[k].split(' ', 1)
        if bx != rb or rec[1] != dep: bad.append((k, 'box/depth'))
        h = '\n'.join(t[:-2]) + '\n'
        if t[-2] != '# sha256 ' + hashlib.sha256(h.encode()).hexdigest(): bad.append((k, 'trailer'))
p0 = json.load(open(B + '/pass0/cuts.summary.json'))
out = dict(problem='data/lean/n6.problem', problem_fnv='7f22e4c5bf7fbd96', table='data/tab_d2.table',
           table_sha256='9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa', collar='3feffb0278c89d3d',
           rows_source='n6_best.json', rows_sha256='226e6edd9d72aba2e5f2dd0f7cee6180c4c38bd7446bb6ecd687f20398c076a0',
           pass0=p0, roots=N, shards_done=len(shards), unresolved=unres, chunk_check_failures=bad, **S)
out['cpu_hours'] = round((S['cpu_closed'] + S['cpu_unres']) / 3600, 3)
json.dump(out, open(B + '/SUMMARY.json', 'w'), indent=1)
with open(B + '/MANIFESTS.txt', 'w') as f:
    for s in shards:
        p = f'shards/s{s:03d}/manifest.json'; f.write(f'{p} {hashlib.sha256(open(B + "/" + p, "rb").read()).hexdigest()}\n')
print({k: out[k] for k in out if k not in ('pass0',)})
