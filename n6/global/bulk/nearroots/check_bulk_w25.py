#!/usr/bin/env python3
"""Verify bulk-shard trees (rebuilt from the pass-1 chunks, every STEPth closed root + all cap roots) against the 2.5 deg problem with verify_lean."""
import os, sys, glob, subprocess, json, hashlib
B = (os.environ['N6PROTO'] + '/producer/bulk'); P = (os.environ['N6PROTO'] + '/producer'); STEP = int(sys.argv[1]); OFF = int(sys.argv[2]) if len(sys.argv) > 2 else 0
out = B + '/nearroots/check/bulk_w25_step%d_off%d' % (STEP, OFF); os.makedirs(B + '/nearroots/check', exist_ok=True)
files = sorted(glob.glob(B + '/shards/s*/p1_*.chunk')) + sorted(glob.glob(B + '/caproots/chunks/p1_*.chunk'))
n = 0; tested = 0; kept = []
with open(out + '.trees', 'w') as f:
    for fn in files:
        k = int(os.path.basename(fn)[3:9]); cap = 'caproots' in fn
        for line in open(fn):
            if line.startswith('job '):
                if cap or (k % STEP == OFF):
                    _, d, hx = line.split(); f.write(f'open 0 root {k} depth {d} ok 1 hex {hx.strip()}\n'); tested += 1
                break
print('trees written', tested, flush=True)
for prob, tag in ((P + '/data/near25/n6_w25.problem', 'w25'),):
    r = subprocess.run([P + '/clib/verify_lean', prob, P + '/data/tab_d2.table', out + '.trees', B + '/roots/cuts.open.f64'], capture_output=True, text=True)
    print(tag, [l for l in r.stdout.splitlines() if l.startswith('lean') or l.startswith('FAIL')][:20], flush=True)
open(out + '.sha', 'w').write(hashlib.sha256(open(out + '.trees', 'rb').read()).hexdigest())
