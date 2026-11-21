# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Independent checker for the interval eta=0.01 N=4 B&B chain (n4_bb_iv.py -> n4_bb_iv_surv.py tail -> tail2).
Pure numpy + mpmath; does NOT import the B&B code (the box-splitting rule is re-implemented here and the chunk
tree is checked to be an exact partition at every split).  Checks:
 1. domain: the float search domain contains the true (real-number) domain; RT matches the run.
 2. main pass: chunks(eta,12) tile the domain (every split is lo < m < hi, children share all other coordinates);
    all 4096 chunk indices done exactly once; every survivor lies inside the chunk it is tagged with.
 3. tail: src is the main checkpoint, nboxes = 8 * #main survivors (3 bisections each), every pre-split child is a
    partition of its parent, all indices done once, every tail survivor lies inside one of the tail input boxes.
 4. tail2: same, with src = tail json; final survivors = 0; no FEASIBLE count in any pass.
Exit code 0 and 'CHAIN OK' iff all checks pass.  usage: python n4_verify_chain.py [dir]   (XCHECK=1 also cross-checks against n4_bb_iv.chunks)"""
import json, os, sys, hashlib
import numpy as np
import mpmath as mp
D = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
ETA = 0.01; TAG = 'eta0.01'
RS = float(np.arctan(np.sqrt(1+np.sqrt(5))))      # float R* exactly as computed in n4_far.py
RT = RS + ETA                                      # exact test radius (a float, treated as an exact real)
fails = []
def check(c, msg):
    print(('ok   ' if c else 'FAIL ') + msg)
    if not c: fails.append(msg)
def J(name): return json.load(open(os.path.join(D, name)))
def sha(name): return hashlib.sha256(open(os.path.join(D, name), 'rb').read()).hexdigest()
W = np.array([1, np.sin(RT), np.sin(RT), 1, 1, np.sin(RT), 1, 1, np.sin(RT)])
def split(b):   # same rule as n4_bb.split with amb=None
    w = (b[:,1]-b[:,0])*W; d = int(np.argmax(w)); m = b[d].mean(); b1, b2 = b.copy(), b.copy(); b1[d,1] = m; b2[d,0] = m
    ok = b[d,0] < m < b[d,1] and np.array_equal(np.delete(b1, d, 0), np.delete(b, d, 0)) and np.array_equal(np.delete(b2, d, 0), np.delete(b, d, 0))
    return b1, b2, ok
def refine(boxes, n):
    allok = True
    for _ in range(n):
        out = []
        for b in boxes:
            b1, b2, ok = split(b); allok &= ok; out += [b1, b2]
        boxes = out
    return boxes, allok
def inside(s, b): s = np.asarray(s); return bool((s[:,0] >= b[:,0]).all() and (s[:,1] <= b[:,1]).all() and (s[:,0] <= s[:,1]).all())
# 1. domain
mp.mp.prec = 200
r = mp.atan(mp.tan(mp.mpf(RT))/mp.sqrt(2)); two_r = 2*r; tam = mp.acos(mp.mpf(-1)/3); pi = mp.pi
lo = float(np.arctan(np.tan(RT)/np.sqrt(2)))*2
dom = np.array([[2*np.arctan(np.tan(RT)/np.sqrt(2)), np.arccos(-1/3)+1e-12], [0, np.pi/2], [0, np.pi/2], [2*np.arctan(np.tan(RT)/np.sqrt(2)), np.pi],
                [0, np.pi], [0, np.pi/2], [2*np.arctan(np.tan(RT)/np.sqrt(2)), np.pi], [0, 2*np.pi], [0, np.pi/2]])
dom[:,0] = np.where(dom[:,0] > 0, dom[:,0]-1e-12, dom[:,0]); dom[:,1] += 1e-12      # = n4_bb_iv.domain
true = [(two_r, tam), (0, pi/2), (0, pi/2), (two_r, pi), (0, pi), (0, pi/2), (two_r, pi), (0, 2*pi), (0, pi/2)]
check(all(mp.mpf(dom[i,0]) <= true[i][0] and mp.mpf(dom[i,1]) >= true[i][1] for i in range(9)), 'domain contains true domain [2r,Tammes]x[0,pi/2]^2x([2r,pi]x[0,pi]x[0,pi/2])x([2r,pi]x[0,2pi]x[0,pi/2])')
check(RT < float(pi/2) and float(two_r) > 0, f'RT = {RT!r} rad = {float(mp.degrees(RT)):.10f} deg (convex squares, 2r = {float(two_r):.6f})')
# 2. main pass
res = J(f'n4_bb_iv_result_{TAG}.json'); ck = J(f'n4_bb_iv_ckpt_{TAG}.json')
check(res['RT'] == RT and res['eta'] == ETA and res['interval'] is True, 'result json: RT/eta/interval match')
C, ok = refine([dom], 12); check(ok and len(C) == 4096, 'main: 12 bisections give 4096 chunks, each split an exact partition')
check(sorted(ck['done']) == list(range(4096)), 'main: chunks 0..4095 each done exactly once')
check(all(inside(s, C[i]) for i, s in ck['survivors']), f"main: all {len(ck['survivors'])} survivors inside their tagged chunk")
check(len(ck['survivors']) == res['survivors'] == 98 and ck['nodes'] == res['nodes'], 'main: survivor count 98 and nodes agree with result json')
print(f"info main: iv_reject (float kill not confirmed in iv; box kept, sound either way) worker max = {ck.get('iv_reject_cum_worker_max')}")
passes = [(f'n4_bb_iv_ckpt_{TAG}.json', [np.array(s[1]) for s in ck['survivors']], ck)]
# 3./4. survivor passes
for name in (f'n4_bb_iv_surv_{TAG}_tail.json', f'n4_bb_iv_surv_{TAG}_tail2.json'):
    st = J(name); src, S, _ = passes[-1]
    check(st['src'] == src, f'{name}: src = {src}')
    boxes, ok = refine(S, 3)          # n4_bb_iv_surv default presplit = 3 (applied per box, same order)
    boxes = [h for b in S for h in refine([b], 3)[0]]
    check(ok and st['nboxes'] == len(boxes) == 8*len(S), f'{name}: nboxes {st["nboxes"]} = 8 x {len(S)} input survivors, splits exact')
    check(sorted(st['done']) == list(range(st['nboxes'])), f'{name}: all {st["nboxes"]} boxes done exactly once')
    check(all(any(inside(s, b) for b in boxes) for s in st['survivors']), f'{name}: all {len(st["survivors"])} survivors inside an input box')
    passes.append((name, [np.array(s) for s in st['survivors']], st))
for name, S, st in passes: check('FEASIBLE' not in st['why'], f'{name}: no FEASIBLE box (nodes={st["nodes"]}, survivors={len(S)})')
check(len(passes[-1][1]) == 0, 'final pass: 0 survivors')
if os.environ.get('XCHECK') == '1':   # optional: compare with the B&B's own chunk generator
    sys.path.insert(0, D); import n4_bb_iv as V
    check(all(np.array_equal(a, b) for a, b in zip(V.chunks(ETA, 12), C)), 'XCHECK: chunks identical to n4_bb_iv.chunks(0.01,12)')
print('sha256:'); [print(' ', sha(n), n) for n, _, _ in passes]
print('CHAIN OK' if not fails else f'CHAIN FAILED ({len(fails)})'); sys.exit(1 if fails else 0)
