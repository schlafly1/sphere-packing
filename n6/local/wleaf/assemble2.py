#!/usr/bin/env python3
"""assemble2.py (assemble.py with string bit buffers, for the ~300M-bit tree)
assemble.py - one extended format-5 tree for the whole local domain (problem box, l0 = 0):
  Stage-1 cuts on c_1..c_5 at the Stage-1 bounds (slabs: stage1/sNNNN.hex, wprod --search),
  then local25's 1023 top bisections (explicit or midpoint cuts), then the 1,024 task trees (DIR/tNNNNN.hex).
Every subtree uses only cuts and leaves (no plain splits), so it is independent of the level l.
usage: assemble.py TASKDIR OUT.hex"""
import os
import sys, json, pickle, struct, numpy as np
TASKDIR, OUT = sys.argv[1], sys.argv[2]
DS = 15
def wOf(n): return 0 if n <= 1 else (n - 1).bit_length()
def midF(lo, hi):
    return float(np.float64(lo) * 0.5 + np.float64(hi) * 0.5)
def fbits(x): return struct.unpack('<Q', struct.pack('<d', x))[0]
bits = []
NB = [0]
def put(v, w):
    bits.append(format(v, '0%db' % w)); NB[0] += w
def cut(v, p, lo, hi):
    assert lo < p < hi, (v, p, lo, hi)
    put(0b011111, 6); put(v, wOf(DS))
    if p == midF(lo, hi): put(1, 2)
    else: put(3, 2); put(1, 1); put(fbits(p), 64)
def sub(fn_hex, fn_json):
    n = json.load(open(fn_json))['bits']; h = open(fn_hex).read().strip()
    b = bin(int(h, 16))[2:].zfill(4 * len(h)) if h else ''
    assert len(b) >= n and set(b[n:]) <= {'0'}
    bits.append(b[:n]); NB[0] += n
P = json.load(open('local25w.problem.json'))
box = np.array([[struct.unpack('>d', bytes.fromhex(a))[0], struct.unpack('>d', bytes.fromhex(b))[0]] for a, b in P['box'][:DS]])
top = pickle.load(open(os.environ.get('ARB_TREE', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'local25', 'cert_W2.5_wc2.5')) + '/top.pkl', 'rb'))
slo, shi = top['start']
split_of = {}
for (lo, hi, q, m) in top['top']: split_of[(tuple(lo), tuple(hi))] = (int(q), float(m))
task_of = {(tuple(b[0]), tuple(b[1])): t for t, b in enumerate(top['boxes'])}
def emit_top(lo, hi):
    key = (tuple(lo), tuple(hi))
    if key in task_of:
        t = task_of[key]; sub(f'{TASKDIR}/t{t:05d}.hex', f'{TASKDIR}/t{t:05d}.json'); return
    q, m = split_of[key]
    cut(q, m, lo[q], hi[q])
    l1, h1 = lo.copy(), hi.copy(); h1[q] = m; l2, h2 = lo.copy(), hi.copy(); l2[q] = m
    emit_top(l1, h1); emit_top(l2, h2)
cur = box.copy()
def emit_s1(k):
    if k == 5:
        assert np.array_equal(cur[:, 0], slo) and np.array_equal(cur[:, 1], shi)
        emit_top(np.array(slo), np.array(shi)); return
    q = 3 * k + 2
    cut(q, slo[q], cur[q, 0], cur[q, 1]); sub(f'stage1/s{2*k:04d}.hex', f'stage1/s{2*k:04d}.json'); cur[q, 0] = slo[q]
    cut(q, shi[q], cur[q, 0], cur[q, 1]); hi_save = cur[q, 1]; cur[q, 1] = shi[q]
    emit_s1(k + 1)
    sub(f'stage1/s{2*k+1:04d}.hex', f'stage1/s{2*k+1:04d}.json')
emit_s1(0)
s = ''.join(bits); bits = None; n = len(s); assert n == NB[0]
s += '0' * (-n % 4)
h = format(int(s, 2), 'x').zfill(len(s) // 4); s = None
open(OUT, 'w').write(h + '\n')
print(json.dumps(dict(out=OUT, bits=n, hexchars=len(h))))
