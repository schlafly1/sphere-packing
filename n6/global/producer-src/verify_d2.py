#!/usr/bin/env python3
"""Draft 2 cross-checks against lean's reference code (grid/n6/n6ref.py, tab.py), bit for bit.
  1. cell boxes: cellbox.py's edges and cell_box vs n6ref.cell_box (all 2 x 1201 edges, plus random cells with real L)
  2. index ranges: n6prod's idx_range (C, --selftest-idx) vs n6ref.index_range on random and boundary queries
  3. argMod2: n6prod's wrapper vs lean's argmod2_vectors.txt (3000 vectors)
usage: verify_d2.py TABLE REALFP_CHECKOUT [NQ]"""
import sys, os, struct, math, random, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import cellbox
N = sys.argv[3] if len(sys.argv) > 3 else '200000'
tab, co = sys.argv[1], sys.argv[2]
sys.path.insert(0, os.path.join(co, 'grid', 'n6'))
import n6ref
from n6ref import bits, unbits
HERE = os.path.dirname(os.path.abspath(__file__)); PROD = os.environ.get('N6PROD', os.path.join(HERE, '..', 'clib', 'n6prod'))

dig, ax, zlo, L = cellbox.load(tab)
(n0, hlo0, hhi0), (n1, hlo1, hhi1) = ax
E0, E1 = cellbox.edges(*ax[0]), cellbox.edges(*ax[1])
bad = 0
for i in range(n0):
    b = n6ref.cell_box(i, 0, hlo0, hhi0, hlo1, hhi1, zlo, 0.0)[0]
    if b != (E0[0][i], E0[1][i]): bad += 1
for j in range(n1):
    b = n6ref.cell_box(0, j, hlo0, hhi0, hlo1, hhi1, zlo, 0.0)[1]
    if b != (E1[0][j], E1[1][j]): bad += 1
rnd = random.Random(5)
for _ in range(20000):
    i, j = rnd.randrange(n0), rnd.randrange(n1); Lij = float(L[i, j])
    if n6ref.cell_box(i, j, hlo0, hhi0, hlo1, hhi1, zlo, Lij) != cellbox.cell_box(i, j, E0, E1, zlo, Lij): bad += 1
print('1. cell boxes: %d edges + 20000 random cells compared with n6ref.cell_box, %d mismatches' % (n0 + n1, bad))

# 2. index ranges
h = (hlo0 + hhi0) / 2; Q = []
def rnd_u():
    k = rnd.random()
    if k < 0.3: return rnd.uniform(-1, 8)
    if k < 0.5: return rnd.randrange(-3, 3 * n0) * h * (1 + rnd.choice([0, 1e-16, -1e-16, 1e-12, -1e-12]))
    if k < 0.6: return rnd.choice([0.0, -0.0, 5e-324, -5e-324, 1e300, -1e300, float('inf'), -float('inf'), float('nan'), 2.0 ** 50 * h, 2.0 ** 50 * h * (1 + 1e-15), -2.0 ** 50 * h])
    if k < 0.8: return struct.unpack('>d', struct.pack('>Q', rnd.getrandbits(64)))[0]
    return rnd.gauss(0, 2000 * h)
for _ in range(int(N)):
    a = rnd_u(); w = rnd.choice([0, 1e-18, 1e-9, 1e-3, h, 10 * h, 700 * h, 1199 * h, 1200 * h, 5000 * h, 1e5])
    b = a + w * rnd.random() if rnd.random() < 0.7 else rnd_u()
    if not (b >= a or math.isnan(a) or math.isnan(b)): a, b = b, a
    Q.append((a, b))
with open('/tmp/n6_idxq.txt', 'w') as f:
    for a, b in Q: f.write('%s %s %d %s %s\n' % (bits(a), bits(b), n0, bits(hlo0), bits(hhi0)))
out = subprocess.run([PROD, '--selftest-idx', '/tmp/n6_idxq.txt'], capture_output=True, text=True).stdout.split('\n')
bad = 0; whole = 0
for (a, b), line in zip(Q, out):
    try: ref = n6ref.index_range(a, b, n0, hlo0, hhi0)
    except OverflowError: ref = None      # the reference's float(Fraction) overflows exactly when |q| > 2^50: whole axis
    got = None if line == 'W' else [k % n0 for k in range(int(line.split()[0]), int(line.split()[1]) + 1)]
    whole += ref is None
    if ref != got:
        bad += 1
        if bad < 5: print('MISMATCH', bits(a), bits(b), ref if ref is None else (ref[0], ref[-1], len(ref)), line)
print('2. index ranges: %d queries (%d whole-axis), %d mismatches vs n6ref.index_range' % (len(Q), whole, bad))
os.remove('/tmp/n6_idxq.txt')
# 3. argMod2
o = subprocess.run([PROD, '--selftest-am', os.path.join(co, 'grid', 'n6', 'argmod2_vectors.txt')], capture_output=True, text=True).stdout.strip()
print('3. argMod2 vs lean vectors:', o)
o = subprocess.run([PROD, '--selftest-split', os.path.join(co, 'grid', 'n6', 'split_vectors.txt')], capture_output=True, text=True).stdout.strip()
print('4. sr = 2 split vs lean vectors:', o)
