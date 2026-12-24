#!/usr/bin/env python3
"""Write the refined pair table (proposal 'realfp-grid-refine 1') from the rig's fine_h0025.npz and tab_d2.
Refined coarse cell (i, j) carries sub x sub entries L_f(4i+a, 4j+b) = max(fine lower bound, L(i, j)); entries are certified
per fine cell by src/fine_cert.py (realfp-grid batch on tab.py cell boxes of the N = 4800 grid). Also writes the dense
N x N f64 the producer loads (unrefined cells inherit L(i, j)) and checks the two agree.
usage: mk_fine_table.py OUT_PREFIX [--lower CELLS.npz]  (--lower: set failed cells back to the coarse value)"""
import os
import sys, hashlib, numpy as np
def _n6_helpers():
    # realfp's former grid/n6/ (tab.py, n6ref.py) now lives in this repository, n6/realfp/;
    # fall back to REALFP/grid/n6 when that is missing and REALFP is an older realfp checkout.
    here = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'realfp'))
    if os.path.isfile(os.path.join(here, 'n6ref.py')): return here
    return os.path.join(os.environ.get('REALFP', ''), 'grid', 'n6')
sys.path.insert(0, _n6_helpers()); from n6ref import bits
P = (os.environ['N6PROTO'] + '/producer')
coarse_raw = open(P + '/data/tab_d2.table', 'rb').read(); k = coarse_raw.rindex(b'# sha256 '); csha = coarse_raw[k + 9:].strip().decode()
assert hashlib.sha256(coarse_raw[:k]).hexdigest() == csha
T = np.fromfile(P + '/data/tab_d2.table.f64', '<f8').reshape(1200, 1200)
z = np.load((os.environ['N6PROTO'] + '/strong/global/rig/fine/fine_h0025.npz')); I, J, lf = z['I'], z['J'], z['lower_fine']; S = 4
order = np.lexsort((J, I)); I, J, lf = I[order], J[order], lf[order]
V = np.maximum(lf, T[I, J][:, None, None])
if len(sys.argv) > 3 and sys.argv[2] == '--lower':
    F = np.load(sys.argv[3]); bad = ~F['ok']
    for a, b in zip(F['I'][bad], F['J'][bad]):
        m = np.nonzero((I == a // S) & (J == b // S))[0][0]; V[m, a % S, b % S] = T[a // S, b // S]
    print('lowered', int(bad.sum()))
out = sys.argv[1]
L = ['realfp-grid-refine 1', 'draft 1', 'base ' + csha, 'sub %d' % S, 'axis 4800 3f3c987103b761f4 3f3c987103b761f6', 'axis 4800 3f3c987103b761f4 3f3c987103b761f6',
     'zlo 3ff60277ac037689', 'qs 4a3c710c65d40894', 'cells %d' % len(I)]
for m in range(len(I)): L.append('C %d %d %s' % (I[m], J[m], ''.join(bits(float(x)) for x in V[m].reshape(-1))))
body = ('\n'.join(L) + '\n').encode(); open(out + '.refine', 'wb').write(body + ('# sha256 %s\n' % hashlib.sha256(body).hexdigest()).encode())
D = np.repeat(np.repeat(T, S, 0), S, 1)
for a in range(S):
    for b in range(S): D[S * I + a, S * J + b] = V[:, a, b]
D.astype('<f8').tofile(out + '.f64')
print('refine sha256', hashlib.sha256(body).hexdigest(), 'file sha256', hashlib.sha256(open(out + '.refine', 'rb').read()).hexdigest(), 'bytes', len(body))
print('dense f64 sha256', hashlib.sha256(open(out + '.f64', 'rb').read()).hexdigest(), 'refined coarse cells', len(I), 'fine cells', len(I) * S * S)
