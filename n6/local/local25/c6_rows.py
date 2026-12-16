#!/usr/bin/env python3
"""c6_rows.py - rigorous (arb) version of answers/test_rows_exact.py (obligation C6): every binary64 family row center
of problem5.txt is within a certified geodesic distance of the matching EXACT labeled copy of q*(6) (from exact.json's
Krawczyk enclosure).  Also computes the binary64 collar constants c_W = RU(cos(W - 1e-9 - eps)), eps = 1e-9."""
import os
import sys, json, itertools, struct
sys.dont_write_bytecode = True
import numpy as np
from flint import arb, arb_mat, ctx
ctx.prec = 200
import pickle
F = pickle.load(open('frames.pkl', 'rb'))
A = lambda s: arb(s)
V0 = [[A(x) for x in v] for v in F['V0']]
RD3 = [arb_mat([[A(x) for x in r] for r in R]) for R in F['RD3']]
def col(v): return arb_mat([[x] for x in v])
def vec(M): return [M[i, 0] for i in range(3)]
def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def cross(a, b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def nrm(a): s = dot(a, a).sqrt(); return [x / s for x in a]
TS = [[vec(R * col(v)) for v in V0] for R in RD3]
C = [vec(R * col([arb(0), arb(0), arb(1)])) for R in RD3]
EX = []
for a in range(6):
    for refl in (False, True):
        for m in range(3):
            z = C[a]; v = TS[a][m]; x = nrm([v[i] - dot(v, z) * z[i] for i in range(3)]); y = cross(z, x)
            Rm = arb_mat([x, y, z])
            if refl: Rm = arb_mat([[1, 0, 0], [0, -1, 0], [0, 0, 1]]) * Rm
            cen = {k: vec(Rm * col(C[k])) for k in range(6) if k != a}
            rest = [k for k in range(6) if k != a]
            for perm in itertools.permutations(rest): EX.append([cen[k] for k in perm])
def b2f(h): return struct.unpack('>d', bytes.fromhex(h))[0]
L = open(os.environ['N6PROTO'] + '/producer/data/problem5.txt').read().split('\n'); e = L.index('end')
FR = np.array([[b2f(h) for h in line.split()[0::2]] for line in L[e - 4320:e]])
UF = np.stack([np.sin(FR[:, 0::2]) * np.cos(FR[:, 1::2]), np.sin(FR[:, 0::2]) * np.sin(FR[:, 1::2]), np.cos(FR[:, 0::2])], -1)
UE = np.array([[[float(c.mid()) for c in cc] for cc in row] for row in EX])
best = np.empty(len(UF), int)
for s in range(0, len(UF), 240):
    D = np.einsum('rkx,ekx->rek', UF[s:s+240], UE); best[s:s+240] = (1 - D).max(2).argmin(1)
worst = arb(0)
for r in range(len(FR)):
    for k in range(5):
        t, p = arb(float(FR[r, 2*k])), arb(float(FR[r, 2*k+1]))
        u = [t.sin() * p.cos(), t.sin() * p.sin(), t.cos()]
        w = EX[best[r]][k]; cr_ = cross(u, w)
        d = arb.atan2(dot(cr_, cr_).sqrt(), dot(u, w))
        worst = worst.max(d)
# collar constants (round up: the fam leaf proves cos(dist) >= c_W, and c_W >= cos(W_eff) gives dist <= W_eff)
def RU(x):
    lo = float(x.upper()); v = lo
    while arb(v) < x.upper(): v = float(np.nextafter(v, np.inf))
    return v
out = dict(rows=len(FR), distinct_exact_rows_hit=int(len(set(best.tolist()))),
           max_row_to_exact_geodesic_rad_upper=float(worst.upper()), eps=1e-9)
for Wd in (2.0, 2.5):
    Weff = arb(Wd) * arb.pi() / 180 - arb('2e-9')
    c = Weff.cos()
    v_ru = float(np.nextafter(float(c.mid()), np.inf))
    while not arb(v_ru) >= c: v_ru = float(np.nextafter(v_ru, np.inf))
    v_rn = float(c.mid())
    out[f'cW_{Wd}'] = dict(cos_Weff=c.str(25), RU_bits=struct.pack('>d', v_ru).hex(), RN_bits=struct.pack('>d', v_rn).hex())
print(json.dumps(out, indent=1)); json.dump(out, open('c6_rows.json', 'w'), indent=1)
