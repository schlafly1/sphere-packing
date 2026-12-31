#!/usr/bin/env python3
# Generate N6/Psatz/Data.lean: kc tables, K0, d, object parameters for the b5 certificate.
import pickle, json, itertools, sys, os
import numpy as np
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 50
# Input directory with frames.pkl (produced by n6/local/local25/frames.py); override with N6_LOCAL25.
L25 = os.environ.get('N6_LOCAL25', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n6', 'local', 'local25')) + '/'
F = pickle.load(open(L25 + 'frames.pkl', 'rb'))
def mpf(s):
    t = s.split('+/-')[0].strip('[] ')
    return mp.mpf(t) if t else mp.mpf(0)
V0 = [[mpf(x) for x in v] for v in F['V0']]; N0 = [[mpf(x) for x in v] for v in F['N0']]
RD3 = [[[mpf(x) for x in r] for r in R] for R in F['RD3']]
inc = F['inc']; NM, NV = 18, 15
Lg = [[[0,0,0],[0,0,-1],[0,1,0]], [[0,0,1],[0,0,0],[-1,0,0]], [[0,-1,0],[1,0,0],[0,0,0]]]
def mv(M, v): return [sum(M[i][k] * v[k] for k in range(3)) for i in range(3)]
def dot(a, b): return sum(a[i] * b[i] for i in range(3))
def Lw(c, v):   # Lx^c0 Ly^c1 Lz^c2 v
    for q in (2, 1, 0):
        for _ in range(c[q]): v = mv(Lg[q], v)
    return v
def kc(m, cj, ci):
    i, p, j, a = inc[m]
    return -dot(mv(RD3[j], Lw(cj, N0[a])), mv(RD3[i], Lw(ci, V0[p])))
U = [(s, q) for s in range(2) for q in range(3)]
def cnt(t, b): return [sum(1 for u in t if u == (b, q)) for q in range(3)]
def kcw(m, t): return kc(m, cnt(t, 0), cnt(t, 1))
S13 = mp.mpf(10) ** 13; MARG = 50000   # +-5e-9
def enc(v):
    n = int(mp.floor(v * S13)); return (n - MARG, n + 1 + MARG)
kc1 = [[enc(kcw(m, (u,))) for u in U] for m in range(NM)]
kc2 = [[enc(kcw(m, (u, u2))) for u in U for u2 in U] for m in range(NM)]
kc3 = [[enc(kcw(m, (u, u2, u3))) for u in U for u2 in U for u3 in U] for m in range(NM)]
# float data for planning
def sel(m, u):
    i, p, j, a = inc[m]; k = j if u[0] == 0 else i
    return None if k == 0 else 3 * (k - 1) + u[1]
J1 = np.zeros((NM, NV)); H = np.zeros((NM, NV, NV)); C = np.zeros((NM, NV, NV, NV))
for m in range(NM):
    for ui, u in enumerate(U):
        r = sel(m, u)
        if r is None: continue
        J1[m, r] += float(kcw(m, (u,)))
        for u2 in U:
            r2 = sel(m, u2)
            if r2 is None: continue
            H[m, r, r2] += float(kcw(m, (u, u2)))
            for u3 in U:
                r3 = sel(m, u3)
                if r3 is None: continue
                C[m, r, r2, r3] += float(kcw(m, (u, u2, u3)))
Jf = np.array([[float(mpf(x)) for x in r] for r in F['J']]); Hf = np.array([[[float(mpf(x)) for x in r] for r in Hm] for Hm in F['H']])
Cf = np.zeros((NM, NV, NV, NV))
for m in range(NM):
    for k, v in F['C'][m].items(): Cf[m][k] = float(mpf(v))
print('check J1=-J', np.abs(J1 + Jf).max(), 'H', np.abs(H - Hf).max(), 'C', np.abs(C - Cf).max())
P = json.load(open(L25 + 'psatz_g0.1.json'))
lam = np.array([float(mpf(x)) for x in P['lam']])
Z = np.load(L25 + 'psatz_mult_g0.1.npz')
K0Z = np.round(Z['K0'] * 1e6).astype(int); K0 = K0Z / 1e6
dZ = np.round(Z['d'] * 1e6).astype(int); d = dZ / 1e6
nd = d @ d; dh = d / np.sqrt(nd); Pp = np.eye(NV) - np.outer(dh, dh)
wQ = Fr(4363324, 10 ** 8); w = float(wQ)
Q = -np.einsum('mr,ms->rs', K0, J1) - 0.5 * np.einsum('m,mrs->rs', lam, H); Qs = 0.5 * (Q + Q.T)
Cj = []
for j in range(NV):
    M = 0.5 * np.einsum('m,mrs->rs', K0[:, j], H) + np.einsum('m,mrs->rs', lam, C[:, :, :, j]) / 6
    Cj.append(0.5 * (M + M.T))
kw = np.abs(K0).sum(1) * w
lam_lo = lam - 1.01e-6; lam_hi = lam + 1.01e-6
print('min lam_lo - kw', (lam_lo - kw).min())
nNV = float(mp.sqrt(dot(N0[0], N0[0])) * mp.sqrt(dot(V0[0], V0[0])))
c4 = nNV * 1.0000001 / 24
def parts(T):
    cdd = dh @ T @ dh; v = np.linalg.norm(Pp @ T @ dh)
    nu = np.max(np.abs(np.linalg.eigvalsh(Pp @ T @ Pp))); return abs(cdd), v, nu
objsC = [parts(Cj[j]) for j in range(NV)]
objsS = [[parts(0.5 * (C[m, :, :, j] + C[m, :, :, j].T)) for j in range(NV)] for m in range(NM)]
L1dh = [sum(abs(dh @ np.eye(NV)[sel(m, u)]) for u in U if sel(m, u) is not None) for m in range(NM)]
qdd = dh @ Qs @ dh; vde = np.linalg.norm(Pp @ Qs @ dh)
muQ = np.linalg.eigvalsh(Pp @ Qs @ Pp + np.outer(dh, dh)).min()
nsel = [sum(1 for u in U if sel(m, u) is not None) for m in range(NM)]
om_rem = [(lam_hi[m] + kw[m]) * c4 * (w * sum(1 for u in U if sel(m, u) is not None)) ** 2 for m in range(NM)]
A = qdd - sum(w * o[0] for o in objsC) - sum(kw[m] * w / 6 * objsS[m][j][0] for m in range(NM) for j in range(NV)) - sum(om_rem[m] * L1dh[m] ** 2 for m in range(NM))
Bx = sum(w * o[1] for o in objsC) + sum(kw[m] * w / 6 * objsS[m][j][1] for m in range(NM) for j in range(NV)) + sum(om_rem[m] * L1dh[m] * np.sqrt(nsel[m]) for m in range(NM))
Cc = muQ - sum(w * o[2] for o in objsC) - sum(kw[m] * w / 6 * objsS[m][j][2] for m in range(NM) for j in range(NV)) - sum(om_rem[m] * nsel[m] for m in range(NM))
rho = np.sqrt(A / Cc)
print('A', A, 'B', Bx + vde, 'C', Cc, 'det', A * Cc - (Bx + vde) ** 2, 'rho', rho)
SL = 1e-4
def gk(o):
    cdd, v, nu = o
    if cdd == 0 and v == 0 and nu == 0: return Fr(1, 10 ** 9), Fr(0)
    a = (cdd + v * rho) * (1 + SL) + 1e-12; g = (nu + v / rho) * (1 + SL) + 1e-12
    G = Fr(int(np.ceil(g * 1e15)), 10 ** 15); kh = Fr(int(np.ceil((a - g) / nd * 1e15)), 10 ** 15)  # B = G I + kh d d^T
    return G, kh
pC = [gk(o) for o in objsC]
pS = [[gk(objsS[m][j]) for j in range(NV)] for m in range(NM)]
tm = [Fr(int(round(np.sqrt(nsel[m]) * rho / L1dh[m] * 1e6)), 10 ** 6) for m in range(NM)]
# Lean-style aggregate
dF = [Fr(int(x), 10 ** 6) for x in dZ]; ndF = sum(x * x for x in dF)
Gam = 0.0; Kk = 0.0
for j in range(NV): Gam += w * float(pC[j][0]); Kk += w * float(pC[j][1])
for m in range(NM):
    for j in range(NV): Gam += kw[m] * w / 6 * float(pS[m][j][0]); Kk += kw[m] * w / 6 * float(pS[m][j][1])
for m in range(NM):
    t = tm[m]; L1du = sum(abs(dF[sel(m, u)]) for u in U if sel(m, u) is not None)
    al = (1 + 1 / t) * nsel[m]; be = (1 + t) * L1du ** 2 / ndF ** 2 - al / ndF
    Gam += om_rem[m] * float(al); Kk += om_rem[m] * float(be)
Mf = Qs - Gam * np.eye(NV) - Kk * np.outer(d, d)
print('Gam', Gam, 'K', Kk, 'min eig M', np.linalg.eigvalsh(Mf).min())
for j in range(NV):
    G, kh = pC[j]; B = float(G) * np.eye(NV) + float(kh) * np.outer(d, d)
    e1 = np.linalg.eigvalsh(B - Cj[j]).min(); e2 = np.linalg.eigvalsh(B + Cj[j]).min()
    if min(e1, e2) < 1e-7: print('weak C obj', j, e1, e2)
mins = min(min(np.linalg.eigvalsh(float(pS[m][j][0]) * np.eye(NV) + float(pS[m][j][1]) * np.outer(d, d) - s * 0.5 * (C[m, :, :, j] + C[m, :, :, j].T)).min() for s in (1, -1)) for m in range(NM) for j in range(NV))
print('min slice eig', mins)
if '--write' in sys.argv:
    def S(xs): return '"' + ' '.join(str(int(x)) for x in xs) + '"'
    flat = lambda tab: [v for row in tab for t in row for v in t]
    out = []
    out.append('/-\nCopyright (c) 2026 Roger Schlafly. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/')
    out.append('/- Generated by scripts/b5gen.py: b5 certificate data, as strings of integers (parsed by\nN6.Psatz.Cert). Word coefficient enclosures (lo, hi) are numerators over 10^13, flattened by\n(m, word); K0 (18 × 15) and d (15) are numerators over 10^6; object parameters (γ, k) of\nB = γ I + k d dᵀ are numerators over 10^15; the remainder splits t_m are numerators over 10^6. -/')
    out.append('namespace N6.Psatz\n')
    out.append('def kc1Str : String := ' + S(flat(kc1)))
    out.append('def kc2Str : String := ' + S(flat(kc2)))
    out.append('def kc3Str : String := ' + S(flat(kc3)))
    out.append('def K0Str : String := ' + S([x for row in K0Z for x in row]))
    out.append('def dStr : String := ' + S(dZ))
    def num15(x):
        assert (x * 10 ** 15).denominator == 1; return int(x * 10 ** 15)
    out.append('def objCStr : String := ' + S([num15(v) for G, k in pC for v in (G, k)]))
    out.append('def objSStr : String := ' + S([num15(v) for row in pS for G, k in row for v in (G, k)]))
    out.append('def remTStr : String := ' + S([int(t * 10 ** 6) for t in tm]))
    out.append('\nend N6.Psatz\n')
    open(os.environ.get('N6_PSATZ_OUT', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'N6', 'Psatz', 'Data.lean')), 'w').write('\n\n'.join(out))
    print('wrote Data.lean')
