#!/usr/bin/env python3
"""frames.py - exact (ball) data of the reference antiprism at theta*, from exact.py's Krawczyk enclosure.

Builds, in arb (prec 320):
  V0[p]  unit vertices of the reference triangle of angle theta* (center e_z, vertex 0 at azimuth 0),
  N0[a] = V0[a] x V0[a+1]  (unnormalized inward edge normals, |N0[a]| = sin(side) =: sin_a),
  R_D3[k], k = 0..5  (R0 = Ry(t*) Rz(phi*), C2 = 2 u u^T - I with u ~ (n_y, -n_x, 0), n = R0 N0[2];
                      this is n6_local.py's Rz(gamma) diag(1,-1,-1), written algebraically),
  the 18 active incidences m = (i, p, j, a): vertex p of T_i on edge (a, a+1) of T_j,
  g_m(0) enclosures, edge coordinates (alpha, beta),
  J, H, C: 1st/2nd/3rd derivative tensors at x = 0 of g_m(x) = -(E_j(x_j) N0[a])^T Q_ji (E_i(x_i) V0[p]),
           Q_ji = R_D3[j]^T R_D3[i], E_k(a,b,c) = Rx(a) Ry(b) Rz(c), x_0 = 0 (T_0 fixed).
Saves frames.pkl (arb as strings) and frames_f64.npz (mid/rad float64, radius rounded outward)."""
import sys, json, pickle, itertools
sys.dont_write_bytecode = True
from flint import arb, arb_mat, ctx
ctx.prec = 320
import numpy as np

E = json.load(open('exact.json'))
TH, T, PH = arb(E['theta']), arb(E['t']), arb(E['phi'])
U = 2.0 ** -53

def am(rows): return arb_mat(rows)
def Rz(a): c, s = a.cos(), a.sin(); return am([[c, -s, 0], [s, c, 0], [0, 0, 1]])
def Ry(a): c, s = a.cos(), a.sin(); return am([[c, 0, s], [0, 1, 0], [-s, 0, c]])
def col(v): return am([[x] for x in v])
def vec(M): return [M[i, 0] for i in range(M.nrows())]
def cross(a, b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]

c = TH.cos(); ca = c / (1 - c); sr = ((1 - ca) * 2 / arb(3)).sqrt(); cr = (1 - sr * sr).sqrt()
s3 = arb(3).sqrt(); h = arb(1) / 2
V0 = [[sr, arb(0), cr], [-h * sr, s3 / 2 * sr, cr], [-h * sr, -s3 / 2 * sr, cr]]   # azimuths 0, 120, 240 (exact cos/sin)
N0 = [cross(V0[a], V0[(a + 1) % 3]) for a in range(3)]
sin_a = dot(N0[0], N0[0]).sqrt()
R0 = Ry(T) * Rz(PH)
n = vec(R0 * col(N0[2])); rho = (n[0] * n[0] + n[1] * n[1]).sqrt(); u = [n[1] / rho, -n[0] / rho, arb(0)]
C2 = am([[2 * u[i] * u[j] - (1 if i == j else 0) for j in range(3)] for i in range(3)])
R120 = am([[-h, -s3 / 2, 0], [s3 / 2, -h, 0], [0, 0, 1]]); R240 = R120 * R120
RD3 = [R0, R120 * R0, R240 * R0, C2 * R0, R120 * C2 * R0, R240 * C2 * R0]
TS = [[vec(R * col(v)) for v in V0] for R in RD3]

# incidences: find with mids, then certify with balls
inc = []
for i in range(6):
    for j in range(6):
        if i == j: continue
        for p in range(3):
            for a in range(3):
                b = (a + 1) % 3
                g = -dot(cross(TS[j][a], TS[j][b]), TS[i][p])
                if abs(float(g.mid())) < 1e-30:
                    vp, va, vb = TS[i][p], TS[j][a], TS[j][b]
                    cab = dot(va, vb); den = 1 - cab * cab
                    al = (dot(vp, va) - cab * dot(vp, vb)) / den; be = (dot(vp, vb) - cab * dot(vp, va)) / den
                    inc.append(dict(i=i, p=p, j=j, a=a, g0=g, alpha=al, beta=be))
on_circle = len(inc)
inc = [m for m in inc if m['alpha'] > 0 and m['beta'] > 0]
assert len(inc) == 18, len(inc)

L = [am([[0, 0, 0], [0, 0, -1], [0, 1, 0]]), am([[0, 0, 1], [0, 0, 0], [-1, 0, 0]]), am([[0, -1, 0], [1, 0, 0], [0, 0, 0]])]
def dE(idx):
    M = am([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    for q in sorted(idx): M = M * L[q]
    return M
NV = 15
J = [[arb(0)] * NV for _ in range(18)]
H = [[[arb(0)] * NV for _ in range(NV)] for _ in range(18)]
C = [dict() for _ in range(18)]      # sparse: (q,r,s) -> arb, full symmetric tensor
act = []
for m, I in enumerate(inc):
    i, p, j, a = I['i'], I['p'], I['j'], I['a']
    Q = RD3[j].transpose() * RD3[i]
    uu, vv = col(N0[a]), col(V0[p])
    blocks = []
    if i > 0: blocks.append(('i', 3 * (i - 1)))
    if j > 0: blocks.append(('j', 3 * (j - 1)))
    act.append(sorted(sum([[b + q for q in range(3)] for _, b in blocks], [])))
    # g(x) = -(A(x_j))^T Q B(x_i), A = E_j u, B = E_i v.  Derivative multi-index split into j-part and i-part.
    def term(jidx, iidx):
        A = dE(jidx) * uu; B = dE(iidx) * vv
        return -(A.transpose() * Q * B)[0, 0]
    vars_ = [(blk, b + q, q) for blk, b in blocks for q in range(3)]
    for order in (1, 2, 3):
        for combo in itertools.product(range(len(vars_)), repeat=order):
            jidx = [vars_[k][2] for k in combo if vars_[k][0] == 'j']
            iidx = [vars_[k][2] for k in combo if vars_[k][0] == 'i']
            val = term(jidx, iidx)
            gl = tuple(vars_[k][1] for k in combo)
            if order == 1: J[m][gl[0]] = -val          # convention: g = -J x + ...
            elif order == 2: H[m][gl[0]][gl[1]] = val
            else: C[m][gl] = val

def f64(x):
    mid = float(x.mid()); r = float(x.rad()) * (1 + 4 * U) + 2 * U * abs(mid) + 5e-324
    return mid, r
def arr(X):
    a = np.array(X, dtype=object); flat = [f64(v) for v in a.ravel()]
    return np.array([f[0] for f in flat]).reshape(a.shape), np.array([f[1] for f in flat]).reshape(a.shape)
Cfull = [[[[C[m].get((q, r, s), arb(0)) for s in range(NV)] for r in range(NV)] for q in range(NV)] for m in range(18)]
out = dict(V0=arr(V0), N0=arr(N0), RD3=arr([[[R[x, y] for y in range(3)] for x in range(3)] for R in RD3]),
           J=arr(J), H=arr(H), C=arr(Cfull), sin_a=arr([sin_a]), g0=arr([I['g0'] for I in inc]),
           alpha=arr([I['alpha'] for I in inc]), beta=arr([I['beta'] for I in inc]))
np.savez('frames_f64.npz', inc=np.array([[I['i'], I['p'], I['j'], I['a']] for I in inc]),
         **{k + '_m': v[0] for k, v in out.items()}, **{k + '_r': v[1] for k, v in out.items()})
S = lambda x: x.str(100, radius=True)
pickle.dump(dict(V0=[[S(x) for x in v] for v in V0], N0=[[S(x) for x in v] for v in N0], sin_a=S(sin_a),
                 RD3=[[[S(R[x, y]) for y in range(3)] for x in range(3)] for R in RD3],
                 inc=[(I['i'], I['p'], I['j'], I['a']) for I in inc], act=act,
                 J=[[S(x) for x in r] for r in J], H=[[[S(x) for x in r] for r in Hm] for Hm in H],
                 C=[{k: S(v) for k, v in Cm.items()} for Cm in C]), open('frames.pkl', 'wb'))
g0max = max(abs(I['g0']).upper() for I in inc)
print('incidences on edge great circles:', on_circle, ' interior (alpha,beta>0):', len(inc))
print('max |g_m(0)| upper bound:', arb(g0max).str(5))
print('min alpha, beta lower:', float(min(min(I['alpha'].lower(), I['beta'].lower()) for I in inc)))
print('sin_a =', sin_a.str(20))
print('active:', act[:3])
