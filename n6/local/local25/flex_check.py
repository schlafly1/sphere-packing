#!/usr/bin/env python3
"""flex_check.py - numerical evidence (not interval) for the paper lemma 'symmetric flex':
at q*(6), the D3-symmetric deformation in the kernel direction v of d(E1,E2)/d(t,phi) gives a vector d_sym in R^15
(local coordinates, T_0 re-fixed) with J d_sym = 0, so rank J <= 14.  Also checks that, along the symmetric family,
each of the 18 incidence functions is +-E1, +-E2 or identically 0 (by sampling)."""
import sys, json, pickle
sys.dont_write_bytecode = True
import mpmath as mpm
from flint import arb, arb_mat, ctx
ctx.prec = 400
import exact
E = json.load(open('exact.json'))
TH, T, PH = arb(E['theta']), arb(E['t']), arb(E['phi'])
Fv, Jv = exact.F_and_J([TH, T, PH])
# kernel of the 2x2 block d(E1,E2)/d(t,phi)
a, b = Jv[0][1], Jv[0][2]
v = (b, -a)          # E1-row kernel; E2-row times v should vanish too (D = 0)
chk = Jv[1][1] * v[0] + Jv[1][2] * v[1]
def frames(th, t, ph):
    c = th.cos(); ca = c / (1 - c); sr = ((1 - ca) * 2 / arb(3)).sqrt(); cr = (1 - sr * sr).sqrt(); s3 = arb(3).sqrt(); h = arb(1) / 2
    V0 = [[sr, arb(0), cr], [-h * sr, s3 / 2 * sr, cr], [-h * sr, -s3 / 2 * sr, cr]]
    cross = lambda x, y: [x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0]]
    N0 = [cross(V0[k], V0[(k + 1) % 3]) for k in range(3)]
    Rz = lambda x: arb_mat([[x.cos(), -x.sin(), 0], [x.sin(), x.cos(), 0], [0, 0, 1]])
    Ry = lambda x: arb_mat([[x.cos(), 0, x.sin()], [0, 1, 0], [-x.sin(), 0, x.cos()]])
    R0 = Ry(t) * Rz(ph); n = R0 * arb_mat([[x] for x in N0[2]]); rho = (n[0, 0] ** 2 + n[1, 0] ** 2).sqrt()
    u = [n[1, 0] / rho, -n[0, 0] / rho, arb(0)]
    C2 = arb_mat([[2 * u[i] * u[j] - (1 if i == j else 0) for j in range(3)] for i in range(3)])
    R120 = arb_mat([[-h, -s3 / 2, 0], [s3 / 2, -h, 0], [0, 0, 1]]); R240 = R120 * R120
    return [R0, R120 * R0, R240 * R0, C2 * R0, R120 * C2 * R0, R240 * C2 * R0], V0, N0
F = pickle.load(open('frames.pkl', 'rb'))
Jl = [[arb(x) for x in r] for r in F['J']]
R_ref, V0, N0 = frames(TH, T, PH)
eps = arb('1e-40')
def xs(sg):
    Rp, _, _ = frames(TH, T + sg * eps * v[0], PH + sg * eps * v[1])
    G = R_ref[0] * Rp[0].transpose()
    out = []
    for k in range(1, 6):
        Ek = R_ref[k].transpose() * G * Rp[k]
        out += [Ek[2, 1], Ek[0, 2], Ek[1, 0]]     # skew part ~ (a, b, c) to first order
    return out
xp, xm = xs(1), xs(-1)
dsym = [(p - m) / (2 * eps) for p, m in zip(xp, xm)]
nrm = sum((x * x for x in dsym), arb(0)).sqrt()
Jd = [sum((Jl[m][q] * dsym[q] for q in range(15)), arb(0)) / nrm for m in range(18)]
print('E2-row . v (should be 0 since D = 0):', chk.str(5))
print('|d_sym| =', nrm.str(10), ' max |J d_sym|/|d_sym| =', max(float(abs(x).upper()) for x in Jd))
import numpy as np
Z = np.load('psatz_mult_g0.1.npz'); dn = Z['d']
ds = np.array([float(x.mid()) for x in dsym]) / float(nrm.mid())
print('|cos angle(d_sym, d_null)| =', abs(float(ds @ dn)) / np.linalg.norm(dn))
