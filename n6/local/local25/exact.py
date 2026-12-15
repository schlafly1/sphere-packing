#!/usr/bin/env python3
"""exact.py - rigorous (ball arithmetic, python-flint arb) enclosure of the N=6 D3 antiprism q*(6).

Defining system (same as n6_local.py section 1): unknowns z = (theta, t, phi),
  E1(z) = 0, E2(z) = 0, D(z) = det d(E1,E2)/d(t,phi) = 0.
Krawczyk's test on a small box proves existence and uniqueness of a root in it.  Derivatives up to order 2 of E1, E2
are computed exactly by forward-mode automatic differentiation in ball arithmetic (no finite differences).
Outputs exact.json (enclosures as decimal strings) and exact_frames.npz (mid/rad float64 enclosures, outward)."""
import sys, json, time
sys.dont_write_bytecode = True
from flint import arb, arb_mat, ctx
import mpmath
ctx.prec = 320

class AD:
    """value, gradient (3), Hessian (3x3) over arb."""
    __slots__ = ('v', 'g', 'h')
    def __init__(s, v, g=None, h=None):
        s.v = v if isinstance(v, arb) else arb(v)
        s.g = g if g is not None else [arb(0)] * 3
        s.h = h if h is not None else [[arb(0)] * 3 for _ in range(3)]
    @staticmethod
    def var(v, k):
        g = [arb(0)] * 3; g[k] = arb(1); return AD(v, g)
    def __add__(s, o):
        o = o if isinstance(o, AD) else AD(o)
        return AD(s.v + o.v, [a + b for a, b in zip(s.g, o.g)], [[s.h[i][j] + o.h[i][j] for j in range(3)] for i in range(3)])
    __radd__ = __add__
    def __neg__(s): return AD(-s.v, [-a for a in s.g], [[-x for x in r] for r in s.h])
    def __sub__(s, o): return s + (-(o if isinstance(o, AD) else AD(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        o = o if isinstance(o, AD) else AD(o)
        return AD(s.v * o.v, [s.v * b + o.v * a for a, b in zip(s.g, o.g)],
                  [[s.v * o.h[i][j] + o.v * s.h[i][j] + s.g[i] * o.g[j] + s.g[j] * o.g[i] for j in range(3)] for i in range(3)])
    __rmul__ = __mul__
    def unary(s, f0, f1, f2):
        return AD(f0, [f1 * a for a in s.g], [[f1 * s.h[i][j] + f2 * s.g[i] * s.g[j] for j in range(3)] for i in range(3)])
    def inv(s):
        iv = 1 / s.v; return s.unary(iv, -iv * iv, 2 * iv * iv * iv)
    def __truediv__(s, o):
        o = o if isinstance(o, AD) else AD(o)
        return s * o.inv()
    def sqrt(s):
        r = s.v.sqrt(); return s.unary(r, 1 / (2 * r), -1 / (4 * r * s.v))
    def sin(s):
        sn, cs = s.v.sin(), s.v.cos(); return s.unary(sn, cs, -sn)
    def cos(s):
        sn, cs = s.v.sin(), s.v.cos(); return s.unary(cs, -sn, -cs)

def E12(th, t, phi):
    """E1, E2 of n6_local.py (same formulas), generic over AD/arb."""
    c = th.cos(); ca = c / (1 - c); sr = ((1 - ca) * arb(2) / 3).sqrt(); cr = (1 - sr * sr).sqrt()
    s3 = arb(3).sqrt(); h = arb(1) / 2
    V0 = [[sr, 0 * sr, cr], [-h * sr, s3 / 2 * sr, cr], [-h * sr, -s3 / 2 * sr, cr]]
    ct, st = t.cos(), t.sin(); cp, sp = phi.cos(), phi.sin()
    T0 = []
    for v in V0:
        x1 = cp * v[0] - sp * v[1]; y1 = sp * v[0] + cp * v[1]; z1 = v[2]
        T0.append([ct * x1 + st * z1, y1, -st * x1 + ct * z1])
    cross = lambda a, b: [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
    dot = lambda a, b: a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
    T2_1 = [-h * T0[1][0] + s3 / 2 * T0[1][1], -s3 / 2 * T0[1][0] - h * T0[1][1], T0[1][2]]
    e1 = dot(cross(T0[1], T0[2]), T2_1)
    n0_2 = cross(T0[2], T0[0]); n0_0 = cross(T0[0], T0[1])
    cg = -n0_2[1]; sg = n0_2[0]; cg_60 = cg * h - sg * s3 / 2; sg_60 = sg * h + cg * s3 / 2
    e2 = n0_0[0] * cg_60 + n0_0[1] * sg_60
    return e1, e2

def F_and_J(z):
    """F = (E1, E2, D) and its Jacobian, evaluated on balls z (list of 3 arb)."""
    X = [AD.var(z[k], k) for k in range(3)]
    e1, e2 = E12(*X)
    # D = E1_t E2_phi - E1_phi E2_t  (indices: 0 theta, 1 t, 2 phi)
    D = e1.g[1] * e2.g[2] - e1.g[2] * e2.g[1]
    dD = [e1.h[1][k] * e2.g[2] + e1.g[1] * e2.h[2][k] - e1.h[2][k] * e2.g[1] - e1.g[2] * e2.h[1][k] for k in range(3)]
    return [e1.v, e2.v, D], [e1.g, e2.g, dD]

def krawczyk(m_mp, rad):
    m = [arb(mpmath.nstr(x, 110, strip_zeros=False)) for x in m_mp]       # exact point (decimal -> nearest binary at prec)
    m = [arb(x.mid()) for x in m]
    Fm, Jm = F_and_J(m)
    Jmid = arb_mat([[x.mid() for x in row] for row in Jm])
    Y = Jmid.inv(); Y = arb_mat([[Y[i, j].mid() for j in range(3)] for i in range(3)])
    X = [arb(x.mid(), rad) for x in m]
    _, JX = F_and_J(X)
    JXm = arb_mat(JX); Fv = arb_mat([[f] for f in Fm])
    I = arb_mat([[1 if i == j else 0 for j in range(3)] for i in range(3)])
    dX = arb_mat([[X[k] - m[k]] for k in range(3)])
    K = arb_mat([[x] for x in m]) - Y * Fv + (I - Y * JXm) * dX
    inside = all(X[k].contains_interior(K[k, 0]) for k in range(3))
    return inside, [K[k, 0] for k in range(3)], X

if __name__ == '__main__':
    t0 = time.time()
    # approximate root (mpmath, as n6_local.py but with the AD Jacobian replaced by Newton on arb-mid values)
    mpmath.mp.dps = 110
    def Fmp(th, t, phi):
        z = [arb(mpmath.nstr(v, 110)) for v in (th, t, phi)]
        Fv, _ = F_and_J(z); return [mpmath.mpf(x.mid().str(105, radius=False)) for x in Fv]
    z = [mpmath.radians(mpmath.mpf('96.000227945755203111')), mpmath.radians(mpmath.mpf('58.892231')), mpmath.radians(mpmath.mpf('26.02669163'))]
    for it in range(40):        # Newton with the exact AD Jacobian
        zz = [arb(mpmath.nstr(v, 110)) for v in z]
        Fv, Jv = F_and_J(zz)
        Jm = arb_mat([[x.mid() for x in r] for r in Jv]); Fm = arb_mat([[x.mid()] for x in Fv])
        dz = Jm.solve(Fm)
        z = [z[k] - mpmath.mpf(dz[k, 0].mid().str(105, radius=False)) for k in range(3)]
        if max(abs(mpmath.mpf(dz[k, 0].mid().str(30, radius=False))) for k in range(3)) < mpmath.mpf('1e-95'): break
    ok, K, X = krawczyk(z, arb('1e-80'))
    assert ok, 'Krawczyk failed'
    th, t, ph = K
    c = th.cos()
    P12 = [-1, -4, 61, 26, -523, -404, 2151, 2694, -1356, -2528, 16, 704, 192]
    p12 = sum(P12[k] * c ** k for k in range(13))
    deg = th * 180 / arb.pi()
    # rigorous isolation of a root of P12 near c (sign change), consistency check only
    lo, hi = c - arb('1e-60'), c + arb('1e-60')
    pl = sum(P12[k] * arb(lo.lower()) ** k for k in range(13)); ph_ = sum(P12[k] * arb(hi.upper()) ** k for k in range(13))
    sign_change = bool((pl < 0 and ph_ > 0) or (pl > 0 and ph_ < 0))
    out = dict(theta=th.str(70), t=t.str(70), phi=ph.str(70), theta_deg=deg.str(40), cos_theta=c.str(70),
               krawczyk_box_radius='1e-80', krawczyk_contained=ok, P12_at_c=p12.str(10),
               P12_sign_change_near_c=sign_change, seconds=round(time.time() - t0, 2))
    json.dump(out, open('exact.json', 'w'), indent=1)
    print(json.dumps(out, indent=1))
