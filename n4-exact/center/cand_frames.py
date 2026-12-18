# STEP 1b: rigorous interval enclosures (outward-rounded binary64) of the exact D2 candidate data, from K = Q(sqrt2, sqrt tau).
#   n4_cand.txt : R*, R_d, sin/cos R*, candidate frames G_q (G_q S0 = candidate square q, S0 the canonical square),
#                 gauge-label map, and the 24 contacts (P, n, three other normals) for the shell code.
import os as _os
HERE = _os.path.dirname(_os.path.abspath(__file__)); TOP = _os.path.dirname(HERE); REPO = _os.path.dirname(TOP)
import sys, itertools, numpy as np, math, struct
sys.path.insert(0, _os.path.join(REPO, 'programs', 'squares')); sys.path.insert(0, HERE)
import n4_exact as E
from mpmath import iv, mpf
from mpmath.libmp import to_rational
from fractions import Fraction as Fr
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import center_iv as CI
iv.prec = 120
def q_(t): p, q = to_rational(t); return Fr(int(p), int(q))
def dlo(x):
    l = q_(x._mpi_[0]); d = float(l)
    while Fr(d) > l: d = math.nextafter(d, -math.inf)
    return d
def dhi(x):
    h = q_(x._mpi_[1]); d = float(h)
    while Fr(d) < h: d = math.nextafter(d, math.inf)
    return d
def hx(d): return struct.pack('>d', d).hex()
def ivs(x): return '%s %s' % (hx(dlo(x)), hx(dhi(x)))
V = E.candidate(); COSR, SINR = E.COSR, E.SINR
# R* = arctan sqrt(1+sqrt5): mpmath.iv has no atan; enclose by bisection on the monotone interval tan
y = iv.sqrt(1 + iv.sqrt(5)); a_, b_ = Fr(1), Fr(11, 10)
for _ in range(110):
    md = (a_ + b_)/2; t = iv.tan(iv.mpf(md.numerator)/md.denominator)
    if t.b < y.a: a_ = md
    elif t.a > y.b: b_ = md
    else: break
Rst = iv.mpf([iv.mpf(a_.numerator)/a_.denominator, iv.mpf(b_.numerator)/b_.denominator])
assert iv.tan(iv.mpf(a_.numerator)/a_.denominator).b < y.a and iv.tan(iv.mpf(b_.numerator)/b_.denominator).a > y.b
assert (iv.cos(Rst) - COSR.iv()).a <= 0 <= (iv.cos(Rst) - COSR.iv()).b and (iv.sin(Rst) - SINR.iv()).a <= 0 <= (iv.sin(Rst) - SINR.iv()).b
Rd = 1.0634400234777521
gap = Rst - iv.mpf(Rd)
assert gap.a > 0
print('R* in', Rst, '\nR_d = %.17g ; R* - R_d in [%.6e, %.6e] > 0 ; |R_d - (R* - 1e-10)| <= %.1e' % (Rd, float(gap.a), float(gap.b), float(abs(gap - iv.mpf('1e-10')).b)))
# frames: c = (v0 + v2)/(2 cos R), e1 = (v0 - cos R c)/sin R, e2 = c x e1 ; G = [e1 e2 c]
G = []
for q in range(4):
    c = [(a + b)/(COSR*2) for a, b in zip(V[q][0], V[q][2])]
    e1 = [(a - COSR*cc)/SINR for a, cc in zip(V[q][0], c)]
    e2 = E.cross(c, e1)
    # exact checks: unit, orthogonal, and {G S0} = vertex set of square q
    assert (E.dot(c, c) - 1).is_zero() and (E.dot(e1, e1) - 1).is_zero() and E.dot(c, e1).is_zero()
    S0 = [(SINR*a, SINR*b) for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1))]
    verts = [[e1[k]*s0 + e2[k]*s1 + c[k]*COSR for k in range(3)] for s0, s1 in S0]
    for v in verts: assert any(all((v[k] - w[k]).is_zero() for k in range(3)) for w in V[q])
    G.append([[e1[a], e2[a], c[a]][b] for a in range(3) for b in range(3)])   # row-major G[a][b]
# gauge-label map from the float gauge image x*
xs = [float(t) for t in open(_os.path.join(TOP, 'cand_images.txt')).read().split()]
def Rz(a): c, s = math.cos(a), math.sin(a); return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1.]])
def Ry(a): c, s = math.cos(a), math.sin(a); return np.array([[c, 0, s], [0, 1., 0], [-s, 0, c]])
Fg = [Rz(xs[1]), Ry(xs[0]) @ Rz(xs[2]), Rz(xs[4]) @ Ry(xs[3]) @ Rz(xs[5]), Rz(xs[7]) @ Ry(xs[6]) @ Rz(xs[8])]
cg = np.array([F[:, 2] for F in Fg]); cc = np.array([[float(G[q][3*a+2]) for a in range(3)] for q in range(4)])
best = None
for perm in itertools.permutations(range(4)):
    A = cc[list(perm)]; H = A.T @ cg; U, S, Vt = np.linalg.svd(H); D = np.diag([1, 1, np.linalg.det(Vt.T @ U.T)]); Q = Vt.T @ D @ U.T
    res = np.abs((Q @ A.T).T - cg).max()
    if best is None or res < best[0]: best = (res, perm)
print('gauge label q -> candidate square', best[1], 'centre residual %.2e' % best[0])
perm = best[1]
with open(_os.path.join(TOP, 'n4_cand.txt'), 'w') as f:
    f.write('# n4_cand.txt: outward-rounded binary64 enclosures (hex big-endian lo hi) of exact candidate data, from K = Q(sqrt2,sqrt tau)\n')
    f.write('Rstar %s\nRd %s\nsinRstar %s\ncosRstar %s\n' % (ivs(Rst), hx(Rd), ivs(SINR.iv()), ivs(COSR.iv())))
    for q in range(4):
        f.write('frame %d cand %d %s\n' % (q, perm[q], ' '.join(ivs(G[perm[q]][k].iv()) for k in range(9))))
    for k, r in enumerate(CI.rows):
        n = r['n']; P = r['P']; oth = [CI.normal(r['j'], ee) for ee in range(4) if ee != r['e']]
        f.write('contact %d %d %d %s %s %s\n' % (k, r['i'], r['j'], ' '.join(ivs(x.iv()) for x in P), ' '.join(ivs(x.iv()) for x in n),
                                             ' '.join(ivs(x.iv()) for o in oth for x in o)))
print('wrote n4_cand.txt (frames in gauge-label order, 24 contacts in candidate labels)')
