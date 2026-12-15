"""N=6 constants for the producer: theta_t, r, R, zlo, collar constant, box0, copies.
All directed roundings are done exactly (mpmath at 300 bits, then the binary64 neighbor on the
correct side, checked with Fractions). American spelling; times PST."""
import math, struct, json, itertools, os
from fractions import Fraction as F
import mpmath as mp
mp.mp.prec = 300
HERE = os.path.dirname(os.path.abspath(__file__))
RIG = os.path.join(os.environ.get('N6PROTO', ''), 'strong/global/rig')

def b2f(h): return struct.unpack('>d', bytes.fromhex(h))[0]
def f2b(x): return struct.pack('>d', x).hex()

def rd_mp(v):
    """largest binary64 <= v (v an mpf, computed with enough bits; v must not be within 2^-250 of a double)"""
    x = float(v)
    q = F(int(mp.floor(v * mp.mpf(2) ** 1100)), 1) / F(2) ** 1100   # v rounded down to 2^-1100 grid
    while F(x) > q: x = math.nextafter(x, -math.inf)
    while F(math.nextafter(x, math.inf)) <= q: x = math.nextafter(x, math.inf)
    return x
def ru_mp(v): return -rd_mp(-v)
def rd(q):                      # largest binary64 <= q (Fraction), as in the draft
    x = float(q)
    while F(x) > q: x = math.nextafter(x, -math.inf)
    while F(math.nextafter(x, math.inf)) <= q: x = math.nextafter(x, math.inf)
    return x
def ru(q): return -rd(-q)

THETA_BITS = '3ffaceee1f66e2f6'
THETA = b2f(THETA_BITS)                     # theta_t (rad), exact rational value of this double
th = mp.mpf(F(THETA).numerator) / F(THETA).denominator
R_mp = mp.acos(1 / (mp.tan(mp.pi / 3) * mp.tan(th / 2)))          # circumradius
r_mp = mp.acos(mp.cos(th / 2) / (mp.sqrt(3) / 2))                 # inradius
ZLO = rd_mp(2 * r_mp)                        # zlo <= 2 r, rounded down (2r irrational, so zlo < 2r strictly)
PI_LO, PI_HI = b2f('400921fb54442d18'), b2f('400921fb54442d19')
HALF_PI_LO, HALF_PI_HI = PI_LO / 2, PI_HI / 2

def collar_const(W_deg, eps):
    """c_W: smallest binary64 >= cos(W_eff), W_eff = radians(W_deg) - 1e-9 - eps (eps = copy-center error budget, C6)."""
    W = mp.radians(W_deg) - mp.mpf('1e-9') - eps
    return ru_mp(mp.cos(W)), W

def box0():
    """outward-rounded box0 (draft section 7.2)."""
    tl = ZLO
    b = [(tl, ru_mp(mp.pi / 2)), (0.0, ru_mp(mp.pi / 3)), (0.0, ru_mp(2 * mp.pi / 3))]
    for k in range(4): b += [(tl, ru_mp(mp.pi)), (0.0, ru_mp(2 * mp.pi)), (0.0, ru_mp(2 * mp.pi / 3))]
    return b

def all_copies(best=os.path.join(RIG, 'n6_best.json')):
    """the 4,320 labeled antiprism copies (t, psi, spin) per center k = 1..5, as in rigbnb.all_copies (binary64)."""
    import numpy as np
    TW = 2 * math.pi / 3
    def frame(t, p, g):
        Rz = lambda a: np.array([[math.cos(a), -math.sin(a), 0], [math.sin(a), math.cos(a), 0], [0, 0, 1]])
        Ry = lambda a: np.array([[math.cos(a), 0, math.sin(a)], [0, 1, 0], [-math.sin(a), 0, math.cos(a)]])
        return Rz(p) @ Ry(t) @ Rz(g)
    d = json.load(open(best)); V = np.array(json.loads(d['vertices']) if isinstance(d['vertices'], str) else d['vertices'])
    C = np.array([v.sum(0) / np.linalg.norm(v.sum(0)) for v in V]); out = []
    for a in range(6):
        for refl in (False, True):
            for m in range(3):
                z = C[a]; v = V[a][m]; x = v - (v @ z) * z; x /= np.linalg.norm(x); Rm = np.array([x, np.cross(z, x), z])
                if refl: Rm = np.diag([1, -1, 1]) @ Rm
                W = [vv @ Rm.T for vv in V]
                rest = [k for k in range(6) if k != a]
                for perm in itertools.permutations(rest):
                    xs = []
                    for k in perm:
                        c = W[k].sum(0); c /= np.linalg.norm(c)
                        t = math.acos(np.clip(c[2], -1, 1)); p = math.atan2(c[1], c[0]) % (2 * math.pi)
                        Lc = frame(t, p, 0).T @ W[k].T; g = min(math.atan2(Lc[1, q], Lc[0, q]) % TW for q in range(3))
                        xs.append((t, p, g))
                    out.append(xs)
    return np.array(out)

# table geometry (draft 4.1): canonical cell widths for n = 1200, p = 2 pi / 3
N_CELLS = 1200
HLO, HHI = b2f('3f5c987103b761f4'), b2f('3f5c987103b761f6')
def check_header(n=N_CELLS, hlo=HLO, hhi=HHI, num=2, den=3):
    """draft 4.1 header test, with exact directed products."""
    Plo = rd(F(rd(F(PI_LO) * num)) / den); Phi = ru(F(ru(F(PI_HI) * num)) / den)
    return ru(F(hlo) * n) <= Plo and rd(F(hhi) * n) >= Phi

if __name__ == '__main__':
    print('theta_t', THETA, 'R', mp.nstr(R_mp, 20), 'r', mp.nstr(r_mp, 20), '2r', mp.nstr(2 * r_mp, 20))
    print('zlo', ZLO, f2b(ZLO), ' 2r - zlo =', mp.nstr(2 * r_mp - ZLO, 5))
    print('header ok (canonical)', check_header(), ' tighter fails:', check_header(hlo=math.nextafter(HLO, 1)), check_header(hhi=math.nextafter(HHI, 0)))
    cW, W = collar_const(2.0, mp.mpf('1e-9')); print('c_W(2.0 deg, eps 1e-9)', cW, f2b(cW))
    print('box0', [(f2b(a), f2b(b)) for a, b in box0()][:3])
