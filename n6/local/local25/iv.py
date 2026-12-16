"""iv.py - vectorized midpoint-radius interval arithmetic on numpy float64 (rigorous under IEEE-754 round-to-nearest).

An interval is (m, r): the true value lies in [m - r, m + r].  For a product/sum computed in round-to-nearest the
midpoint error is at most gamma_k * sum|a_i||b_i| with gamma_k <= (k+1)u for k <= 14 terms (any order, FMA or not);
we add 16u * sum|a||b|, inflate the radius by (1 + 2^-45) to cover the rounding of the radius computation itself
(a handful of nonnegative ops), and add 1e-300 for underflow.  sin/cos are evaluated by arb (python-flint) at
float points, so no libm accuracy assumption is made."""
import numpy as np
from flint import arb, ctx
ctx.prec = 128
U = 2.0 ** -53
TINY = 1e-300
INF = 1 + 2.0 ** -45

class MR:
    __slots__ = ('m', 'r')
    def __init__(s, m, r=None):
        s.m = np.asarray(m, float); s.r = np.zeros_like(s.m) if r is None else np.asarray(r, float)
    def __getitem__(s, k): return MR(s.m[k], s.r[k])
    def __neg__(s): return MR(-s.m, s.r)
    def __add__(s, o):
        o = o if isinstance(o, MR) else MR(o)
        m = s.m + o.m; return MR(m, (s.r + o.r + U * np.abs(m)) * INF + TINY)
    def __sub__(s, o): return s + (-(o if isinstance(o, MR) else MR(o)))
    def abs_ub(s): return (np.abs(s.m) + s.r) * INF + TINY
    def ub(s): return (s.m + s.r) + U * (np.abs(s.m) + s.r) * 4 + TINY
    def lb(s): return (s.m - s.r) - U * (np.abs(s.m) + s.r) * 4 - TINY

def ein(spec, A, B):
    """einsum product of intervals (or exact float arrays)."""
    Am, Ar = (A.m, A.r) if isinstance(A, MR) else (np.asarray(A, float), None)
    Bm, Br = (B.m, B.r) if isinstance(B, MR) else (np.asarray(B, float), None)
    m = np.einsum(spec, Am, Bm)
    a = np.einsum(spec, np.abs(Am), np.abs(Bm))
    r = 16 * U * a
    if Br is not None: r = r + np.einsum(spec, np.abs(Am), Br)
    if Ar is not None: r = r + np.einsum(spec, Ar, np.abs(Bm))
    if Ar is not None and Br is not None: r = r + np.einsum(spec, Ar, Br)
    return MR(m, r * INF + TINY)

_cache = {}
def sincos(x):
    """rigorous MR enclosures of sin(x), cos(x) for a float array x (arb at 128 bits)."""
    x = np.asarray(x, float); flat = x.ravel(); uq, inv = np.unique(flat, return_inverse=True)
    sm = np.empty(len(uq)); sr = np.empty(len(uq)); cm = np.empty(len(uq)); cr = np.empty(len(uq))
    for k, v in enumerate(uq):
        hit = _cache.get(v)
        if hit is None:
            s, c = arb(float(v)).sin_cos()
            sm_, cm_ = float(s.mid()), float(c.mid())
            hit = (sm_, float(s.rad()) * INF + 2 * U * abs(sm_) + TINY, cm_, float(c.rad()) * INF + 2 * U * abs(cm_) + TINY)
            if len(_cache) < 2_000_000: _cache[v] = hit
        sm[k], sr[k], cm[k], cr[k] = hit
    sh = x.shape
    return MR(sm[inv].reshape(sh), sr[inv].reshape(sh)), MR(cm[inv].reshape(sh), cr[inv].reshape(sh))

def rot(axis, s, c):
    """batched rotation matrices Rx/Ry/Rz from interval sin/cos arrays (n,) -> MR (n,3,3)."""
    n = s.m.shape[0]; M = np.zeros((n, 3, 3)); R = np.zeros((n, 3, 3))
    i, j = {'x': (1, 2), 'y': (2, 0), 'z': (0, 1)}[axis]; k = 3 - i - j
    M[:, k, k] = 1; M[:, i, i] = c.m; M[:, j, j] = c.m; M[:, i, j] = -s.m; M[:, j, i] = s.m
    R[:, i, i] = c.r; R[:, j, j] = c.r; R[:, i, j] = s.r; R[:, j, i] = s.r
    return MR(M, R)

def load_frames(fn='frames_f64.npz'):
    Z = np.load(fn)
    g = lambda k: MR(Z[k + '_m'], Z[k + '_r'])
    return dict(inc=Z['inc'], V0=g('V0'), N0=g('N0'), RD3=g('RD3'), sin_a=g('sin_a'), alpha=g('alpha'), beta=g('beta'))
