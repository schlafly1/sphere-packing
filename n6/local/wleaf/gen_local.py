#!/usr/bin/env python3
"""gen_local.py - the N=6 LOCAL collar problem (2.5 deg collar around the D3 antiprism) as an extended
format-5 realfp problem (docs/wleaf.md: conj atoms, wleaf 1, xcut 1, parameters via split 15).

Variables (d = 18): x_{3(k-1)+0,1,2} = (a_k, b_k, c_k), k = 1..5 (body coordinates, radians), then the three
parameters 15 = theta, 16 = t, 17 = phi (never split; boxes = binary64 hulls of the Krawczyk enclosure, exact.json).
Geometry (local25/frames.py, local_bnb.py, same formulas):
  c = cos theta; ca = c/(1-c); sr = sqrt((1-ca)*2/3); cr = sqrt(1-sr^2); V0[p] (azimuths 0,120,240), N0[a] = V0[a] x V0[a+1]
  R0 = Ry(t) Rz(phi); n = R0 N0[2]; rho = sqrt(n_x^2+n_y^2); u = (n_y/rho, -n_x/rho, 0); C2 = 2 u u^T - I
  R120 = Rz(120 deg) (exact entries -1/2, sqrt(3)/2); RD3 = [R0, R120 R0, R240 R0, C2 R0, R120 C2 R0, R240 C2 R0]
  T_0 = RD3[0] tri;  T_k = RD3[k] Rx(a_k) Ry(b_k) Rz(c_k) tri  (k = 1..5)
  g_{ipja}(x) = -N_j[a] . V_i[p]   (vertex p of T_i strictly inside edge half-space a of T_j  <=>  g < 0)
Atoms (plain-atom slots, in this order):
  slot s(i,j,p) = 15*... : vin(i,p,j) = conj of 3 components g_{ipja} <= -2^-1074 (a = 0,1,2), ord 2, for all ordered
                           pairs i != j (i,j = 0..5) and p = 0..2: 90 slots, ordered by (i, j, p);
  slot 90: H = conj of 10 components  c_k <= wc, c_k >= -wc  (k = 1..5), wc = RD(2.5 deg) = local25's wc, ord 1.
The problem holds at x iff some vertex of some triangle is strictly inside another triangle, or x is in the hand-off box
(|c_k| <= wc; |a_k|, |b_k| <= W come from the domain).  NOT a Lean export: tapes come from the Python DAG compiler
(wexpr.py, a copy of the earlier prototype expression compiler); byte equality with Lean's problemTextW is not established."""
import sys, os, math, json, hashlib
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
import mpmath
def mpq(x):
    m, e = mpmath.mpf(x).man_exp
    return Fraction(int(m)) * (Fraction(2) ** int(e))
from wexpr import *

D, DS = 18, 15
TH, TT, PH = var(15), var(16), var(17)
def fb(x): return struct.unpack('<Q', struct.pack('<d', x))[0]
import struct

def vadd(u, v): return [add(a, b) for a, b in zip(u, v)]
def dot(u, v): return adds(*[mul(a, b) for a, b in zip(u, v)])
def cross(a, b): return [sub(mul(a[1], b[2]), mul(a[2], b[1])), sub(mul(a[2], b[0]), mul(a[0], b[2])), sub(mul(a[0], b[1]), mul(a[1], b[0]))]
def mv(M, v): return [dot(M[r], v) for r in range(3)]
def mm(A, B): return [[dot(A[r], [B[k][c] for k in range(3)]) for c in range(3)] for r in range(3)]
def RzM(s, c): return [[c, neg(s), ZERO], [s, c, ZERO], [ZERO, ZERO, ONE]]
def RyM(s, c): return [[c, ZERO, s], [ZERO, ONE, ZERO], [neg(s), ZERO, c]]
def rx(a, v): return [v[0], sub(mul(cos(a), v[1]), mul(sin(a), v[2])), add(mul(sin(a), v[1]), mul(cos(a), v[2]))]
def ry(b, v): return [add(mul(cos(b), v[0]), mul(sin(b), v[2])), v[1], add(neg(mul(sin(b), v[0])), mul(cos(b), v[2]))]
def rz(c, v): return [sub(mul(cos(c), v[0]), mul(sin(c), v[1])), add(mul(sin(c), v[0]), mul(cos(c), v[1])), v[2]]

h = rat(Fraction(1, 2)); s3 = sqrt(rat(3)); s3h = mul(s3, h)
c = cos(TH); ca = div(c, sub(ONE, c)); sr = sqrt(mul(sub(ONE, ca), rat(Fraction(2, 3)))); cr = sqrt(sub(ONE, mul(sr, sr)))
V0 = [[sr, ZERO, cr], [neg(mul(h, sr)), mul(s3h, sr), cr], [neg(mul(h, sr)), neg(mul(s3h, sr)), cr]]
N0 = [cross(V0[a], V0[(a + 1) % 3]) for a in range(3)]
R0 = mm(RyM(sin(TT), cos(TT)), RzM(sin(PH), cos(PH)))
n = mv(R0, N0[2]); rho = sqrt(add(mul(n[0], n[0]), mul(n[1], n[1]))); u = [div(n[1], rho), neg(div(n[0], rho)), ZERO]
C2 = [[sub(mul(rat(2), mul(u[i], u[j])), ONE if i == j else ZERO) for j in range(3)] for i in range(3)]
R120 = [[neg(h), neg(s3h), ZERO], [s3h, neg(h), ZERO], [ZERO, ZERO, ONE]]
R240 = mm(R120, R120)
RD3 = [R0, mm(R120, R0), mm(R240, R0), mm(C2, R0), mm(R120, mm(C2, R0)), mm(R240, mm(C2, R0))]

def body(k, v):
    if k == 0: return mv(RD3[0], v)
    a, b, cc = var(3 * k - 3), var(3 * k - 2), var(3 * k - 1)
    return mv(RD3[k], rx(a, ry(b, rz(cc, v))))
def gexpr(i, p, j, a): return neg(dot(body(j, N0[a]), body(i, V0[p])))

STRICT = -(Fraction(1, 2 ** 1074))
def slots():
    S = []
    for i in range(6):
        for j in range(6):
            if i == j: continue
            for p in range(3): S.append((i, p, j))
    return S

def hex16(u): return '%016x' % u
def rd_q(q):
    x = float(q)
    if Fraction(x) > q: x = math.nextafter(x, -math.inf)
    return x
def ru_q(q): return -rd_q(-q)

def atom_block(e, upper, cval, ord_):
    """atomBlockX: goal, ord, tapeBlock, outs, econds, conds (ord >= 1: tapeVOf with d = D)."""
    T = Tape(); outs = [T.reg(e)]
    Dv = [deriv(e, i) for i in range(D)]
    for i in range(D): outs.append(T.reg(Dv[i]))
    cl = []; domconds(e, cl, set()); ne = len(cl)
    if ord_ >= 2:
        for t in range(D * D):
            k, j = t // D, t % D
            outs.append(T.reg(deriv(Dv[max(k, j)], min(k, j))))
        for i in range(D): domconds(Dv[i], cl, set())
    conds = [(kind, T.reg(x)) for kind, x in cl]
    lo, hi = rat_iv(cval)
    cb = fb(lo) if upper else fb(hi)
    L = ['goal %s %s' % ('le' if upper else 'ge', hex16(cb)), 'ord %d' % ord_, 'consts %d' % len(T.ks)]
    L += ['%s %s' % (hex16(fb(a)), hex16(fb(b))) for a, b in T.ks]
    L.append('tape %d' % len(T.code)); L += ['%d %d %d' % ins for ins in T.code]
    L.append('outs %d' % len(outs)); L.append(' '.join(map(str, outs)))
    L.append('econds %d' % ne); L.append('conds %d' % len(conds)); L += ['%d %d' % cc for cc in conds]
    if len(T.code) > 65536: raise SystemExit('tape too long')
    return '\n'.join(L) + '\n', len(T.code)

def fnv1a64(b):
    h = 0xcbf29ce484222325
    for x in b: h = ((h ^ x) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return h

def main(out):
    E = json.load(open(os.environ.get('LOCAL25', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'local25')) + '/exact.json'))
    mpmath.mp.prec = 400
    def hull(s):
        mid, rad = s.strip('[]').split('+/-')
        m, r = mpmath.mpf(mid), mpmath.mpf(rad)
        lo, hi = mpq(m - r * 2), mpq(m + r * 2)    # radius doubled for the decimal rounding of mid/rad
        return rd_q(lo), ru_q(hi)
    W = float(math.nextafter(math.radians(2.5), math.inf))      # local25 run_local.py
    wc = float(math.nextafter(math.radians(2.5), -math.inf))     # local25 run_local.py
    C60 = ru_q(mpq(mpmath.pi / 3))
    box = []
    for k in range(1, 6): box += [(-W, W), (-W, W), (-C60, C60)]
    box += [hull(E['theta']), hull(E['t']), hull(E['phi'])]
    L = ['realfp-grid-problem 5', 'draft 1', 'd %d' % D, 'split %d' % DS, 'wleaf 1', 'xcut 1', 'splitrule widest']
    L += ['box %s %s' % (hex16(fb(a)), hex16(fb(b))) for a, b in box]
    S = slots()
    L.append('atoms %d' % (len(S) + 1))
    txt = '\n'.join(L) + '\n'
    sizes = []; parts = [txt]
    for (i, p, j) in S:
        parts.append('conj 3\n')
        for a in range(3):
            t, nn = atom_block(gexpr(i, p, j, a), True, STRICT, 2); parts.append(t); sizes.append(nn)
        print('slot', len(sizes) // 3 - 1, (i, p, j), 'tape sizes', sizes[-3:], file=sys.stderr, flush=True)
    parts.append('conj 10\n')
    for k in range(1, 6):
        cv = var(3 * k - 1)
        t, _ = atom_block(cv, True, Fraction(wc), 1); parts.append(t)
        t, _ = atom_block(cv, False, Fraction(-wc), 1); parts.append(t)
    parts.append('tables 0\ntabatoms 0\nfams 0\nend\n')
    text = ''.join(parts)
    open(out, 'w').write(text)
    meta = dict(file=out, sha256=hashlib.sha256(text.encode()).hexdigest(), fnv1a64='%016x' % fnv1a64(text.encode()),
                bytes=len(text), slots=[list(s) for s in S] + ['H'], max_tape=max(sizes), W=hex16(fb(W)), wc=hex16(fb(wc)),
                box=[[hex16(fb(a)), hex16(fb(b))] for a, b in box])
    json.dump(meta, open(out + '.json', 'w'), indent=1)
    print(json.dumps({k: v for k, v in meta.items() if k not in ('slots', 'box')}))

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'local25w.problem')
