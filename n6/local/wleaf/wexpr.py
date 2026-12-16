"""Tiny expression DAG -> realfp-grid format-4 tapes (mirrors realfp's IExpr.diff + dsimp and the
Lean tape compiler closely enough for search measurements; this is NOT a Lean export).
Nodes are interned tuples: ('var',i) ('rat',Fraction) ('add',a,b) ('sub',a,b) ('mul',a,b) ('div',a,b)
('neg',a) ('sqrt',a) ('sin',a) ('cos',a) ('abs',a) ('pow',a,n)."""
from fractions import Fraction
import math, struct

_intern = {}
def N(*t):
    # interned by child identity (children are interned): O(1) hashing instead of recursive tuple hashing
    k = tuple(id(x) if type(x) is tuple else x for x in t)
    r = _intern.get(k)
    if r is None:
        r = t; _intern[k] = r
    return r
def rat(q): return N('rat', Fraction(q))
def var(i): return N('var', i)
ZERO, ONE = rat(0), rat(1)
def israt(a, q=None): return a[0] == 'rat' and (q is None or a[1] == q)

# ---- "front end" constructors (like gen_sphtri's simp_add/simp_mul: drop 0 and 1) ----
def add(a, b):
    if israt(a, 0): return b
    if israt(b, 0): return a
    return N('add', a, b)
def sub(a, b):
    if israt(b, 0): return a
    if israt(a, 0): return neg(b)
    return N('sub', a, b)
def mul(a, b):
    if israt(a, 0) or israt(b, 0): return ZERO
    if israt(a, 1): return b
    if israt(b, 1): return a
    return N('mul', a, b)
def neg(a):
    if israt(a, 0): return ZERO
    return N('neg', a)
def div(a, b): return N('div', a, b)
def sqrt(a): return N('sqrt', a)
def sin(a): return N('sin', a)
def cos(a): return N('cos', a)
def absE(a): return N('abs', a)
def adds(*xs):
    r = ZERO
    for x in xs: r = add(r, x)
    return r
def min2(a, b): return mul(sub(add(a, b), absE(sub(a, b))), rat(Fraction(1, 2)))
def minl(xs):
    r = xs[0]
    for x in xs[1:]: r = min2(r, x)
    return r

# ---- Lean's dsimp helpers (Interval64/Kernel/Deriv.lean) ----
def mkAdd(a, b):
    if israt(a) and israt(b): return rat(a[1] + b[1])
    if israt(a): return b if a[1] == 0 else N('add', a, b)
    if israt(b): return a if b[1] == 0 else N('add', a, b)
    return N('add', a, b)
def mkNeg(a):
    if israt(a): return rat(-a[1])
    if a[0] == 'neg': return a[1]
    return N('neg', a)
def mkSub(a, b):
    if israt(a) and israt(b): return rat(a[1] - b[1])
    if israt(a): return mkNeg(b) if a[1] == 0 else N('sub', a, b)
    if israt(b): return a if b[1] == 0 else N('sub', a, b)
    return N('sub', a, b)
def mkMulC(p, b):
    if israt(b): return rat(p * b[1])
    if b[0] == 'mul' and israt(b[1]):
        q = b[1][1]
        if p * q == 0: return ZERO
        if p * q == 1: return b[2]
        return N('mul', rat(p * q), b[2])
    if p == 0: return ZERO
    if p == 1: return b
    return N('mul', rat(p), b)
def mkMul(a, b):
    if israt(a): return mkMulC(a[1], b)
    if israt(b): return mkMulC(b[1], a)
    return N('mul', a, b)
def mkDiv(a, b):
    if israt(b): return ZERO if b[1] == 0 else mkMulC(1 / b[1], a)
    return N('div', a, b)
def mkPow(a, n):
    if israt(a): return rat(a[1] ** n)
    if n == 0: return ONE
    if n == 1: return a
    return N('pow', a, n)

_dcache = {}
def deriv(e, i):
    """(e.diff i).dsimp, with the simplification applied while building (bottom-up, same result
    up to the order of commutative arguments)."""
    k = (id(e), i)
    r = _dcache.get(k)
    if r is not None: return r
    op = e[0]
    if op == 'var': r = ONE if e[1] == i else ZERO
    elif op == 'rat': r = ZERO
    else:
        a = e[1]
        if op in ('add', 'sub'):
            da, db = deriv(a, i), deriv(e[2], i)
            r = mkAdd(da, db) if op == 'add' else mkSub(da, db)
        elif op == 'mul':
            b = e[2]; r = mkAdd(mkMul(deriv(a, i), dsimp(b)), mkMul(dsimp(a), deriv(b, i)))
        elif op == 'div':
            b = e[2]
            if b[0] == 'pow':
                bb, n = b[1], b[2]
                r = mkDiv(mkSub(mkMul(deriv(a, i), dsimp(bb)), mkMul(mkMul(rat(n), dsimp(a)), deriv(bb, i))), mkPow(dsimp(bb), n + 1))
            else:
                r = mkDiv(mkSub(mkMul(deriv(a, i), dsimp(b)), mkMul(dsimp(a), deriv(b, i))), mkPow(dsimp(b), 2))
        elif op == 'neg': r = mkNeg(deriv(a, i))
        elif op == 'sqrt': r = mkDiv(deriv(a, i), mkMul(rat(2), N('sqrt', dsimp(a))))
        elif op == 'abs': r = mkMul(mkDiv(dsimp(a), N('abs', dsimp(a))), deriv(a, i))
        elif op == 'pow':
            n = e[2]; r = mkMul(mkMul(rat(n), mkPow(dsimp(a), n - 1)), deriv(a, i))
        elif op == 'sin': r = mkMul(N('cos', dsimp(a)), deriv(a, i))
        elif op == 'cos': r = mkNeg(mkMul(N('sin', dsimp(a)), deriv(a, i)))
        else: raise ValueError(op)
    _dcache[k] = r
    return r

_scache = {}
def dsimp(e):
    r = _scache.get(id(e))
    if r is not None: return r
    op = e[0]
    if op in ('var', 'rat'): r = e
    elif op == 'add': r = mkAdd(dsimp(e[1]), dsimp(e[2]))
    elif op == 'sub': r = mkSub(dsimp(e[1]), dsimp(e[2]))
    elif op == 'mul': r = mkMul(dsimp(e[1]), dsimp(e[2]))
    elif op == 'div': r = mkDiv(dsimp(e[1]), dsimp(e[2]))
    elif op == 'neg': r = mkNeg(dsimp(e[1]))
    elif op == 'pow': r = mkPow(dsimp(e[1]), e[2])
    else: r = N(op, dsimp(e[1]))
    _scache[id(e)] = r
    return r

def vars_of(e, memo=None):
    if memo is None: memo = {}
    r = memo.get(e)
    if r is not None: return r
    if e[0] == 'var': r = frozenset([e[1]])
    elif e[0] == 'rat': r = frozenset()
    else:
        r = frozenset()
        for x in e[1:]:
            if isinstance(x, tuple): r = r | vars_of(x, memo)
    memo[e] = r
    return r

def domconds(e, out, seen):
    """realfp domConds: (kind, expr); kind 0 pos, 1 nz."""
    if id(e) in seen:
        return
    seen.add(id(e))
    op = e[0]
    for x in e[1:]:
        if isinstance(x, tuple): domconds(x, out, seen)
    if op == 'div': out.append((1, e[2]))
    elif op == 'abs': out.append((1, e[1]))
    elif op == 'sqrt': out.append((0, e[1]))

# ---- floats ----
def fbits(x): return struct.unpack('<Q', struct.pack('<d', x))[0]
def rat_iv(q):
    q = Fraction(q)
    x = float(q)
    lo = hi = x
    if Fraction(x) > q: lo = math.nextafter(x, -math.inf)
    if Fraction(x) < q: hi = math.nextafter(x, math.inf)
    return lo, hi

class Tape:
    OPS = {'add': 2, 'sub': 3, 'mul': 4, 'neg': 5, 'pow': 6, 'div': 7, 'sqrt': 8, 'abs': 10}
    FN = {'sin': 2, 'cos': 3}
    def __init__(s): s.code = []; s.ks = []; s.memo = {}; s.kmemo = {}
    def reg(s, e):
        r = s.memo.get(id(e))
        if r is not None: return r
        op = e[0]
        if op == 'var': ins = (0, e[1], 0)
        elif op == 'rat':
            if e[1] not in s.kmemo:
                s.kmemo[e[1]] = len(s.ks); s.ks.append(rat_iv(e[1]))
            ins = (1, s.kmemo[e[1]], 0)
        elif op in ('add', 'sub', 'mul', 'div'):
            a = s.reg(e[1]); b = s.reg(e[2]); ins = (s.OPS[op], a, b)
        elif op == 'pow': ins = (6, s.reg(e[1]), e[2])
        elif op in ('neg', 'sqrt', 'abs'): ins = (s.OPS[op], s.reg(e[1]), 0)
        elif op in s.FN: ins = (9, s.reg(e[1]), s.FN[op])
        else: raise ValueError(op)
        s.code.append(ins); r = len(s.code) - 1; s.memo[id(e)] = r
        return r

def atom_text(f, d, delta_bits, ord_=1):
    """one format-4 atom: delta <= f (goal ge delta)."""
    T = Tape()
    outs = [T.reg(f)]
    D = [deriv(f, j) for j in range(d)]
    for j in range(d): outs.append(T.reg(D[j]))
    conds = []
    cl = []; domconds(f, cl, set())
    ne = len(cl)
    if ord_ >= 2:
        for k in range(d):
            for j in range(d):
                outs.append(T.reg(deriv(D[max(k, j)], min(k, j)) if True else None))
        for j in range(d):
            domconds(D[j], cl, set())
    for kind, e in cl: conds.append((kind, T.reg(e)))
    L = []
    L.append(f'goal ge {delta_bits:016x}')
    L.append(f'ord {ord_}')
    L.append(f'consts {len(T.ks)}')
    for lo, hi in T.ks: L.append(f'{fbits(lo):016x} {fbits(hi):016x}')
    L.append(f'tape {len(T.code)}')
    for ins in T.code: L.append(f'{ins[0]} {ins[1]} {ins[2]}')
    L.append(f'outs {len(outs)} ' + ' '.join(map(str, outs)))
    L.append(f'econds {ne if ord_ >= 2 else len(conds)}')
    L.append(f'conds {len(conds)}')
    for k, r in conds: L.append(f'{k} {r}')
    return '\n'.join(L), len(T.code)

def problem_text(d, box, atoms, widest=True, ords=None, delta=2.0 ** -40):
    """box: list of (lo, hi) floats; atoms: list of (name, expr)."""
    L = ['realfp-grid-problem 4', f'd {d}']
    if widest: L.append('splitrule widest')
    for lo, hi in box: L.append(f'box {fbits(lo):016x} {fbits(hi):016x}')
    L.append(f'atoms {len(atoms)}')
    sizes = []
    for k, (nm, e) in enumerate(atoms):
        t, n = atom_text(e, d, fbits(delta), ords[k] if ords else 1)
        L.append(f'# atom {k} {nm}'); L.append(t); sizes.append(n)
    return '\n'.join(L) + '\n', sizes

# ---- float evaluation (numpy, vectorized over points) ----
def evaluator(exprs):
    import numpy as np
    memo = {}
    def ev(e, X):
        r = memo.get(e)
        if r is not None: return r
        op = e[0]
        if op == 'var': r = X[:, e[1]]
        elif op == 'rat': r = float(e[1])
        elif op == 'add': r = ev(e[1], X) + ev(e[2], X)
        elif op == 'sub': r = ev(e[1], X) - ev(e[2], X)
        elif op == 'mul': r = ev(e[1], X) * ev(e[2], X)
        elif op == 'div': r = ev(e[1], X) / ev(e[2], X)
        elif op == 'neg': r = -ev(e[1], X)
        elif op == 'pow': r = ev(e[1], X) ** e[2]
        elif op == 'sqrt': r = np.sqrt(ev(e[1], X))
        elif op == 'sin': r = np.sin(ev(e[1], X))
        elif op == 'cos': r = np.cos(ev(e[1], X))
        elif op == 'abs': r = np.abs(ev(e[1], X))
        memo[e] = r
        return r
    def run(X):
        memo.clear()
        import numpy as np
        return np.array([np.broadcast_to(ev(e, X), (X.shape[0],)) for e in exprs])
    return run
