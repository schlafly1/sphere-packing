# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact Python mirror of N19Opt/Kz (Slope.lean jets, Cons.lean consEx) + constraint table."""
import re, json, sys
S = 10**60
QUAT = None; WHAT = None

def load_statement():
    global QUAT, WHAT
    src = open('../../../lean/N19Opt/Statement.lean').read()
    q = src[src.index('def quat'):src.index('def whatZ')]
    nums = [int(x) for x in re.findall(r'-?\d+', q.split(':=',1)[1])]
    QUAT = [nums[4*i:4*i+4] for i in range(19)]
    w = src[src.index('def whatZ'):src.index('def what (')]
    nums = [int(x) for x in re.findall(r'-?\d+', w.split(':=',1)[1])]
    WHAT = [nums[3*i:3*i+3] for i in range(19)]
load_statement()

def load_constraints():
    """63 constraints (J,E,I,A) in Glue order: ve0..44, then sh/vv alternatives.
    Returns list cons, and structure: ve idx list, disj = [(alt0 idx list, alt1 idx list)] x6."""
    src = open('../../../lean/N19Opt/Glue.lean').read()
    s = src[src.index('structure Constraints'):src.index('theorem constraints_of_disjoint')]
    pat = r'dot \(nrmD \(vert u w (\d+)\) (\d+)\) \(vert u w (\d+) (\d+)\) ≤ 0'
    cons = []; ve = []; disj = []
    for line in re.split(r'\n  (?=\w+ :)', s)[1:]:
        name = line.split(':')[0].strip()
        if name.startswith('ve'):
            t = tuple(int(x) for x in re.search(pat, line).groups()); ve.append(len(cons)); cons.append(t)
        else:
            alts = line.split('∨')
            assert len(alts) == 2
            pair = []
            for a in alts:
                ids = []
                for m in re.finditer(pat, a):
                    ids.append(len(cons)); cons.append(tuple(int(x) for x in m.groups()))
                pair.append(ids)
            disj.append((name, pair))
    return cons, ve, disj
CONS, VE, DISJ = load_constraints()

# ---- Ex trees: ('var',j) ('cst',c) ('add',a,b) ('sub',a,b) ('mul',a,b)
def qm(i, m, n):
    a, b, c, d = QUAT[i]
    M = [[a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)],
         [2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)],
         [2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]]
    return M[m][n]
def V(j): return ('var', j)
def C(c): return ('cst', c)
def ad(a, b): return ('add', a, b)
def sb(a, b): return ('sub', a, b)
def mu(a, b): return ('mul', a, b)
def innerEx(i, k, m): return ad(C(qm(i, m, k)), mu(C(qm(i, m, 0)+qm(i, m, 1)+qm(i, m, 2)), V(0)))
def outerEx(b, y, m):
    w0, w1, w2 = V(b), V(b+1), V(b+2); one, two = C(1), C(2)
    return [ad(ad(mu(sb(sb(ad(one, mu(w0, w0)), mu(w1, w1)), mu(w2, w2)), y(0)),
                  mu(mu(two, sb(mu(w0, w1), w2)), y(1))),
               mu(mu(two, ad(mu(w0, w2), w1)), y(2))),
            ad(ad(mu(mu(two, ad(mu(w0, w1), w2)), y(0)),
                  mu(sb(sb(ad(one, mu(w1, w1)), mu(w0, w0)), mu(w2, w2)), y(1))),
               mu(mu(two, sb(mu(w1, w2), w0)), y(2))),
            ad(ad(mu(mu(two, sb(mu(w0, w2), w1)), y(0)),
                  mu(mu(two, ad(mu(w1, w2), w0)), y(1))),
               mu(sb(sb(ad(one, mu(w2, w2)), mu(w0, w0)), mu(w1, w1)), y(2)))][m]
def vertEx(i, k, b, m): return outerEx(b, lambda mm: innerEx(i, k, mm), m)
def crossEx(a, c):
    return [sb(mu(a(1), c(2)), mu(a(2), c(1))), sb(mu(a(2), c(0)), mu(a(0), c(2))), sb(mu(a(0), c(1)), mu(a(1), c(0)))]
def dotEx(a, c): return ad(ad(mu(a(0), c(0)), mu(a(1), c(1))), mu(a(2), c(2)))
def consEx(J, E, I, A):
    cr = crossEx(lambda m: vertEx(J, (E+1) % 3, 1, m), lambda m: vertEx(J, (E+2) % 3, 1, m))
    return dotEx(lambda m: cr[m], lambda m: vertEx(I, A, 4, m))

# ---- exact Iv mirror (intervals = (lo,hi) ints, scale S). Lean Int `/` = ediv = floor for positive divisor.
def constZ(z): return (z*S, z*S)
def iadd(a, b): return (a[0]+b[0], a[1]+b[1])
def ineg(a): return (-a[1], -a[0])
def isub(a, b): return iadd(a, ineg(b))
def fdiv(m): return m // S
def cdiv(m): return -((-m) // S)
def imul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (fdiv(min(min(p[0], p[1]), min(p[2], p[3]))), cdiv(max(max(p[0], p[1]), max(p[2], p[3]))))
ZI = (0, 0)
def half(a): return (a[0] // 2, -((-a[1]) // 2))
def gV(l, i): return l[i] if i < len(l) else ZI

def jmul(n, A, B):
    ha = half(iadd(A[0], A[0])); hb = half(iadd(B[0], B[0]))
    As, Au = A[1], A[2]; Bs, Bu = B[1], B[2]
    return (imul(A[0], B[0]),
            [iadd(imul(ha, Bs[i]), imul(hb, As[i])) for i in range(n)],
            [[iadd(iadd(imul(ha, Bu[i][j]), imul(Bs[i], half(As[j]))),
                   iadd(imul(hb, Au[i][j]), imul(As[i], half(Bs[j])))) for j in range(n)] for i in range(n)])
def jadd(n, A, B):
    return (iadd(A[0], B[0]), [iadd(A[1][i], B[1][i]) for i in range(n)],
            [[iadd(A[2][i][j], B[2][i][j]) for j in range(n)] for i in range(n)])
def jsub(n, A, B):
    return (isub(A[0], B[0]), [isub(A[1][i], B[1][i]) for i in range(n)],
            [[isub(A[2][i][j], B[2][i][j]) for j in range(n)] for i in range(n)])
def jet(n, Bx, e):
    t = e[0]
    if t == 'var':
        j = e[1]
        return (gV(Bx, j), [constZ(1) if i == j else ZI for i in range(n)], [[ZI]*n for _ in range(n)])
    if t == 'cst':
        return (constZ(e[1]), [ZI]*n, [[ZI]*n for _ in range(n)])
    A = jet(n, Bx, e[1]); B = jet(n, Bx, e[2])
    return {'add': jadd, 'sub': jsub, 'mul': jmul}[t](n, A, B)

# ---- high-precision (flint arb) value/gradient/Hessian via forward mode
def fjet(n, x, e, one, zero):
    """returns (v, g[n], H[n][n]) with arb-like numbers (x: list of numbers)."""
    t = e[0]
    if t == 'var':
        j = e[1]; return (x[j], [one if i == j else zero for i in range(n)], [[zero]*n for _ in range(n)])
    if t == 'cst':
        return (one*e[1], [zero]*n, [[zero]*n for _ in range(n)])
    A = fjet(n, x, e[1], one, zero); B = fjet(n, x, e[2], one, zero)
    if t == 'add': return (A[0]+B[0], [A[1][i]+B[1][i] for i in range(n)], [[A[2][i][j]+B[2][i][j] for j in range(n)] for i in range(n)])
    if t == 'sub': return (A[0]-B[0], [A[1][i]-B[1][i] for i in range(n)], [[A[2][i][j]-B[2][i][j] for j in range(n)] for i in range(n)])
    return (A[0]*B[0], [A[0]*B[1][i]+B[0]*A[1][i] for i in range(n)],
            [[A[0]*B[2][i][j]+B[0]*A[2][i][j]+A[1][i]*B[1][j]+A[1][j]*B[1][i] for j in range(n)] for i in range(n)])

def gidx(i, m):
    """global index of w i m (i>0); None for triangle 0."""
    return None if i == 0 else 1 + 3*(i-1) + m
def locmap(c):
    """local var t -> global index or None (fake var fixed 0)."""
    J, E, I, A = c
    return [0] + [gidx(J, m) for m in range(3)] + [gidx(I, m) for m in range(3)]
