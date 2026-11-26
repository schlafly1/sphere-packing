# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Scan: separating planes for all 171 pairs at the KKT point z (from cert6/kzpt.pkl).
import sys, pickle, itertools
sys.path.insert(0, '../cert6')
import mpmath as mp
mp.mp.dps = 60
import kz
pt = pickle.load(open('../cert6/kzpt.pkl', 'rb'))
z = pt['z']
print('len z', len(z))
u = mp.mpf(z[0])
def w(i):
    return [mp.mpf(0)]*3 if i == 0 else [mp.mpf(z[1+3*(i-1)+m]) for m in range(3)]
def qapply(a,b,c,d,y):
    M = [[a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)],
         [2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)],
         [2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]]
    return [sum(M[r][s]*y[s] for s in range(3)) for r in range(3)]
def vert(i,k):
    e=[u,u,u]; e[k]+=1
    inner = qapply(*[mp.mpf(q) for q in kz.QUAT[i]], e)
    return qapply(mp.mpf(1), *w(i), inner)
V = {(i,k): vert(i,k) for i in range(19) for k in range(3)}
def nrm(v): return mp.sqrt(sum(x*x for x in v))
def unit(v): n=nrm(v); return [x/n for x in v]
U = {key: unit(v) for key,v in V.items()}
def cross(a,b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def edge(i,E): return unit(cross(U[(i,(E+1)%3)], U[(i,(E+2)%3)]))
cons = kz.CONS
cpairs = {}
for k,(J,E,I,A) in enumerate(cons):
    cpairs.setdefault(frozenset((J,I)), []).append(k)
print('constraint pairs', len(cpairs))
res = []
worst_nc = (1, None); worst_c = (1, None)
for i,j in itertools.combinations(range(19), 2):
    best = None
    # edge planes of either triangle: n·(own) >= 0, n·(other) <= 0
    for (P,Q) in ((i,j),(j,i)):
        for E in range(3):
            n = edge(P,E)
            vals = [dot(n,U[(Q,a)]) for a in range(3)]
            own = dot(n, U[(P,E)])
            zeros = [a for a in range(3) if abs(vals[a]) < mp.mpf(10)**-40]
            strict = [vals[a] for a in range(3) if a not in zeros]
            if all(v < 0 for v in strict):
                marg = min([-v for v in strict] + [own])
                cand = ('edge', P, E, Q, tuple(zeros), float(marg))
                if best is None or (len(cand[4]) < len(best[4])) or (len(cand[4]) == len(best[4]) and cand[5] > best[5]):
                    best = cand
    # cross planes (edge of i x edge of j direction): n = cross(U[i,a], U[j,b])
    if best is None or best[4]:
        for a in range(3):
            for b in range(3):
                n = unit(cross(U[(i,a)], U[(j,b)]))
                for s in (1,-1):
                    m = [s*x for x in n]
                    vi = [dot(m,U[(i,c)]) for c in range(3)]; vj = [dot(m,U[(j,c)]) for c in range(3)]
                    # exclude the defining vertices (zero by construction)
                    vi2 = [vi[c] for c in range(3) if c != a]; vj2 = [vj[c] for c in range(3) if c != b]
                    if all(x > 0 for x in vi2) and all(x < 0 for x in vj2) and best is None:
                        best = ('cross', i, a, j, b, s, float(min(vi2 + [-x for x in vj2])))
    key = frozenset((i,j))
    isc = key in cpairs
    res.append((i,j,isc,best))
    if best is None:
        print('NO PLANE', i, j, isc)
    elif isc:
        if best[0]=='edge' and best[5] < worst_c[0]: worst_c = (best[5], (i,j,best))
    else:
        mg = best[-1]
        if best[0]=='edge' and best[4]: print('NONCONTACT WITH ZERO', i,j,best)
        if mg < worst_nc[0]: worst_nc = (mg, (i,j,best))
print('pairs', len(res), 'contact', sum(r[2] for r in res))
print('worst noncontact margin', worst_nc)
print('worst contact (strict part) margin', worst_c)
# contact pairs: check zeros match constraints
bad = 0
for i,j,isc,best in res:
    if isc and best and best[0]=='edge':
        P,E,Q,zs = best[1],best[2],best[3],best[4]
        ks = [k for k,(J,EE,I,A) in enumerate(cons) if J==P and EE==E and I==Q and A in zs]
        if len(ks) != len(zs): bad += 1; print('zero not covered by a constraint', i,j,best, ks)
print('uncovered', bad)
pickle.dump(res, open('scan.pkl','wb'))
print('--- uncovered detail')
for i,j,isc,best in res:
    if isc and best and best[0]=='edge':
        P,E,Q,zs = best[1],best[2],best[3],best[4]
        ks = [k for k,(J,EE,I,A) in enumerate(cons) if J==P and EE==E and I==Q and A in zs]
        if len(ks) != len(zs):
            allk = [(k,cons[k]) for k in cpairs[frozenset((i,j))]]
            d = min((float(nrm([x-y for x,y in zip(U[(P,a)],U[(Q,b)])])),a,b) for a in range(3) for b in range(3))
            print(i,j,'plane',(P,E),'zeros',zs,'cons',allk,'closest verts',d)
# extra data for the generator: numeric values of cross components for circle transfers
pickle.dump({'U': {k: [float(x) for x in v] for k, v in U.items()}}, open('uvec.pkl', 'wb'))
