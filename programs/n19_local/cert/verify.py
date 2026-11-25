# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Interval (arb) certificate that the N=19 packing is a strict local maximum of theta modulo SO(3).
Sections: (a) Krawczyk for the branch-(0,0,0) KKT system; (b) modeling inclusions on a box U, feasibility of x*,
coincidences; (c) multipliers > 0 and LICQ for all 8 branches; (d) SOSC on the 1-dim critical cone for all 8 branches."""
import json, time, itertools, sys
from model import *
ctx.prec = 450
T0 = time.time(); LOG = []
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.append(s)
OK = True
def check(cond, msg):
    global OK
    if not cond: OK = False; log('FAIL:', msg)
    return cond
D = json.load(open('data.json')); C = Cert(D); X0 = json.load(open('xtilde.json'))
xt = [arb(v) for v in X0['x']]; lt = [arb(v) for v in X0['lam']]
B0 = (0, 0, 0); cons0 = C.cons(B0); nc = len(cons0); n = NV + nc
log('variables', NV, 'constraints', nc, 'KKT size', n)
# ---------------- (a) Krawczyk ----------------
r = arb('1e-60')
zt = xt + lt
Zbox = [arb(z.mid(), r) for z in zt]
F, _ = C.kkt(cons0, zt[:NV], zt[NV:], need_jac=False)
_, _, JX = C.kkt(cons0, Zbox[:NV], Zbox[NV:])
Jm = JX.mid()
Yi = Jm.inv(); Y = Yi.mid()
YF = Y * arb_mat([[f] for f in F])
M = arb_mat(n, n, [ONE if i == j else ZERO for i in range(n) for j in range(n)]) - Y * JX
dZ = arb_mat([[Zbox[k] - zt[k]] for k in range(n)])
K = arb_mat([[zt[k]] for k in range(n)]) - YF + M * dZ
worst = max(float((K[k, 0] - zt[k]).abs_upper() / r) for k in range(n))
normM = max(sum(float(M[i, j].abs_upper()) for j in range(n)) for i in range(n))
inside = all((K[k, 0] - zt[k]).abs_upper() < r for k in range(n))
log('(a) Krawczyk: box radius 1e-60, ||I-YJ(X)||_inf <= %.3e, max |K-xt|/r = %.3e, K inside int(X): %s' % (normM, worst, inside))
check(inside, 'Krawczyk inclusion')
Zs = [K[k, 0] for k in range(n)]           # enclosure of the unique exact KKT point
xs, ls0 = Zs[:NV], Zs[NV:]
u = xs[0]; ce = (3 * u * u + 2 * u) / (3 * u * u + 2 * u + 1); cth = ce / (1 + ce); th = cth.acos() * 180 / arb.pi()
log('theta* (deg) in', th.str(80)); log('edge cosine in', ce.str(80)); log('cos theta* in', cth.str(80)); log('u* in', u.str(60))
log('(a) time %.1fs' % (time.time() - T0))
# ---------------- (c),(d) all 8 branches ----------------
grad_f = [ONE] + [ZERO] * (NV - 1)
lam_report = {}
for br in itertools.product(range(2), repeat=3):
    cons = C.cons(br); Js = C.jets(cons, xs)
    G = arb_mat(nc, NV)
    for k, (gl, h) in enumerate(Js):
        for a, ga in enumerate(gl): G[k, ga] = h.g[a]
    # multipliers: G^T lam = grad f (61 eqs, 60 unknowns; consistent by the row-space argument). Drop equation `drop`.
    drop = NV - 1
    rows = [g for g in range(NV) if g != drop]
    A = arb_mat([[G[k, g] for k in range(nc)] for g in rows]); b = arb_mat([[grad_f[g]] for g in rows])
    try: lam = A.solve(b)
    except Exception as e: check(False, 'LICQ/solve failed branch %s: %s' % (br, e)); continue
    lam = [lam[k, 0] for k in range(nc)]
    if br == B0:  # compare with Krawczyk multipliers
        check(all(lam[k].overlaps(ls0[k]) for k in range(nc)), 'branch 0 multipliers consistent')
    resid = sum((G[k, drop] * lam[k] for k in range(nc)), ZERO) - grad_f[drop]
    lmin = min(lam, key=lambda z: z.lower()).lower()
    pos = all(l > 0 for l in lam)
    # LICQ: A nonsingular (solve succeeded) => the 60 gradient rows restricted to `rows` are independent.
    # critical cone: G d = 0 (gauge already removed). d_u = 0 forced; set d_k = 1 for pivot k, solve the rest.
    piv = NV - 1; oth = [g for g in range(NV) if g != piv]
    Ad = arb_mat([[G[k, g] for g in oth] for k in range(nc)]); bd = arb_mat([[-G[k, piv]] for k in range(nc)])
    dd = Ad.solve(bd); d = [None] * NV
    for t, g in enumerate(oth): d[g] = dd[t, 0]
    d[piv] = ONE
    q = ZERO
    for k, (gl, h) in enumerate(Js):
        s = ZERO
        for a, ga in enumerate(gl):
            for b2, gb in enumerate(gl): s += d[ga] * h.H[a][b2] * d[gb]
        q += lam[k] * s
    nd2 = sum((di * di for di in d), ZERO)
    if br == B0: d0 = d
    check(all(d[g].overlaps(d0[g]) for g in range(NV)), 'same flex direction branch %s' % (br,))
    log('branch %s: min lambda >= %s, all lambda>0: %s, dropped-eq residual %s, d_u = %s, sum lam d^T H_h d / |d|^2 = %s' % (
        br, arb(lmin).str(6), pos, resid.str(3), d[0].str(3), (q / nd2).str(12)))
    check(pos, 'lambda>0 branch %s' % (br,)); check(resid.contains(0), 'consistency branch %s' % (br,))
    check(q < 0, 'SOSC branch %s' % (br,))
    lam_report[str(br)] = dict(lam_min=arb(lmin).str(8), q=(q / nd2).str(15))
log('(c,d) time %.1fs' % (time.time() - T0))
# ---------------- (b) modeling inclusions on U, feasibility, coincidences ----------------
rho = arb('2e-4')
xU = [arb(xs[k].mid(), rho) for k in range(NV)]
XU = C.verts(xU); XS = C.verts(xs)
def side_out(Xv, j, e):   # sign s with s*det(p,q,x) > 0 outside edge e of triangle j  (third vertex inside)
    p, q, r3 = Xv[j][(e + 1) % 3], Xv[j][(e + 2) % 3], Xv[j][e]
    dv = det3(p, q, r3); assert dv < 0 or dv > 0
    return -1 if dv > 0 else 1
def outv(Xv, j, e, v, s):
    return det3(Xv[j][(e + 1) % 3], Xv[j][(e + 2) % 3], v) * s
nfail = 0
# (b1) vertex-on-edge constraints are necessary on U: the vertex is strictly inside the other two edge half-spaces of j
cnt = 0
for (i, a, j, e, sg) in D['ve']:
    check(sg == side_out(XS, j, e), 'sign convention ve')
    for e2 in range(3):
        if e2 == e: continue
        s2 = side_out(XS, j, e2)
        ok = outv(XU, j, e2, XU[i][a], s2) < 0; cnt += 1
        check(ok, 've necessity (%d,%d,%d,%d) other edge %d' % (i, a, j, e, e2))
log('(b1) %d strict inside-half-space inequalities on U for the 45 vertex-on-edge constraints' % cnt)
# (b2) vertex-vertex disjunction is necessary on U (segment-crossing lemma in the gnomonic chart centered at the contact)
for o in D['disj']:
    (Qa, va, Pa, ea, sa), (Qb, vb, Pb, eb, sb) = o
    # option 0: vertex va of Qa outside edge ea of Pa ; option 1: vertex vb of Qb outside edge eb of Pb ; Qa=Pb, Pa=Qb
    check(Qa == Pb and Pa == Qb, 'vv structure')
    # endpoints: edge ea of Pa has endpoints vb (shared vertex of Pa) and a1 ; edge eb of Pb has endpoints va and b1
    endsA = [(ea + 1) % 3, (ea + 2) % 3]; endsB = [(eb + 1) % 3, (eb + 2) % 3]
    check(vb in endsA and va in endsB, 'vv: shared vertices are endpoints of the pencil edges')
    a1 = [k for k in endsA if k != vb][0]; b1 = [k for k in endsB if k != va][0]
    # A := triangle Pa (apex vb, edge to a1), B := triangle Qa = Pb (apex va, edge to b1)
    c1 = outv(XU, Pa, ea, XU[Qa][b1], sa) > 0     # b1 strictly on the non-A side of line(E_A)
    c2 = outv(XU, Pb, eb, XU[Pa][a1], sb) > 0     # a1 strictly on the non-B side of line(E_B)
    h = [float(z.mid()) for z in XS[Pa][vb]]; hv = [fq(z) for z in h]
    c3 = all(dot(hv, XU[T][k]) > 0 for (T, k) in ((Pa, vb), (Pa, a1), (Qa, va), (Qa, b1)))
    log('(b2) vv pair (%d,%d): b1 strictly outside E_A: %s, a1 strictly outside E_B: %s, 4 points in open hemisphere: %s' % (Pa, Qa, c1, c2, c3))
    check(c1 and c2 and c3, 'vv necessity')
# (b3) non-active pairs strictly separated on U by fixed rational normals
mn = None
for p in D['nonactive']:
    nv = [fq(z) for z in p['n']]
    vals = [dot(nv, XU[p['i']][k]) for k in range(3)] + [-dot(nv, XU[p['j']][k]) for k in range(3)]
    ok = all(v > 0 for v in vals); check(ok, 'non-active pair %d-%d' % (p['i'], p['j']))
    lo = min(v.lower() for v in vals); mn = lo if mn is None or lo < mn else mn
log('(b3) all %d non-active pairs strictly separated on U (min lower bound of unnormalized margins %s)' % (len(D['nonactive']), arb(mn).str(5)))
# (b4) coincidences: vv pairs and shared edges (third-circle lemma), on U for the vv pairs (Z_0 = Z_b) and at x*
vemap = {}
for (i, a, j, e, sg) in D['ve']: vemap.setdefault((i, a), set()).add((j, e))
def third_circle(Xv, P, p, Q, q, own):
    """find circle (m,e) containing both vertex p of P and q of Q via ve constraints, transversal to plane `own`
    (normal vector), with the two vertices on the same side (positive dot)."""
    for (m, e) in vemap.get((P, p), set()) & vemap.get((Q, q), set()):
        nm = cross(Xv[m][(e + 1) % 3], Xv[m][(e + 2) % 3]); cr = cross(nm, own)
        trans = any(c > 0 or c < 0 for c in cr)
        same = dot(Xv[P][p], Xv[Q][q]) > 0
        if trans and same: return (m, e)
    return None
for o in D['disj']:
    (Qa, va, Pa, ea, sa), (Qb, vb, Pb, eb, sb) = o
    for nm, Xv in (('U', XU), ('x*', XS)):
        own = cross(Xv[Pa][(ea + 1) % 3], Xv[Pa][(ea + 2) % 3])
        tc = third_circle(Xv, Pa, vb, Qa, va, own)
        check(tc is not None, 'vv coincidence lemma %s (option-0 plane)' % nm)
        own1 = cross(Xv[Pb][(eb + 1) % 3], Xv[Pb][(eb + 2) % 3])
        tc1 = third_circle(Xv, Pa, vb, Qa, va, own1)
        check(tc1 is not None, 'vv coincidence lemma %s (option-1 plane)' % nm)
    log('(b4) vv pair (%d,%d): vertices %d.%d and %d.%d lie on circle of edge %s and on either option plane (both transversal on U) => equal on Z_0 and on Z_b; both options vanish' % (Pa, Qa, Pa, vb, Qa, va, tc))
for k, t in enumerate(C.sh):
    nstar = C.normal(k, xs)
    i, j = t['i'], t['j']; done = None
    for m in range(2):
        tc = third_circle(XS, i, t['ai'][m], j, t['bj'][m], nstar)
        if tc: done = (m, tc); break
    check(done is not None, 'shared edge coincidence (third circle)')
    m, tc = done; mo = 1 - m
    # the other pair of endpoints: both on the n* plane, same edge length from the common vertex; same side test
    P = XS[i][t['ai'][m]]; A1 = XS[i][t['ai'][mo]]; B1 = XS[j][t['bj'][mo]]
    nA = dot(A1, A1).sqrt(); nB = dot(B1, B1).sqrt(); nP = dot(P, P).sqrt()
    cAB = dot(A1, B1) / (nA * nB); ce2 = 2 * ce * ce - 1
    check(cAB > ce2 + arb('0.5') * (1 - ce2), 'shared edge second vertex same side')
    log('(b4) shared edge %d-%d: vertices %d.%d=%d.%d via circle %s; other ends equal since cos(A1,B1) in %s > cos(2*edge) = %s' % (
        i, j, i, t['ai'][m], j, t['bj'][m], tc, cAB.str(8), ce2.str(8)))
# (b5) x* is a packing: separating planes for the 36 active pairs with strict signs for the non-incident vertices
act_ok = 0
from collections import defaultdict
bypair = defaultdict(list)
for (i, a, j, e, sg) in D['ve']: bypair[tuple(sorted((i, j)))].append((i, a, j, e, sg))
for pr, L in bypair.items():
    if len(L) == 1:
        (i, a, j, e, sg) = L[0]
        oth = [k for k in range(3) if k != a]
        ok = all(outv(XS, j, e, XS[i][k], sg) > 0 for k in oth) and outv(XS, j, e, XS[j][e], sg) < 0
    else:
        (i, a, j, e, sg), (i2, a2, j2, e2, sg2) = L
        if i2 == j and j2 == i:   # mutual: vertex a of i on edge e of j, vertex a2 of j on edge e2 of i
            ok = (a2 in ((e + 1) % 3, (e + 2) % 3)) and (a in ((e2 + 1) % 3, (e2 + 2) % 3))
            ok = ok and any(c > 0 or c < 0 for c in cross(XS[i][a], XS[j][a2]))      # two distinct points => same circle
            ok = ok and outv(XS, j, e, XS[i][e2], sg) > 0 and outv(XS, j, e, XS[j][e], sg) < 0
        else:                       # two vertices of i on edge e of j
            ok = (j == j2 and e == e2) and outv(XS, j, e, XS[i][3 - a - a2], sg) > 0 and outv(XS, j, e, XS[j][e], sg) < 0
    check(ok, 'active pair %s separated at x*' % (pr,)); act_ok += ok
for k, t in enumerate(C.sh):
    nstar = C.normal(k, xs)
    ok = dot(nstar, XS[t['i']][3 - sum(t['ai'])]) > 0 and dot(nstar, XS[t['j']][3 - sum(t['bj'])]) < 0
    check(ok, 'shared pair separated at x*'); act_ok += ok
for o in D['disj']:
    (Qa, va, Pa, ea, sa) = o[0]
    ok = all(outv(XS, Pa, ea, XS[Qa][k], sa) > 0 for k in range(3) if k != va) and outv(XS, Pa, ea, XS[Pa][ea], sa) < 0
    check(ok, 'vv pair separated at x*'); act_ok += ok
log('(b5) %d of 36 active pairs certified separated at x* (touching vertices lie on the plane by the exact equations)' % act_ok)
log('TOTAL time %.1fs' % (time.time() - T0))
log('ALL CHECKS PASSED' if OK else 'SOME CHECK FAILED')
json.dump(dict(ok=OK, theta_deg=th.str(80), edge_cos=ce.str(80), cos_theta=cth.str(80), branches=lam_report, log=LOG), open('cert_result.json', 'w'), indent=1)
