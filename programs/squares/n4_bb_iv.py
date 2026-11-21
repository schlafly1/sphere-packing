# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Interval-hardened n4_bb (eta B&B). Every KILL is now proved in mpmath interval arithmetic:
 - motions(): per-square motion budgets computed in iv with hw = max(c-lo, hi-c) (float midpoint c), upper endpoints.
 - cap / minpair: centre-distance tests via cosines in iv (no acos needed): arccos(x) < X  <=>  x > cos X.
 - cheb_test (pair overlap): float search proposes witness points p; a kill is accepted only if, in iv,
   (p.N_e)/|p| > sin(min(s,pi/2)) for all 8 edge normals N_e (computed in iv from iv frames at the float centre).
 - PairTable disabled (USE_TABLE=0): table kills were float-only.
 - domain(): lower endpoints rounded down, upper endpoints rounded up by 1e-12 (covers true 2r, pi, 2pi, pi/2, Tammes).
 Non-kill decisions ('free', splitting choice) never discard a box (a box with all pairs free is a FEASIBLE survivor),
 so they need no hardening.  RT = float(RS)+eta is treated as an exact rational test radius; the theorem is R_opt < RT.
usage: python n4_bb_iv.py eta workers [nsplit]   (checkpoint n4_bb_iv_ckpt_eta*.json)"""
import os, sys
os.environ['USE_TABLE'] = '0'
import numpy as np, itertools
from mpmath import iv, mpf
import n4_bb as B, n4_far as F
iv.prec = 60
PI = iv.pi
def I(x): return iv.mpf(float(x))
def up(x): return float(np.nextafter(float(x.b), np.inf))
def dn(x): return float(np.nextafter(float(x.a), -np.inf))
def Rz(a): c, s = iv.cos(a), iv.sin(a); return [[c, -s, 0], [s, c, 0], [0, 0, 1]]
def Ry(a): c, s = iv.cos(a), iv.sin(a); return [[c, 0, s], [0, 1, 0], [-s, 0, c]]
def mm(A, Bm): return [[sum((A[i][k]*Bm[k][j] for k in range(3)), iv.mpf(0)) for j in range(3)] for i in range(3)]
def ivframe(k, c):
    c = [I(x) for x in c]
    if k == 0: return Rz(c[1])
    if k == 1: return mm(Ry(c[0]), Rz(c[2]))
    t, p, s = c[3*k-3], c[3*k-2], c[3*k-1]; return mm(mm(Rz(p), Ry(t)), Rz(s))
def col(Mx, j): return [Mx[i][j] for i in range(3)]
def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def ivsmax(lo, hi):
    lo, hi = max(lo, 0.), min(hi, np.pi)
    if lo <= np.pi/2 + 1e-9 and hi >= np.pi/2 - 1e-9: return iv.mpf(1)
    return iv.mpf([0, max(up(iv.sin(I(lo))), up(iv.sin(I(hi))))])
def ivmotions(box, RT):
    c = (box[:,0]+box[:,1])/2
    hw = [iv.mpf(max(up(I(c[i])-I(box[i,0])), up(I(box[i,1])-I(c[i])))) for i in range(9)]
    sR = iv.sin(I(RT)); cm = [iv.mpf(0), hw[0]]; sm = [hw[1]*sR, hw[0]+hw[2]*sR]
    for k in (2, 3):
        t, p, q = 3*k-3, 3*k-2, 3*k-1; lo, hi = box[t]
        cm.append(hw[t] + hw[p]*ivsmax(lo, hi)); sm.append(hw[t] + hw[p]*ivsmax(lo-RT, hi+RT) + hw[q]*sR)
    return [up(x) for x in cm], [up(x) for x in sm]          # rigorous upper bounds (floats, rounded up by iv)
B.motions = ivmotions
_fl_motions = None
def iv_close(box, i, j, RT, X):
    """prove arccos(Ci.Cj) + cm_i + cm_j < X  (centre distance upper bound below X)"""
    c = (box[:,0]+box[:,1])/2; cm, _ = ivmotions(box, RT)
    Ci, Cj = col(ivframe(i, c), 2), col(ivframe(j, c), 2)
    # X given as (cosX, sinX, X_lower_float); need cos(X - u) with u = cm_i+cm_j, valid if u < X (all in [0,pi])
    cX, sX, Xlo = X; u = I(cm[i]) + I(cm[j])
    if not up(u) < Xlo: return False
    cY = cX*iv.cos(u) + sX*iv.sin(u)
    return dn(dot(Ci, Cj)) > up(cY)
def r2iv(RT):
    t2 = iv.tan(I(RT))**2/2                     # tan^2(r), r = inscribed radius;  r2 = 2r
    cX = (1 - t2)/(1 + t2); sX = 2*iv.sqrt(t2)/(1 + t2)
    return (cX, sX, 2*np.arctan(np.tan(RT)/np.sqrt(2)) - 1e-9)
def thiv(x): return (iv.cos(I(x)), iv.sin(I(x)), float(x) - 1e-15)
# --- interval-verified Chebyshev overlap witness
_V = None
def ivNl(RT):
    sR, cR = iv.sin(I(RT)), iv.cos(I(RT))
    V = [[sR*iv.cos(k*PI/2), sR*iv.sin(k*PI/2), cR] for k in range(4)]
    out = []
    for k in range(4):
        a, b = V[k], V[(k+1) % 4]
        n = [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]; nn = iv.sqrt(dot(n, n))
        out.append([x/nn for x in n])
    return out
_NL = {}
CUR = {}
def cheb_iv(Fi, Fj, R, si, sj):
    """float proposal + iv verification. Frames Fi,Fj (float) are re-derived in iv from CUR['c'] and CUR['ij']."""
    V = np.array([[np.sin(R)*np.cos(k*np.pi/2), np.sin(R)*np.sin(k*np.pi/2), np.cos(R)] for k in range(4)])
    Nl = np.cross(V, np.roll(V, -1, 0)); Nl /= np.linalg.norm(Nl, axis=1)[:,None]
    N = np.vstack([Nl @ Fi.T, Nl @ Fj.T]); T, P = F._TR, F._PR
    a, b, c = N[T[:,0]], N[T[:,1]], N[T[:,2]]
    p = np.cross(a-b, a-c); nn = np.linalg.norm(p, axis=1); p = p[nn > 1e-12]/nn[nn > 1e-12,None]
    q = N[P[:,0]] + N[P[:,1]]; q = q[np.linalg.norm(q,axis=1) > 1e-12]; q /= np.linalg.norm(q,axis=1)[:,None]
    p = np.vstack([p, -p, q, N, Fi[:,2], Fj[:,2]])
    m = p @ N.T
    ok = (m[:, :4] > np.sin(min(si, np.pi/2)) + 1e-12).all(1) & (m[:, 4:] > np.sin(min(sj, np.pi/2)) + 1e-12).all(1)
    cand = np.where(ok)[0]
    if len(cand) == 0: return False
    key = CUR.get('key')
    if key is None: return False                        # no iv frame context: refuse (sound)
    box, i, j = key
    if R not in _NL: _NL[R] = ivNl(R)
    nl = _NL[R]; c0 = (box[:,0]+box[:,1])/2; Fi_, Fj_ = ivframe(i, c0), ivframe(j, c0)
    NI = [[dot(nl[e], [Fi_[r][0], Fi_[r][1], Fi_[r][2]]) for r in range(3)] for e in range(4)]   # N = Nl F^T
    NJ = [[dot(nl[e], [Fj_[r][0], Fj_[r][1], Fj_[r][2]]) for r in range(3)] for e in range(4)]
    thi = up(iv.sin(I(min(si, np.pi/2)))); thj = up(iv.sin(I(min(sj, np.pi/2))))
    best = cand[np.argsort(-np.minimum(m[cand,:4].min(1)-np.sin(min(si,np.pi/2)), m[cand,4:].min(1)-np.sin(min(sj,np.pi/2))))][:3]
    for idx in best:
        pv = [I(x) for x in p[idx]]; pn = iv.sqrt(dot(pv, pv))
        if all(dn(dot(pv, n)/pn) > thi for n in NI) and all(dn(dot(pv, n)/pn) > thj for n in NJ): return True
    return False
F.cheb_test = cheb_iv
STATS = {'iv_reject': 0}
def pair_verdict(box, i, j, RT, r2, T):
    c = (box[:,0]+box[:,1])/2; cm, sm = ivmotions(box, RT); Fi, Fj = B.frame(i, c), B.frame(j, c)
    d = np.arccos(np.clip(Fi[:,2]@Fj[:,2], -1, 1))
    if d + cm[i] + cm[j] < r2 - 1e-12:
        if iv_close(box, i, j, RT, r2iv(RT)): return 'overlap'
        STATS['iv_reject'] += 1
    if d - cm[i] - cm[j] > 2*RT: return 'free'                  # non-kill (never discards a box)
    CUR['key'] = (box, i, j)
    if F.cheb_test(Fi, Fj, RT, sm[i], sm[j]): return 'overlap'
    if B.NP.separation(Fi, Fj, RT) > sm[i] + sm[j] + 1e-12: return 'free'
    return None
B.pair_verdict = pair_verdict
def dies(box, RT, r2):
    c = (box[:,0]+box[:,1])/2; cm, sm = ivmotions(box, RT)
    Fs = [B.frame(k, c) for k in range(4)]; C = [f[:,2] for f in Fs]; D = {}
    R2 = None
    for i, j in itertools.combinations(range(4), 2):
        d = np.arccos(np.clip(C[i]@C[j], -1, 1)); D[i,j] = (d - cm[i] - cm[j], d + cm[i] + cm[j])
        if D[i,j][1] < r2 - 1e-12:
            R2 = R2 or r2iv(RT)
            if iv_close(box, i, j, RT, R2): return 'cap'
            STATS['iv_reject'] += 1
        if (i, j) != (0, 1) and D[i,j][1] < box[0,0] - 1e-12:
            if iv_close(box, i, j, RT, thiv(box[0,0])): return 'minpair'
            STATS['iv_reject'] += 1
    amb = []
    for (i, j) in sorted(D, key=lambda p: D[p][0]):
        if D[i,j][0] > 2*RT: continue
        CUR['key'] = (box, i, j)
        if F.cheb_test(Fs[i], Fs[j], RT, sm[i], sm[j]): return 'overlap'
        if B.NP.separation(Fs[i], Fs[j], RT) > sm[i] + sm[j] + 1e-12: continue
        amb.append((i, j))
    for (i, j) in list(amb):
        if B.PDEPTH <= 0: break
        v = B.pair_refine(box, i, j, RT, r2, None, B.PDEPTH)
        if v == 'overlap': return 'pairref'
        if v == 'free': amb.remove((i, j))
    B.LAST_AMB[:] = amb
    return None
B.dies = dies
_dom = B.domain
def domain(RT):
    d = _dom(RT).copy(); d[:,0] = np.where(d[:,0] > 0, d[:,0] - 1e-12, d[:,0]); d[:,1] += 1e-12; return d
B.domain = domain
def work(args):
    r = B.work(args)
    return r + (dict(STATS),)
def chunks(eta, nsplit):
    RT = B.RS + eta; bs = [domain(RT)]
    for _ in range(nsplit): bs = [h for b in bs for h in B.split(b, RT)]
    return bs
if __name__ == '__main__':
    import json, time
    from multiprocessing import Pool
    eta = float(sys.argv[1]); Wk = int(sys.argv[2]); nsplit = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    maxnodes = int(os.environ.get('MAXNODES', 5*10**6)); tag = f'eta{eta:g}'; ck = f'n4_bb_iv_ckpt_{tag}.json'
    st = json.load(open(ck)) if os.path.exists(ck) else dict(done=[], nodes=0, survivors=[], why={}, iv_reject=0)
    Bs = chunks(eta, nsplit); done = set(st['done']); todo = [(i, b, eta, maxnodes) for i, b in enumerate(Bs) if i not in done]
    print(f'{tag} [interval]: {len(Bs)} chunks, {len(todo)} todo', flush=True); t0 = last = time.time()
    with Pool(Wk) as pool:
        for n, (i, nodes, surv, why, ss) in enumerate(pool.imap_unordered(work, todo)):
            st['done'].append(i); st['nodes'] += nodes; st['survivors'] += [[i, s_] for s_ in surv]
            for k, v in why.items(): st['why'][k] = st['why'].get(k, 0) + v
            st['iv_reject_cum_worker_max'] = max(st.get('iv_reject_cum_worker_max', 0), ss['iv_reject'])
            if time.time() - last > 60 or n == len(todo) - 1:
                json.dump(st, open(ck+'.tmp','w')); os.replace(ck+'.tmp', ck); last = time.time(); el = last - t0
                w = {k: v for k, v in st['why'].items() if not k.startswith('cg')}
                print(f'{len(st["done"])}/{len(Bs)} nodes={st["nodes"]} surv={len(st["survivors"])} why={w} el={el:.0f}s eta={el/(n+1)*(len(todo)-n-1):.0f}s', flush=True)
    res = dict(eta=eta, RT=B.RS+eta, interval=True, chunks=len(Bs), nodes=st['nodes'], survivors=len(st['survivors']), why=st['why'],
               conclusion='R_opt < RT (interval-certified)' if not st['survivors'] else 'survivors present')
    json.dump(res, open(f'n4_bb_iv_result_{tag}.json','w'), indent=1); print(res, flush=True)
