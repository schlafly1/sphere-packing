# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""N=4 squares: redesigned global branch-and-bound (centre-pinned gauge + centre-distance reductions).
Test radius RT = R* + eta.  WLOG (relabel) pair (0,1) is a closest pair of centres: d01 = min_ij d_ij.
Gauge: c0 = north pole, c1 on meridian phi=0 (theta1 = d01).  Mirror y->-y fixes c0,c1 => phi2 in [0,pi].
Variables v = [theta1, psi0, psi1, theta2, phi2, psi2, theta3, phi3, psi3]; spins mod 90 deg.
Square k frame: k=0 Rz(psi0); k=1 Ry(theta1)Rz(psi1); k=2,3 Rz(phi)Ry(theta)Rz(psi); local vertices at azimuth
0,90,180,270 at radius RT.
Facts used (all sound):
 (A) inscribed cap radius r: tan r = tan RT / sqrt2; disjoint interiors => d_ij >= 2r.
 (B) Tammes N=4: some d_ij <= arccos(-1/3) => theta1 = d01 <= 109.4712 deg.
 (C) d01 minimal => every d_ij >= d01: d_ij_hi < theta1_lo kills the box.
 (D) pair overlap certificate (n4_far.cheb_test): a point at signed distance > s_i (s_j) inside every edge circle of
     square i (j) remains a common interior point under motions bounded by s.  Per-axis motion bounds:
     dtheta -> <= hw;  dphi -> <= hw (rotation about z);  dpsi -> <= hw*sin(RT) (points within RT of spin axis).
     Bounds add because each frame is a product of elementary rotations.
Boxes are never dropped silently: boxes reaching MINW or the node cap become explicit survivors.
usage: python n4_bb.py eta workers [nsplit]"""
import numpy as np, json, sys, os, time, itertools
from multiprocessing import Pool
import n4_far as F, n4_pair as NP
TABLE = {}
USE_TABLE = os.environ.get('USE_TABLE', '1') == '1'
RS = F.RS; TAMMES = np.arccos(-1/3) + 1e-12; MINW = 1e-6
def frame(k, c):
    if k == 0: return F.Rz(c[1])
    if k == 1: return F.Ry(c[0]) @ F.Rz(c[2])
    t, p, s = c[3*k-3], c[3*k-2], c[3*k-1]; return F.Rz(p) @ F.Ry(t) @ F.Rz(s)
def domain(RT):
    r = np.arctan(np.tan(RT)/np.sqrt(2))
    return np.array([[2*r, TAMMES], [0, np.pi/2], [0, np.pi/2], [2*r, np.pi], [0, np.pi], [0, np.pi/2], [2*r, np.pi], [0, 2*np.pi], [0, np.pi/2]])
def smax(lo, hi):
    """max of sin over [lo,hi] intersected with [0,pi]"""
    lo, hi = max(lo, 0.), min(hi, np.pi)
    return 1.0 if lo <= np.pi/2 <= hi else max(np.sin(lo), np.sin(hi))
def motions(box, RT):
    """Sound per-square bounds: cm = max centre displacement, sm = max vertex displacement over the box.
    Rz(dphi) moves a point at colatitude a by <= |dphi| sin a; centre colat in [tlo,thi], vertex colat in [tlo-R,thi+R]."""
    hw = (box[:,1]-box[:,0])/2; sR = np.sin(RT); cm = [0., hw[0]]; sm = [hw[1]*sR, hw[0]+hw[2]*sR]
    for k in (2, 3):
        t, p, q = 3*k-3, 3*k-2, 3*k-1; lo, hi = box[t]
        cm.append(hw[t] + hw[p]*smax(lo, hi)); sm.append(hw[t] + hw[p]*smax(lo-RT, hi+RT) + hw[q]*sR)
    return cm, sm
PDEPTH = int(os.environ.get('PDEPTH', 4))
def pair_verdict(box, i, j, RT, r2, T):
    """'overlap' / 'free' / None for pair (i,j) over the whole box, at the box's own resolution."""
    c = (box[:,0]+box[:,1])/2; cm, sm = motions(box, RT); Fi, Fj = frame(i, c), frame(j, c)
    d = np.arccos(np.clip(Fi[:,2]@Fj[:,2], -1, 1))
    if d + cm[i] + cm[j] < r2 - 1e-12: return 'overlap'
    if d - cm[i] - cm[j] > 2*RT: return 'free'
    if T is not None:
        k = T.classify(Fi, Fj, sm[i], sm[j])
        if k: return k
    if F.cheb_test(Fi, Fj, RT, sm[i], sm[j]): return 'overlap'
    if NP.separation(Fi, Fj, RT) > sm[i] + sm[j] + 1e-12: return 'free'
    return None
def pair_refine(box, i, j, RT, r2, T, depth):
    """Sound pair-local refinement: bisect only the variables of squares i,j (the pair's geometry depends on nothing
    else).  Returns 'overlap' iff every leaf overlaps, 'free' iff every leaf is free, else None."""
    v = pair_verdict(box, i, j, RT, r2, T)
    if v or depth == 0: return v
    sR = np.sin(RT); idx = sorted(set(VARS[i]) | set(VARS[j])); w = (box[:,1]-box[:,0]) * np.array([1, sR, sR, 1, 1, sR, 1, 1, sR])
    dd = idx[int(np.argmax(w[idx]))]; m = box[dd].mean(); b1, b2 = box.copy(), box.copy(); b1[dd,1] = m; b2[dd,0] = m
    v1 = pair_refine(b1, i, j, RT, r2, T, depth-1)
    if v1 is None: return None
    v2 = pair_refine(b2, i, j, RT, r2, T, depth-1)
    return v1 if v1 == v2 else None
def dies(box, RT, r2):
    c = (box[:,0]+box[:,1])/2; cm, sm = motions(box, RT)
    Fs = [frame(k, c) for k in range(4)]; C = [f[:,2] for f in Fs]; D = {}
    for i, j in itertools.combinations(range(4), 2):
        d = np.arccos(np.clip(C[i]@C[j], -1, 1)); D[i,j] = (d - cm[i] - cm[j], d + cm[i] + cm[j])
        if D[i,j][1] < r2 - 1e-12: return 'cap'
        if (i, j) != (0, 1) and D[i,j][1] < box[0,0] - 1e-12: return 'minpair'
    T = TABLE.get(RT); amb = []
    for (i, j) in sorted(D, key=lambda p: D[p][0]):
        if D[i,j][0] > 2*RT: continue                        # centres too far apart to touch: free
        if T is not None:
            k = T.classify(Fs[i], Fs[j], sm[i], sm[j])       # pair-table lookup (grid offset added to budget)
            if k == 'overlap': return 'overlap'
            if k == 'free': continue
        if F.cheb_test(Fs[i], Fs[j], RT, sm[i], sm[j]): return 'overlap'      # exact pose fallback
        if NP.separation(Fs[i], Fs[j], RT) > sm[i] + sm[j] + 1e-12: continue  # certainly disjoint
        amb.append((i, j))
    for (i, j) in list(amb):                                  # pair-local refinement of undecided pairs
        if PDEPTH <= 0: break
        v = pair_refine(box, i, j, RT, r2, T, PDEPTH)
        if v == 'overlap': return 'pairref'
        if v == 'free': amb.remove((i, j))
    LAST_AMB[:] = amb                                         # contact graph of possibly-touching pairs
    return None
LAST_AMB = []
VARS = {0: [1], 1: [0, 2], 2: [3, 4, 5], 3: [6, 7, 8]}
def split(b, RT, amb=None):
    sR = np.sin(RT); w = (b[:,1]-b[:,0]) * np.array([1, sR, sR, 1, 1, sR, 1, 1, sR])
    if amb:   # contact-graph driven: only split variables of squares in possibly-touching pairs
        sel = sorted({v for p in amb for k in p for v in VARS[k]}); mask = np.zeros(9); mask[sel] = 1; w = w*mask
    d = int(np.argmax(w)); m = b[d].mean(); b1, b2 = b.copy(), b.copy(); b1[d,1] = m; b2[d,0] = m; return b1, b2
def work(args):
    idx, box, eta, maxnodes = args
    RT = RS + eta; r2 = 2*np.arctan(np.tan(RT)/np.sqrt(2)); st = [box]; nodes = 0; surv = []; why = {}
    if USE_TABLE and RT not in TABLE: TABLE[RT] = NP.PairTable(RT)
    while st:
        b = st.pop(); nodes += 1; k = dies(b, RT, r2)
        if k: why[k] = why.get(k, 0) + 1; continue
        amb = list(LAST_AMB)
        if not amb: why['FEASIBLE'] = why.get('FEASIBLE', 0) + 1; surv.append(b.tolist()); continue   # all pairs certified disjoint
        if (b[:,1]-b[:,0]).max() < MINW or nodes > maxnodes: surv.append(b.tolist()); continue
        if nodes % 1000 == 0:   # contact-graph statistics (sampled)
            key = 'cg' + ''.join(f'{i}{j}' for i, j in sorted(amb)); why[key] = why.get(key, 0) + 1
        st += list(split(b, RT, amb))
    return idx, nodes, surv, why
def chunks(eta, nsplit):
    RT = RS + eta; bs = [domain(RT)]
    for _ in range(nsplit): bs = [h for b in bs for h in split(b, RT)]
    return bs
if __name__ == '__main__':
    eta = float(sys.argv[1]); Wk = int(sys.argv[2]); nsplit = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    maxnodes = int(os.environ.get('MAXNODES', 5*10**6)); tag = f'eta{eta:g}'; ck = f'n4_bb_ckpt_{tag}.json'
    st = json.load(open(ck)) if os.path.exists(ck) else dict(done=[], nodes=0, survivors=[], why={})
    B = chunks(eta, nsplit); done = set(st['done']); todo = [(i, b, eta, maxnodes) for i, b in enumerate(B) if i not in done]
    print(f'{tag}: {len(B)} chunks, {len(todo)} todo', flush=True); t0 = last = time.time()
    with Pool(Wk) as pool:
        for n, (i, nodes, surv, why) in enumerate(pool.imap_unordered(work, todo)):
            st['done'].append(i); st['nodes'] += nodes; st['survivors'] += surv
            for k, v in why.items(): st['why'][k] = st['why'].get(k, 0) + v
            if time.time() - last > 60 or n == len(todo) - 1:
                json.dump(st, open(ck+'.tmp','w')); os.replace(ck+'.tmp', ck); last = time.time(); el = last - t0
                print(f'{len(st["done"])}/{len(B)} nodes={st["nodes"]} surv={len(st["survivors"])} why={st["why"]} el={el:.0f}s eta={el/(n+1)*(len(todo)-n-1):.0f}s', flush=True)
    res = dict(eta=eta, R_test_deg=float(np.degrees(RS+eta)), chunks=len(B), nodes=st['nodes'], survivors=len(st['survivors']), why=st['why'],
               conclusion='R_opt < R* + eta (global)' if not st['survivors'] else 'survivors present')
    json.dump(res, open(f'n4_bb_result_{tag}.json','w'), indent=1); print(res, flush=True)
