# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""N=4 global branch-and-bound (sound overlap pruning), squares of circumradius RT = R* + eta.
Gauge: square 0 centred at north pole, spin 0.  Square k=1..3: frame F = Rz(phi) Ry(theta) Rz(psi), vertices at local
azimuths 0,90,180,270 deg at distance RT.  Symmetries of square 0 (rotate z by 90, mirror y->-y) => phi_1 in [0,pi/4];
spins mod 90 deg => psi in [0,pi/2].
Overlap certificate (sound): each square contains the closed cap B(p, rho(p)) for every interior point p, where
rho(p) = min over edges of the angular distance to the edge great circle.  Over a box, any point of square k moves (angle)
by at most s_k = hw_theta + hw_phi + hw_psi (each elementary rotation displaces a unit vector by <= its angle), so the pair
(i,j) certainly overlaps on the whole box if  dist(p_a, p_b) + s_i + s_j < rho_a + rho_b - TOL  for some sample points a,b.
Box dies if any pair certainly overlaps.  A surviving box smaller than MINW is reported (never silently dropped).
If eta>0 and there are zero survivors, then R_opt < R* + eta (global).  Collar mode: boxes contained in the collar
(all 9 coords within delta of an image of the candidate, see collar_images) are set aside as 'collar' (handled by local cert).
usage: python n4_far.py eta workers [delta] ; checkpoints to n4_far_ckpt_<tag>.json, final n4_far_result_<tag>.json"""
import numpy as np, json, sys, os, time, itertools
from multiprocessing import Pool
RS = np.arctan(np.sqrt(1+np.sqrt(5))); TOL = 1e-12; MINW = 1e-7
def Rz(a): c, s = np.cos(a), np.sin(a); return np.array([[c,-s,0],[s,c,0],[0,0,1.]])
def Ry(a): c, s = np.cos(a), np.sin(a); return np.array([[c,0,s],[0,1.,0],[-s,0,c]])
def local_square(R, nr=6, na=32):
    """sample points (unit vectors, square centred at e_z, vertices at azimuth 0,90,..) with inscribed radii"""
    V = np.array([[np.sin(R)*np.cos(k*np.pi/2), np.sin(R)*np.sin(k*np.pi/2), np.cos(R)] for k in range(4)])
    Nn = np.array([np.cross(V[k], V[(k+1)%4]) for k in range(4)]); Nn /= np.linalg.norm(Nn, axis=1)[:,None]   # inward normals
    pts = [np.array([0,0,1.])]
    for a in np.arange(na)*2*np.pi/na:
        for t in np.linspace(0, 1, nr+2)[1:-1]:
            # radial direction a; distance to boundary along a
            d = np.array([np.cos(a), np.sin(a), 0.]); lo, hi = 0., np.pi/2
            for _ in range(60):
                m = (lo+hi)/2; p = np.cos(m)*np.array([0,0,1.]) + np.sin(m)*d
                lo, hi = (m, hi) if (Nn@p).min() > 0 else (lo, m)
            m = t*lo; pts.append(np.cos(m)*np.array([0,0,1.]) + np.sin(m)*d)
    P = np.array(pts); assert (Nn@P.T).min() > 0
    rho = np.arcsin(np.clip((Nn@P.T).min(0), -1, 1))
    return P, rho
_MK = {}
RT_GLOBAL = [None]
USE_CAPS = os.environ.get('USE_CAPS', '0') == '1'   # cheb_test dominates the sampled-cap test
def make(eta):
    if eta in _MK: return _MK[eta]
    P, rho = local_square(RS + eta)
    # sanity: inscribed radius at centre
    assert abs(rho[0] - np.arctan(np.tan(RS+eta)/np.sqrt(2))) < 1e-9
    _MK[eta] = (P, rho); return P, rho
def frames(theta, phi, psi):
    return Rz(phi) @ Ry(theta) @ Rz(psi)
_CS = {}
def pair_overlap(Pi, Pj, rho, slack):
    # D + slack < S  <=>  cos D > cos(S - slack)  (when 0 < S - slack <= pi);  S = rho_a + rho_b - TOL
    key = id(rho)
    if key not in _CS:
        S = rho[:,None] + rho[None,:] - TOL; _CS[key] = (S, np.cos(S), np.sin(S))
    S, cS, sS = _CS[key]
    thr = cS*np.cos(slack) + sS*np.sin(slack) + 1e-12      # 1e-12 guard for float rounding of the dot product
    return ((Pi @ Pj.T > thr) & (S > slack)).any()
_PR = np.array(list(itertools.combinations(range(8), 2)))
_TR = np.array(list(itertools.combinations(range(8), 3)))
def cheb_test(Fi, Fj, R, si, sj):
    """Sound: find unit p with signed distance > s_k to every edge circle of both squares (then p stays interior to
    both for every config in the box).  Squares given by frames; candidate p's = points equidistant from 3 of the 8
    edge circles (vertices of the max-min problem) plus square centres; margins evaluated exactly, so choice is heuristic only."""
    V = np.array([[np.sin(R)*np.cos(k*np.pi/2), np.sin(R)*np.sin(k*np.pi/2), np.cos(R)] for k in range(4)])
    Nl = np.cross(V, np.roll(V, -1, 0)); Nl /= np.linalg.norm(Nl, axis=1)[:,None]
    N = np.vstack([Nl @ Fi.T, Nl @ Fj.T])
    a, b, c = N[_TR[:,0]], N[_TR[:,1]], N[_TR[:,2]]
    p = np.cross(a-b, a-c); nn = np.linalg.norm(p, axis=1); p = p[nn > 1e-12]/nn[nn > 1e-12,None]
    q = N[_PR[:,0]] + N[_PR[:,1]]; q = q[np.linalg.norm(q,axis=1) > 1e-12]; q /= np.linalg.norm(q,axis=1)[:,None]
    p = np.vstack([p, -p, q, N, Fi[:,2], Fj[:,2]])
    m = p @ N.T                                     # sin(signed distance)
    ok = (m[:, :4] > np.sin(min(si, np.pi/2)) + 1e-12).all(1) & (m[:, 4:] > np.sin(min(sj, np.pi/2)) + 1e-12).all(1)
    return ok.any()
def dies(box, P, rho):
    c = (box[:,0]+box[:,1])/2; hw = (box[:,1]-box[:,0])/2
    Q = [P]; s = [0.]
    for k in range(3):
        Q.append(P @ frames(*c[3*k:3*k+3]).T); s.append(hw[3*k:3*k+3].sum())
    C = np.array([q[0] for q in Q]); prs = sorted(itertools.combinations(range(4), 2), key=lambda p: -C[p[0]]@C[p[1]])
    Fs = [np.eye(3)] + [frames(*c[3*k:3*k+3]) for k in range(3)]; Rt = np.arccos(np.clip(P[1:]@np.array([0,0,1.]),-1,1)).max()
    for i, j in prs:     # closest centres first
        if cheb_test(Fs[i], Fs[j], RT_GLOBAL[0], s[i], s[j]): return True
        if USE_CAPS and pair_overlap(Q[i], Q[j], rho, s[i]+s[j]): return True
    return False
def initial(nsplit):
    B = np.array([[0,np.pi],[0,np.pi/4],[0,np.pi/2]] + [[0,np.pi],[0,2*np.pi],[0,np.pi/2]]*2, float)
    boxes = [B]
    for _ in range(nsplit):   # breadth split on phys widths
        nb = []
        for b in boxes:
            d = np.argmax(b[:,1]-b[:,0]); m = b[d].mean(); b1, b2 = b.copy(), b.copy(); b1[d,1] = m; b2[d,0] = m; nb += [b1, b2]
        boxes = nb
    return boxes
COLLAR = None
def in_collar(box):
    if COLLAR is None: return False
    imgs, delta = COLLAR
    return any(np.all((box[:,0] >= im - delta) & (box[:,1] <= im + delta)) for im in imgs)
def work(args):
    idx, box, eta, maxnodes = args
    P, rho = make(eta); RT_GLOBAL[0] = RS + eta; st = [box]; nodes = 0; surv = []; coll = 0
    while st:
        b = st.pop(); nodes += 1
        if dies(b, P, rho): continue
        if in_collar(b): coll += 1; continue
        w = b[:,1]-b[:,0]
        if w.max() < MINW or nodes > maxnodes: surv.append(b.tolist()); continue
        d = np.argmax(w); m = b[d].mean(); b1, b2 = b.copy(), b.copy(); b1[d,1] = m; b2[d,0] = m; st += [b1, b2]
    return idx, nodes, surv, coll
if __name__ == '__main__':
    eta = float(sys.argv[1]); W = int(sys.argv[2]); tag = f'eta{eta:g}'
    nsplit = int(os.environ.get('NSPLIT', 14)); maxnodes = int(os.environ.get('MAXNODES', 2*10**7))
    ck = f'n4_far_ckpt_{tag}.json'
    state = json.load(open(ck)) if os.path.exists(ck) else dict(done=[], nodes=0, survivors=[], collar=0)
    boxes = initial(nsplit); done = set(state['done']); todo = [(i, b, eta, maxnodes) for i, b in enumerate(boxes) if i not in done]
    print(f'{tag}: {len(boxes)} chunks, {len(todo)} todo', flush=True); t0 = time.time(); last = t0
    with Pool(W) as pool:
        for n, (i, nodes, surv, coll) in enumerate(pool.imap_unordered(work, todo)):
            state['done'].append(i); state['nodes'] += nodes; state['survivors'] += surv; state['collar'] += coll
            if time.time() - last > 60 or n == len(todo)-1:
                json.dump(state, open(ck+'.tmp','w')); os.replace(ck+'.tmp', ck); last = time.time()
                el = time.time()-t0; print(f'{len(state["done"])}/{len(boxes)} nodes={state["nodes"]} surv={len(state["survivors"])} el={el:.0f}s eta={el/(n+1)*(len(todo)-n-1):.0f}s', flush=True)
    res = dict(eta=eta, R_test_deg=float(np.degrees(RS+eta)), chunks=len(boxes), nodes=state['nodes'], survivors=len(state['survivors']),
               conclusion=('R_opt < R* + eta (global)' if not state['survivors'] else 'survivors present'))
    json.dump(res, open(f'n4_far_result_{tag}.json','w'), indent=1); print(res)
