# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Packing N congruent spherical squares on S^2 (maximize circumradius R; side via spherical trig).
Square: centre c, orientation phi, vertices at angular distance R from c at azimuths phi + k*90deg.
Interiors of two spherically convex polygons (each in an open hemisphere) are disjoint iff their cones
are separated by a plane through 0; candidate normals: cone face normals (v_i x v_{i+1}) of both and
v_i x w_j (3D SAT for cones).  Overlap depth = -max_n min(-max n.a, min n.b) over candidates (both signs)."""
import numpy as np, sys, json
try:
    from scipy.optimize import minimize   # only needed for optimisation, not for depth/verts
except Exception:
    minimize = None
def frame(c):
    c = c/np.linalg.norm(c); a = np.array([1.,0,0]) if abs(c[0])<.9 else np.array([0,1.,0])
    e1 = np.cross(c,a); e1/=np.linalg.norm(e1); return c, e1, np.cross(c,e1)
def verts(th, ph, psi, R):
    c = np.array([np.sin(th)*np.cos(ph), np.sin(th)*np.sin(ph), np.cos(th)])
    e1 = np.array([np.cos(th)*np.cos(ph), np.cos(th)*np.sin(ph), -np.sin(th)]); e2 = np.cross(c, e1)
    k = psi + np.arange(4)*np.pi/2
    return np.cos(R)*c + np.sin(R)*(np.cos(k)[:,None]*e1 + np.sin(k)[:,None]*e2)
def depth(A, B):
    C = [np.cross(A[i],A[(i+1)%4]) for i in range(4)] + [np.cross(B[i],B[(i+1)%4]) for i in range(4)] \
        + [np.cross(a,b) for a in A for b in B]
    C = np.array(C); C = C/np.maximum(np.linalg.norm(C,axis=1),1e-15)[:,None]; C = np.vstack([C,-C])
    pa = C@A.T; pb = C@B.T
    s = np.minimum(-pa.max(1), pb.min(1))
    return -s.max()          # >0 means overlap
def energy(x, N, R):
    x = x.reshape(N,3); V = [verts(*x[i], R) for i in range(N)]
    return sum(max(0, depth(V[i],V[j]))**2 for i in range(N) for j in range(i+1,N))
def feasible(N, R, starts=60, rng=np.random.default_rng(0), x0s=()):
    best = None
    inits = list(x0s) + [np.column_stack([np.arccos(rng.uniform(-1,1,N)), rng.uniform(0,2*np.pi,N), rng.uniform(0,np.pi/2,N)]).ravel() for _ in range(starts)]
    for x0 in inits:
        r = minimize(energy, x0, args=(N,R), method='Nelder-Mead', options=dict(maxiter=4000*N, xatol=1e-10, fatol=1e-18))
        r = minimize(energy, r.x, args=(N,R), method='Powell', options=dict(xtol=1e-10, ftol=1e-20))
        if best is None or r.fun < best[0]: best = (r.fun, r.x)
        if r.fun < 1e-16: return True, r.x
    return False, best[1]
def solve(N, lo, hi, starts=60, tol=1e-6):
    x = None; rng = np.random.default_rng(N)
    while hi-lo > tol:
        m = 0.5*(lo+hi); ok, xm = feasible(N, m, starts if x is None else max(8, starts//6), rng, [] if x is None else [x])
        if ok: lo, x = m, xm
        else: hi = m
        print(N, np.degrees(m), ok, flush=True)
    return lo, x
def side(R):   # spherical square with circumradius R: half-side via right triangle, angle 45 at centre
    return 2*np.arcsin(np.sin(R)*np.sin(np.pi/4))
def area(R):   # 4 * (triangle centre-vertex-vertex): interior angle alpha; area = 4*alpha - 2pi
    a = side(R); alpha = 2*np.arctan(1/np.cos(R)) if False else 2*np.arccos(np.tan(a/2)/np.tan(R))
    return 4*alpha - 2*np.pi
if __name__ == '__main__':
    N = int(sys.argv[1]); R, x = solve(N, np.radians(float(sys.argv[2])), np.radians(float(sys.argv[3])), int(sys.argv[4]) if len(sys.argv)>4 else 60)
    out = dict(N=N, R_deg=float(np.degrees(R)), side_deg=float(np.degrees(side(R))), density=float(N*area(R)/(4*np.pi)), x=x.reshape(N,3).tolist(),
               centres=[ (np.array([np.sin(t)*np.cos(p),np.sin(t)*np.sin(p),np.cos(t)])).tolist() for t,p,_ in x.reshape(N,3)])
    print(json.dumps(out)); json.dump(out, open(f'best_N{N}.json','w'), indent=1)
