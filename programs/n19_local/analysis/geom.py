# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, json
from pack import T0, quat2mat, Problem
def load(fn='user_polished.json'):
    d=json.load(open(fn)); return np.deg2rad(d['theta_deg']), np.array(d['qs'])
def tris(th,qs):
    B=T0(th); return [quat2mat(q)@B for q in qs]
def contacts(Ts,tol=1e-7):
    """incidences: ('vv',i,a,j,b) vertex a of i == vertex b of j; ('ve',i,a,j,e) vertex a of i on edge e (opp vertex e) of j interior"""
    N=len(Ts); out=[]
    for i in range(N):
        for j in range(N):
            if i==j: continue
            for a in range(3):
                v=Ts[i][:,a]
                for b in range(3):
                    if i<j and np.linalg.norm(v-Ts[j][:,b])<tol: out.append(('vv',i,a,j,b))
                for e in range(3):
                    p,q=Ts[j][:,(e+1)%3],Ts[j][:,(e+2)%3]
                    n=np.cross(p,q); n/=np.linalg.norm(n)
                    if abs(n@v)<tol and np.linalg.norm(v-p)>tol and np.linalg.norm(v-q)>tol:
                        # inside arc: v in cone of p,q
                        if np.cross(p,v)@n>0 and np.cross(v,q)@n>0: out.append(('ve',i,a,j,e))
    return out
def sat_margin(A,B):
    cands=[np.cross(A[:,i],A[:,j]) for i in range(3) for j in range(3) if i!=j]+[np.cross(B[:,i],B[:,j]) for i in range(3) for j in range(3) if i!=j]+[s*np.cross(A[:,i],B[:,j]) for i in range(3) for j in range(3) for s in (1,-1)]
    best=-np.inf
    for n in cands:
        l=np.linalg.norm(n)
        if l<1e-12: continue
        n=n/l; best=max(best,min((n@A).min(),(-(n@B)).min()))
    return best
def pt_tri_dist(v,T):
    # chordal-ish: angle from v to spherical triangle T (assumes v outside or on)
    best=np.inf
    for e in range(3):
        p,q=T[:,(e+1)%3],T[:,(e+2)%3]; n=np.cross(p,q); n/=np.linalg.norm(n)
        w=v-(n@v)*n; 
        if np.linalg.norm(w)>1e-15:
            w/=np.linalg.norm(w)
            if np.cross(p,w)@n>=0 and np.cross(w,q)@n>=0: best=min(best,abs(np.arcsin(np.clip(n@v,-1,1))))
        best=min(best,np.arccos(np.clip(v@p,-1,1)),np.arccos(np.clip(v@q,-1,1)))
    return best
def tri_dist(A,B):
    return min(min(pt_tri_dist(A[:,k],B) for k in range(3)),min(pt_tri_dist(B[:,k],A) for k in range(3)))
