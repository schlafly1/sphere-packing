# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import json, numpy as np
from pack import Problem
d=json.load(open('user_polished.json')); P=Problem(19,'s2')
Ts=P.tris(np.deg2rad(d['theta_deg']),np.array(d['qs']))
C=np.array([t.sum(1) for t in Ts]); C/=np.linalg.norm(C,axis=1)[:,None]
G=C@C.T
sig=[tuple(np.round(np.sort(G[i]),5)) for i in range(19)]
from collections import Counter
cl=Counter(sig); print(sorted(cl.values()))
single=[i for i in range(19) if cl[sig[i]]==1]; print('singleton',single)
a=C[single[0]]
def rot(a,ang):
    K=np.array([[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]]); return np.eye(3)+np.sin(ang)*K+(1-np.cos(ang))*K@K
def err(R):
    # match triangles as vertex sets
    V=[set(map(tuple,np.round(t.T,6))) for t in Ts]; e=0
    for t in Ts:
        RT=R@t; best=min(max(min(np.linalg.norm(RT[:,k]-s[:,l]) for l in range(3)) for k in range(3)) for s in Ts); e=max(e,best)
    return e
for ang in (2*np.pi/3,):
    print('C3 about singleton center: max vertex mismatch', err(rot(a,ang)))
# also check reflections: mirror planes containing axis
best=1
for th in np.linspace(0,np.pi,3601):
    n=np.cross(a,[1,0,0]); n/=np.linalg.norm(n); m=np.cos(th)*n+np.sin(th)*np.cross(a,n)
    R=np.eye(3)-2*np.outer(m,m); best=min(best,err(R)) if th%0.01<1e-3 else best
print('best mirror mismatch (coarse)',best)
best=9
for k in range(19):
  for l in range(19):
    u=C[k]-C[l] if k!=l else np.cross(a,C[k])
    u=u-(u@a)*a
    if np.linalg.norm(u)<1e-9: continue
    m=u/np.linalg.norm(u); best=min(best,err(np.eye(3)-2*np.outer(m,m)))
print('best mirror (plane through axis) mismatch',best)
# where is -a
print('dots of -a with centers max', max(-C@a), 'axis triangle side cos check')
# vertices of axis triangle relative to axis
print('C3 orbit structure of centers vs axis: heights', sorted(np.round(C@a,4)))
