# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, json
from geom import *
from exact2 import Hybrid
from collections import defaultdict
th,qs=load(); Ts=tris(th,qs)
C=np.array([t.sum(1) for t in Ts]); C/=np.linalg.norm(C,axis=1)[:,None]
a=C[2]
def rot(a,ang):
    K=np.array([[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]]); return np.eye(3)+np.sin(ang)*K+(1-np.cos(ang))*K@K
R3=rot(a,2*np.pi/3); sigma=[int(np.argmin(np.linalg.norm(C-(R3@C[i]),axis=1))) for i in range(19)]
print('sigma',sigma)
orb=[];seen=set()
for i in range(19):
    if i in seen: continue
    o=[i];j=sigma[i]
    while j!=i: o.append(j);j=sigma[j]
    seen|=set(o); orb.append(o)
orb.sort(key=lambda o:-(C[o[0]]@a)); 
names={}
for k,o in enumerate(orb):
    for i in o: names[i]=('A0' if len(o)==1 else 'ABCDEFG'[k]+str(o.index(i)))
print('orbits (by height along axis):',[(o,round(float(C[o[0]]@a),4),round(float(np.degrees(np.arccos(C[o[0]]@a))),3)) for o in orb])
cts=contacts(Ts,1e-7); bp=defaultdict(list)
for c in cts: bp[tuple(sorted((c[1],c[3])))].append(c[0])
def typ(l):
    if l==['vv','vv']: return 'shared edge'
    if l==['vv']: return 'vertex-vertex'
    if l==['ve']: return 'vertex-on-edge'
    if l==['ve','ve']: return 'edge-edge overlap (2 vertex-on-edge)'
    return str(l)
po=defaultdict(list); done=set()
for p,l in bp.items():
    if p in done: continue
    o=[p]; q=tuple(sorted((sigma[p[0]],sigma[p[1]])))
    while q!=p: o.append(q); q=tuple(sorted((sigma[q[0]],sigma[q[1]])))
    done|=set(o); print('contact orbit',[ (names[x],names[y]) for x,y in o], typ(sorted(bp[p])))
deg=defaultdict(int)
for p in bp: deg[p[0]]+=1; deg[p[1]]+=1
print('degrees',{names[i]:deg[i] for i in range(19)})
area=3*th-np.pi; print('triangle area',area,'covered fraction',19*area/(4*np.pi),'ico19 covered', 19*(3*np.deg2rad(72)-np.pi)/(4*np.pi))
json.dump(dict(sigma=sigma,orbits=orb,names=names),open('orbits.json','w'))
