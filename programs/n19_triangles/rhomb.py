# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, itertools
from scipy.optimize import linprog
phi=(1+5**.5)/2
V=[]
for a in (-1,1):
  for b in (-phi,phi):
    V+= [(0,a,b),(a,b,0),(b,0,a)]
V=np.array(V,float); V/=np.linalg.norm(V,axis=1)[:,None]
D=V@V.T; nb=lambda i,j: abs(D[i,j]-D.max(where=D<0.99,initial=-1))<1e-9
F=[f for f in itertools.combinations(range(12),3) if all(nb(*p) for p in itertools.combinations(f,2))]
# T=(w,w',v), hole=(w,w',u)
w,wp,v=F[0]
hole=[f for f in F if w in f and wp in f and v not in f][0]; u=[x for x in hole if x not in (w,wp)][0]
P={k:V[k] for k in (w,wp,v,u)}
# rhombus edges (great circles) with inward normals: edges v-w, v-wp, u-w, u-wp
cen=(P[v]+P[u]+P[w]+P[wp]); 
edges=[(v,w),(v,wp),(u,w),(u,wp)]
N=[]
for a,b in edges:
  n=np.cross(P[a],P[b]); n=n if n@cen>0 else -n; N.append((a,b,n))
A=[];
for x in (w,wp,v):
  for a,b,n in N:
    if x in (a,b):  # vertex lies on that edge
      A.append(-(np.cross(n, P[x])))  # n.(om x P) = om.(P x n) ; want >=0 -> -(P x n).om<=0
      A[-1]=-np.cross(P[x],n)
A=np.array(A)
best=0
for d in np.vstack([np.eye(3),-np.eye(3)]):
  r=linprog(-d,A_ub=A,b_ub=np.zeros(len(A)),bounds=[(-1,1)]*3)
  best=max(best,-r.fun); print(d,-r.fun)
print("max first-order motion",best)
