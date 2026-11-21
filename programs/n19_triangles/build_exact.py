# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact rational C3-symmetric 19-triangle packing near the user's 72.0289 deg packing."""
import json, numpy as np, itertools
from fractions import Fraction as Fr
from pack import Problem, T0
from scipy.optimize import linprog
import mpmath as mp
d=json.load(open('user_polished.json')); P=Problem(19,'s2'); TH=np.deg2rad(d['theta_deg'])
Ts=P.tris(TH,np.array(d['qs']))       # columns = vertices, det>0
C=np.array([t.sum(1) for t in Ts]); C/=np.linalg.norm(C,axis=1)[:,None]
G=C@C.T; sig=[tuple(np.round(np.sort(G[i]),5)) for i in range(19)]
from collections import Counter; cl=Counter(sig); ax=[i for i in range(19) if cl[sig[i]]==1][0]
# --- choose reference triangle: v=(a,b,b),(b,a,b),(b,b,a), a=(2t^2-1)/(2t^2+1), b=2t/(2t^2+1); t=p/q
def ref_of(t):
    a=(2*t*t-1)/(2*t*t+1); b=2*t/(2*t*t+1); return a,b,2*a*b+b*b
def theta_of(c): c=mp.mpf(c); return mp.degrees(mp.acos(c/(1+c)))
target=float(__import__('sys').argv[1]) if len(__import__('sys').argv)>1 else 72.02
best=None
for q in range(1,400):
  for p in range(4*q,6*q):
    t=Fr(p,q); a,b,c=ref_of(t)
    if a<=b: continue
    th=theta_of(Fr(c.numerator,c.denominator).numerator/mp.mpf(c.denominator))
    if th>target and th< target+0.001:
      size=(2*t*t+1).denominator*(2*t*t+1).numerator
      if best is None or size<best[0]: best=(size,t,th)
  if best: break
size,t,thref=best; a,b,c=ref_of(t); print('t=',t,'a,b=',a,b,'c=',c,'theta_ref=',thref)
REF=[[a,b,b],[b,a,b],[b,b,a]]   # vertices; check orientation
REFf=np.array([[float(x) for x in v] for v in REF]).T
if np.linalg.det(REFf)<0: REF=[REF[0],REF[2],REF[1]]; REFf=REFf[:,[0,2,1]]
print('det ref', np.linalg.det(REFf))
# --- align: rotation A with A*C[ax]=(1,1,1)/sqrt3 and axis triangle -> REF (same size up to shrink)
thr=float(np.radians(float(thref)))
B_user=T0(TH); B_ref=T0(thr)
# M0: T0 frame -> ref frame, so REF = M0 @ B_ref
M0=REFf@np.linalg.inv(B_ref); U,S,Vt=np.linalg.svd(M0); M0=U@Vt
print('M0 orth err',np.abs(M0@B_ref-REFf).max())
# rotation of user triangle ax to frame: R_ax = Ts[ax] @ inv(B_user); we want A @ R_ax = M0 (up to vertex cyclic relabel)
def orth(M): U,S,Vt=np.linalg.svd(M); return U@Vt
R=[orth(t@np.linalg.inv(B_user)) for t in Ts]
A=M0@R[ax].T
Rn=[A@r for r in R]   # rotations so that triangle i (shrunk) = Rn[i] @ B_ref ; triangle ax -> M0
Sm=np.array([[0,0,1],[1,0,0],[0,1,0]],float)  # cyclic perm (x,y,z)->(z,x,y); S@(1,1,1)=(1,1,1)
# orbits: find for each non-axis i, the partner Sm@Rn[i] ~ Rn[j] (same triangle maybe relabelled)
cen=[r@B_ref.sum(1) for r in Rn]; cen=[x/np.linalg.norm(x) for x in cen]
reps=[];orb={}
used=set([ax])
for i in range(19):
  if i in used: continue
  j=min(range(19),key=lambda j:np.linalg.norm(Sm@cen[i]-cen[j])); k=min(range(19),key=lambda k:np.linalg.norm(Sm@Sm@cen[i]-cen[k]))
  print(i,'->',j,k, np.linalg.norm(Sm@cen[i]-cen[j]))
  reps.append(i); used|={i,j,k}
print('reps',reps)
# rational quaternion for each rep
def mat2quat(R):
  w=np.sqrt(max(0,1+np.trace(R)))/2
  if w<0.1:
    # use largest diag
    i=np.argmax(np.diag(R)); 
    from scipy.spatial.transform import Rotation as Ro
    x,y,z,w=Ro.from_matrix(R).as_quat(); return np.array([w,x,y,z])
  return np.array([w,(R[2,1]-R[1,2])/(4*w),(R[0,2]-R[2,0])/(4*w),(R[1,0]-R[0,1])/(4*w)])
def qmat(q):
  w,x,y,z=q; n=w*w+x*x+y*y+z*z
  return [[Fr(w*w+x*x-y*y-z*z,n),Fr(2*(x*y-z*w),n),Fr(2*(x*z+y*w),n)],
          [Fr(2*(x*y+z*w),n),Fr(w*w-x*x+y*y-z*z,n),Fr(2*(y*z-x*w),n)],
          [Fr(2*(x*z-y*w),n),Fr(2*(y*z+x*w),n),Fr(w*w-x*x-y*y+z*z,n)]]
SCALE=int(__import__('os').environ.get('QS','100000'))
def mv(M,v): return [sum(M[r][k]*v[k] for k in range(3)) for r in range(3)]
perm=lambda v:[v[2],v[0],v[1]]
tris=[REF]; qint=[]
for i in reps:
  q=mat2quat(Rn[i]@M0.T); qi=[int(round(x*SCALE)) for x in q]; qint.append(qi)
  M=qmat(qi); t0=[mv(M,v) for v in REF]
  t1=[perm(v) for v in t0]; t2=[perm(v) for v in t1]
  tris+= [t0,t1,t2]
# exact checks
dotq=lambda u,v:sum(x*y for x,y in zip(u,v))
for tt in tris:
  assert all(dotq(v,v)==1 for v in tt)
  assert dotq(tt[0],tt[1])==c and dotq(tt[1],tt[2])==c and dotq(tt[2],tt[0])==c
  M=np.array([[float(x) for x in v] for v in tt]).T; assert np.linalg.det(M)>0
# separating normals: LP maximize margin, then rationalize
F=[np.array([[float(x) for x in v] for v in t]) for t in tris]
NS={}; worst=1
for i,j in itertools.combinations(range(19),2):
  # variables n (3), m ; maximize m s.t. n.v>=m (v in i), -n.w>=m (w in j), -1<=n<=1
  A=[];bb=[]
  for v in F[i]: A.append([-v[0],-v[1],-v[2],1]); bb.append(0)
  for w in F[j]: A.append([w[0],w[1],w[2],1]); bb.append(0)
  r=linprog([0,0,0,-1],A_ub=A,b_ub=bb,bounds=[(-1,1)]*3+[(None,1)])
  n=r.x[:3]
  if not r.success or -r.fun<=1e-9: print("FAIL",i,j,r.status,-r.fun if r.success else None); continue
  n=n/np.abs(n).max()
  ni=[int(round(x*10**6)) for x in n]
  m=min(min(dotq(ni,v) for v in tris[i]), min(-dotq(ni,w) for w in tris[j]))
  assert m>0,(i,j,m)
  NS[(i,j)]=ni; worst=min(worst,float(m)/10**6/np.linalg.norm(n))
print('all 171 pairs separated exactly; min margin (unit normal, approx)',worst)
print('quaternions',qint)
json.dump(dict(t=[t.numerator,t.denominator],c=[c.numerator,c.denominator],theta_ref=str(thref),
  quats=qint, tris=[[[ [x.numerator,x.denominator] for x in v] for v in tr] for tr in tris],
  normals={f'{i},{j}':n for (i,j),n in NS.items()}),open('exact19.json','w'))
