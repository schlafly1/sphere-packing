# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, sys, json
from fractions import Fraction as Fr
exec(open('global2.py').read().split("if __name__=='__main__':")[0])
g=Fr(1,500); r=solve(float(g),3); x=r.x
DEN=4096
Wq=[[Fr(round(v*DEN/2),DEN) for v in x[3*i:3*i+3]] for i in range(19)]
# enforce exact C3 equivariance: sigma(x,y,z)=(z,x,y)
for o in range(6):
    i0=1+3*o; a_,b_,c_=Wq[i0]; Wq[i0+1]=[c_,a_,b_]; Wq[i0+2]=[b_,c_,a_]
m=sum(Wq[0])/3; Wq[0]=[m,m,m]
Wf=np.array([[float(v) for v in w] for w in Wq])
# re-optimize dn per contact with rounded W, then round
du_g2=lambda t,k: G[t]@np.linalg.matrix_power(Sig,k)@(2*np.cross(a_axis,p0))*float(g)
DNq={};mins=[]
for ci,(i,j) in enumerate(contacts):
    n=choice[ci]; rows=[];rhs=[]
    for (tt,sg) in ((i,1),(j,-1)):
        for k,q in enumerate(vid[tt]):
            if abs(n@U[q])>1e-9: continue
            u=U[q]; du=2*np.cross(Wf[tt],u)+du_g2(tt,k); rows.append(sg*u); rhs.append(sg*(n@du))
    rows=np.array(rows); rhs=np.array(rhs)
    rr=linprog([0,0,0,-1],A_ub=np.hstack([-rows,np.ones((len(rows),1))]),b_ub=rhs,bounds=[(-3,3)]*3+[(None,None)],method='highs')
    dn=[Fr(round(v*DEN),DEN) for v in rr.x[:3]]; DNq[(i,j)]=dn
    dnf=np.array([float(v) for v in dn]); mins.append((rows@dnf+rhs).min())
print('first-order min slack after rounding',min(mins))
# icosahedron data in exact form: U entries are 0,+-1,+-phi -> encode as (a,b) meaning a+b*phi
def enc(v):
    out=[]
    for c in v:
        for a_,b_ in ((0,0),(1,0),(-1,0),(0,1),(0,-1)):
            if abs(c-(a_+b_*phi))<1e-9: out.append([a_,b_]); break
        else: raise ValueError(c)
    return out
def encG(M):  # entries in {0,+-1/2,+-phi/2,+-(phi-1)/2,+-1}: a+b phi with a,b in 1/2 Z
    out=[]
    for row in M:
        rr=[]
        for c in row:
            for a2 in range(-2,3):
                for b2 in range(-2,3):
                    if abs(c-(a2+b2*phi)/2)<1e-9: rr.append([str(Fr(a2,2)),str(Fr(b2,2))]); break
                else: continue
                break
            else: raise ValueError(c)
        out.append(rr)
    return out
def n0spec(n,c):
    for a_ in range(12):
        for b_ in range(12):
            m=np.cross(U[a_],U[b_])
            if np.linalg.norm(m)>1e-9 and np.allclose(m,n): return [a_,b_]
    raise ValueError
NCq={k:[Fr(round(v*1000),1000) for v in n] for k,n in NC.items()}
data=dict(U=[enc(u) for u in U], faces=[list(map(int,f)) for f in faces], G=[encG(M) for M in G],
  p0=enc(p0), a=None, g=str(g), W=[[str(v) for v in w] for w in Wq],
  contacts={'%d,%d'%c: dict(n0=n0spec(choice[ci],c), dn=[str(v) for v in DNq[c]]) for ci,c in enumerate(contacts)},
  noncontacts={'%d,%d'%k:[str(v) for v in n] for k,n in NCq.items()})
json.dump(data,open('family_exact.json','w'),indent=0)
print('saved')
