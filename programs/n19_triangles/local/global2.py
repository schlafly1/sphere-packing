# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, sys, pickle, itertools, os
sys.argv=['x','0.002']
exec(open('lp3.py').read().split('cands=[cand_normals')[0])
D=pickle.load(open('centered.pkl','rb')); choice=D['choice']
du_g=[[G[i]@np.linalg.matrix_power(Sig,k)@(2*np.cross(a_axis,p0)) for k in range(3)] for i in range(19)]
def solve(g,B):
    A=[];b=[]
    for ci,(i,j) in enumerate(contacts):
        n=choice[ci]
        for (t,sg) in ((i,1),(j,-1)):
            for k,q in enumerate(vid[t]):
                if abs(n@U[q])>1e-9: continue
                r=np.zeros(nvar); u=U[q]
                r[3*t:3*t+3]=sg*np.cross(u,n); r[57+3*ci:57+3*ci+3]=sg*u; r[-1]=-1
                A.append(-r); b.append(sg*g*(n@du_g[t][k]))
    Aeq=[]
    for o in range(6):
        i0=1+3*o
        for k in range(2):
            i,j=i0+k,i0+k+1
            for d in range(3):
                r=np.zeros(nvar); r[3*j+d]=1; r[3*i:3*i+3]-=Sig[d]; Aeq.append(r)
    for d in range(3):
        r=np.zeros(nvar); r[d]=1; r[0:3]-=Sig[d]; Aeq.append(r)
    c=np.zeros(nvar); c[-1]=-1
    r=linprog(c,A_ub=np.array(A),b_ub=np.array(b),A_eq=np.array(Aeq),b_eq=np.zeros(len(Aeq)),
              bounds=[(-1,1)]*57+[(-B,B)]*(3*nc)+[(None,None)],method='highs')
    return r
def cay(r):
    r=np.asarray(r,float); q=r@r; K_=np.array([[0,-r[2],r[1]],[r[2],0,-r[0]],[-r[1],r[0],0]])
    return np.eye(3)+ (2*K_+2*K_@K_)/(1+q)
NC={}
for i,j in pairs:
    if (i,j) in contacts: continue
    A=[];b=[]
    for q in vid[i]: A.append(np.r_[-U[q],1]); b.append(0)
    for q in vid[j]: A.append(np.r_[U[q],1]); b.append(0)
    r=linprog([0,0,0,-1],A_ub=A,b_ub=b,bounds=[(-1,1)]*3+[(None,None)],method='highs'); NC[(i,j)]=r.x[:3]
def test(W,ga,DN,ts):
    res=[]
    for t in ts:
        p=cay(t*ga*a_axis)@p0
        T=[np.array([cay(t*W[i])@G[i]@np.linalg.matrix_power(Sig,k)@p for k in range(3)]) for i in range(19)]
        mm=1e9
        for (i,j) in pairs:
            n=DN[(i,j)][0]+t*DN[(i,j)][1] if (i,j) in DN else NC[(i,j)]
            mm=min(mm,min(min(T[i]@n),min(-(T[j]@n)))/np.linalg.norm(n))
        res.append(mm)
    return res
if __name__=='__main__':
    for g in (0.002,0.005,0.01,0.02,0.04):
        for B in (1,3,10):
            r=solve(g,B)
            if r.status!=0 or -r.fun<=0: print(g,B,'infeasible/neg', None if r.status else -r.fun); continue
            x=r.x; W=x[:57].reshape(19,3)/2
            DN={c:(choice[ci],x[57+3*ci:60+3*ci]) for ci,c in enumerate(contacts)}
            ts=[1e-3,3e-3,1e-2,3e-2,0.1,0.3]
            m=test(W,g,DN,ts)
            print('g',g,'B',B,'slack',round(-r.fun,5),' margins:',' '.join('%g:%.2e'%(t,v) for t,v in zip(ts,m)))
