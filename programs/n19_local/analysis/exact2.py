# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Hybrid exact-local model: ve incidences (necessary), shared-edge pairs lifted with a separating normal (exact),
vertex-vertex pairs as a disjunction of the two pencil end planes (exact locally). KKT + SOSC."""
import numpy as np, itertools, sys, json
from scipy.optimize import nnls, linprog
from scipy.linalg import null_space, expm
from fo import Model, hat, load
from collections import defaultdict
class Hybrid:
    def __init__(s,th,qs):
        M=Model(th,qs); s.M=M; s.N=M.N; Ts=M.Ts
        bypair=defaultdict(list)
        for c in M.C: bypair[tuple(sorted((c[1],c[3])))].append(c)
        s.ve=[]; s.shared=[]
        def side(j,e):
            p,q,r=Ts[j][:,(e+1)%3],Ts[j][:,(e+2)%3],Ts[j][:,e]; return -np.sign(np.linalg.det(np.c_[p,q,r]))
        for pr,cs in bypair.items():
            if all(c[0]=='vv' for c in cs) and len(cs)==2:
                i=cs[0][1]; j=cs[0][3]; ai=[c[2] for c in cs]; bj=[c[4] for c in cs]
                p,q=Ts[i][:,ai[0]],Ts[i][:,ai[1]]; n0=np.cross(p,q); n0/=np.linalg.norm(n0)
                r=Ts[i][:,3-sum(ai)]
                if n0@r<0: n0=-n0
                u1=np.cross(n0,p); u1/=np.linalg.norm(u1); u2=np.cross(n0,u1)
                s.shared.append((i,ai,j,bj,n0,u1,u2))
            elif len(cs)==1 and cs[0][0]=='vv': pass
            else:
                for c in cs:
                    assert c[0]=='ve'; _,i,a,j,e=c; s.ve.append((i,a,j,e,side(j,e)))
        s.disj=M.disj; s.nz=1+3*s.N+2*len(s.shared)
    def cons_list(s,choice):
        L=[('ve',c) for c in s.ve]
        for k,sh in enumerate(s.shared):
            for t in range(4): L.append(('sh',k,t))
        for k,ch in enumerate(choice): L.append(('ve',s.disj[k][ch]))
        return L
    def evalc(s,con,z,Xs):
        if con[0]=='ve': return s.M.g(con[1],Xs)
        _,k,t=con; i,ai,j,bj,n0,u1,u2=s.shared[k]; e=z[1+3*s.N+2*k:3+3*s.N+2*k]
        n=expm(hat(e[0]*u1+e[1]*u2))@n0
        return n@Xs[i][:,ai[t]] if t<2 else -(n@Xs[j][:,bj[t-2]])
    def F(s,z,cons):
        Xs=s.M.X(z[:1+3*s.N]); return np.array([s.evalc(c,z,Xs) for c in cons])
    def jac(s,cons,h=1e-6):
        J=np.zeros((len(cons),s.nz))
        for k in range(s.nz):
            z=np.zeros(s.nz); z[k]=h; fp=s.F(z,cons); z[k]=-h; J[:,k]=(fp-s.F(z,cons))/(2*h)
        return J
if __name__=='__main__':
    fn=sys.argv[1] if len(sys.argv)>1 else 'user_polished.json'
    th,qs=load(fn); H=Hybrid(th,qs); nz=H.nz
    print('ve',len(H.ve),'shared',len(H.shared),'vv-disj',len(H.disj),'nz',nz)
    rep={}
    for choice in itertools.product(*[range(len(o)) for o in H.disj]):
        cons=H.cons_list(choice); G=H.jac(cons)
        Aeq=np.zeros((3,nz)); Aeq[:,1:4]=np.eye(3); c=np.zeros(nz); c[0]=-1
        r=linprog(c,A_ub=-G,b_ub=np.zeros(len(G)),A_eq=Aeq,b_eq=np.zeros(3),bounds=[(-1,1)]*nz,method='highs')
        cols=[0]+list(range(4,nz)); lam,res=nnls(G[:,cols].T,-np.eye(nz)[0][cols])
        A=np.vstack([G,np.eye(nz)[0],Aeq]); K=null_space(A,rcond=1e-9)
        sv=np.linalg.svd(G[:,cols],compute_uv=False)
        vals=[]
        for k in range(K.shape[1]):
            d=K[:,k]
            for h in (1e-3,3e-4):
                Lf=lambda t: lam@H.F(t*d,cons)
                vals.append((Lf(h)-2*Lf(0)+Lf(-h))/h**2)
        print(choice,'LP max dθ %.2e'%(-r.fun),'rows',len(G),'rank',np.linalg.matrix_rank(G[:,cols],1e-9),'smin %.2e'%sv[-1],
              'nnls res %.1e'%res,'λmin %.2e'%lam.min(),'#λ=0',(lam<1e-9).sum(),'flex',K.shape[1],'dHd',np.round(vals,9))
        rep[str(choice)]=dict(lp=-r.fun,lam_min=lam.min(),flex=K.shape[1],dHd=vals)
    np.save('lam_hybrid.npy',lam)
