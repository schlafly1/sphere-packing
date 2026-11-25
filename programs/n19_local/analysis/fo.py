# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""First-order (and second-order) local optimality analysis at a packing."""
import numpy as np, json, sys
from scipy.optimize import linprog
from scipy.linalg import expm, null_space
from geom import *
def hat(w): return np.array([[0,-w[2],w[1]],[w[2],0,-w[0]],[-w[1],w[0],0]])
class Model:
    def __init__(s,th,qs,tol=1e-7):
        s.th=th; s.R=[quat2mat(q) for q in qs]; s.N=len(qs)
        s.Ts=tris(th,qs); s.C=contacts(s.Ts,tol); s.build()
    def X(s,z):
        th=s.th+z[0]; B=T0(th); return [expm(hat(z[1+3*i:4+3*i]))@s.R[i]@B for i in range(s.N)]
    def build(s):
        Ts=s.Ts; from collections import defaultdict
        bypair=defaultdict(list)
        for c in s.C: bypair[tuple(sorted((c[1],c[3])))].append(c)
        s.fixed=[]; s.disj=[]
        def side(j,e):  # sign so that det(p,q,x)*sgn >=0 outside triangle j's edge e
            p,q,r=Ts[j][:,(e+1)%3],Ts[j][:,(e+2)%3],Ts[j][:,e]; return -np.sign(np.linalg.det(np.c_[p,q,r]))
        for pr,cs in bypair.items():
            if len(cs)==1 and cs[0][0]=='vv':
                _,i,a,j,b=cs[0]; v=Ts[i][:,a]; opts=[]
                for (P,Q,k,ve) in ((i,j,a,b),(j,i,b,a)):
                    for e in range(3):
                        if e==k: continue  # edges through vertex k are those not opposite k
                        sg=side(P,e); w=Ts[Q]
                        vals=sg*np.array([np.linalg.det(np.c_[Ts[P][:,(e+1)%3],Ts[P][:,(e+2)%3],w[:,t]]) for t in range(3)])
                        if vals.min()>-1e-9: opts.append((Q,ve,P,e,sg))
                s.disj.append(opts)
            else:
                for c in cs:
                    _,i,a,j,e=c
                    if c[0]=='vv':
                        # shared edge: use j's edge through vertex e (b) that contains the other shared vertex
                        other=[d for d in cs if d is not c][0]
                        b=e; b2=other[4] if other[1]==i else other[2]
                        ed=3-b-b2; e=ed
                    s.fixed.append((i,a,j,e,side(j,e)))
    def g(s,con,Xs):
        i,a,j,e,sg=con; p,q=Xs[j][:,(e+1)%3],Xs[j][:,(e+2)%3]
        return sg*np.linalg.det(np.c_[p,q,Xs[i][:,a]])/np.linalg.norm(np.cross(p,q))
    def grad(s,con,h=1e-6):
        n=1+3*s.N; G=np.zeros(n)
        for k in range(n):
            z=np.zeros(n); z[k]=h; gp=s.g(con,s.X(z)); z[k]=-h; gm=s.g(con,s.X(z)); G[k]=(gp-gm)/(2*h)
        return G
    def hess(s,con,h=1e-4):
        n=1+3*s.N; H=np.zeros((n,n)); g0=s.g(con,s.X(np.zeros(n)))
        # only triangles involved + theta
        i,a,j=con[0],con[1],con[2]; idx=[0]+list(range(1+3*i,4+3*i))+list(range(1+3*j,4+3*j))
        for u in idx:
            for v in idx:
                if v<u: continue
                z=np.zeros(n); 
                def f(du,dv):
                    z=np.zeros(n); z[u]+=du; z[v]+=dv; return s.g(con,s.X(z))
                H[u,v]=H[v,u]=(f(h,h)-f(h,-h)-f(-h,h)+f(-h,-h))/(4*h*h)
        return H
