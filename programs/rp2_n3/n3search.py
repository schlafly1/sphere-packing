# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Random search for N = 3 RP^2 packings (penalty LP); n3_classify.py execs the part before `sols=[]`.
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.spatial.transform import Rotation as Rot
rng=np.random.default_rng(1)
def pen(A,B):
    # A,B: 3x3 columns = vertices. min eps s.t. A^T u >= -eps, B^T u <= eps, sum(A^T u)-sum(B^T u)=1
    # vars u(3), eps
    c=[0,0,0,1]
    Aub=np.vstack([np.hstack([-A.T,-np.ones((3,1))]), np.hstack([B.T,-np.ones((3,1))])])
    bub=np.zeros(6)
    Aeq=[list(A.sum(1)-B.sum(1))+[0]]
    r=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=[1],bounds=[(None,None)]*3+[(0,None)])
    return r.fun if r.status==0 else 1.0
def frame(q):
    M=Rot.from_rotvec(q).as_matrix()
    return M
def tris(x):
    Fs=[np.eye(3),frame(x[0:3]),frame(x[3:6])]
    T=[]
    for F in Fs: T+= [F,-F[:,[0,2,1]]]
    return T
def obj(x):
    T=tris(x); s=0
    for i in range(6):
        for j in range(i+1,6):
            if j==i+1 and i%2==0: continue
            s+=pen(T[i],T[j])
    return s
sols=[]
for trial in range(int(__import__("sys").argv[1])):
    x0=rng.normal(size=6)*2
    r=minimize(obj,x0,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':20000})
    r=minimize(obj,r.x,method='Nelder-Mead',options={'xatol':1e-11,'fatol':1e-14,'maxiter':20000})
    if r.fun<1e-8: sols.append(r.x)
print(len(sols),"solutions")
def verts(x):
    T=tris(x); return [T[0],T[2],T[4]]
def common(x,tol=1e-4):
    V=verts(x)
    for a in V[0].T:
        if all(any(abs(abs(a@b)-1)<tol for b in W.T) for W in V[1:]): return True
    return False
def pairshare(x,tol=1e-4):
    V=verts(x); out=[]
    for i in range(3):
        for j in range(i+1,3):
            out.append(any(abs(abs(a@b)-1)<tol for a in V[i].T for b in V[j].T))
    return out
nc=0
for x in sols:
    c=common(x)
    if not c:
        nc+=1
        if nc<=5: print("NO COMMON VERTEX", pairshare(x)); print(np.round(np.hstack(verts(x)),4))
print("without common vertex:",nc)
