# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Polish the active-contact system with mpmath Newton: g_k=0 (54 active constraints) + det condition
(e_theta in the row span of the constraint Jacobian, i.e. theta stationary along the 1-dim flex)."""
import numpy as np, json, sys, mpmath as mp
from fo import Model, load
from pack import quat2mat
mp.mp.dps=int(sys.argv[2]) if len(sys.argv)>2 else 60
fn=sys.argv[1] if len(sys.argv)>1 else 'user_polished.json'
th0,qs=load(fn); M=Model(th0,qs)
cons=M.fixed+[o[0] for o in M.disj]; N=M.N
def B(th):
    c=mp.cos(th); cR=mp.sqrt((1+c)/(3*(1-c))); sR=mp.sqrt(1-cR**2)
    return mp.matrix([[sR*mp.cos(2*mp.pi*k/3) for k in range(3)],[sR*mp.sin(2*mp.pi*k/3) for k in range(3)],[cR]*3])
def dB(th): return mp.matrix([[mp.diff(lambda t: B(t)[r,k],th) for k in range(3)] for r in range(3)])
def orth(R):  # mp polar orthonormalization
    R=mp.matrix(R)
    for _ in range(8): R=(R+(R**-1).T)/2
    return R
Rs=[orth(mp.matrix(quat2mat(q).tolist())) for q in qs]; th=mp.mpf(th0)
def rodr(w):
    a=mp.sqrt(w[0]**2+w[1]**2+w[2]**2)
    K=mp.matrix([[0,-w[2],w[1]],[w[2],0,-w[0]],[-w[1],w[0],0]])
    if a==0: return mp.eye(3)
    return mp.eye(3)+mp.sin(a)/a*K+(1-mp.cos(a))/a**2*K*K
col=lambda A,k: [A[0,k],A[1,k],A[2,k]]
cross=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
dot=lambda a,b: a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def system(th,Rs,need_det=True):
    Bm=B(th); dBm=dB(th); X=[R*Bm for R in Rs]; dX=[R*dBm for R in Rs]
    g=[]; J=mp.zeros(len(cons),1+3*N)
    for r,(i,a,j,e,sg) in enumerate(cons):
        p,q,v=col(X[j],(e+1)%3),col(X[j],(e+2)%3),col(X[i],a)
        g.append(sg*dot(cross(p,q),v))
        J[r,0]=sg*(dot(cross(col(dX[j],(e+1)%3),q),v)+dot(cross(p,col(dX[j],(e+2)%3)),v)+dot(cross(p,q),col(dX[i],a)))
        gi=cross(v,cross(p,q)); gj=[x+y for x,y in zip(cross(p,cross(q,v)),cross(q,cross(v,p)))]
        for t in range(3):
            J[r,1+3*i+t]+=sg*gi[t]; J[r,1+3*j+t]+=sg*gj[t]
    return g,J
cols=[0]+list(range(4,1+3*N))  # gauge: triangle 0 fixed
def Dfun(J):
    A=mp.matrix(len(cols),len(cols))
    for r in range(J.rows):
        nr=mp.sqrt(sum(J[r,c]**2 for c in cols))
        for k,c in enumerate(cols): A[r,k]=J[r,c]/nr
    A[J.rows,0]=1
    return mp.det(A)
for it in range(12):
    g,J=system(th,Rs); D=Dfun(J)
    res=max(abs(x) for x in g); print(it,'max|g| %s  D %s  theta %s'%(mp.nstr(res,5),mp.nstr(D,5),mp.nstr(th*180/mp.pi,40)),flush=True)
    if res<mp.mpf(10)**(-mp.mp.dps+8) and abs(D)<mp.mpf(10)**(-mp.mp.dps+12): break
    # Jacobian of D by finite differences along each coordinate (rebased params)
    h=mp.mpf(10)**(-mp.mp.dps//2)
    dD=[]
    for c in cols:
        if c==0: g2,J2=system(th+h,Rs)
        else:
            i=(c-1)//3; w=[0,0,0]; w[(c-1)%3]=h; R2=list(Rs); R2[i]=rodr(w)*Rs[i]; g2,J2=system(th,R2)
        dD.append((Dfun(J2)-D)/h)
    F=mp.matrix(g+[D]); JJ=mp.matrix(len(cols),len(cols))
    for r in range(len(g)):
        for k,c in enumerate(cols): JJ[r,k]=J[r,c]
    for k in range(len(cols)): JJ[len(g),k]=dD[k]
    dz=mp.lu_solve(JJ,-F)
    th=th+dz[0]
    for i in range(1,N):
        Rs[i]=rodr([dz[1+3*(i-1)+t] for t in range(3)])*Rs[i]
c=mp.cos(th); print('THETA_DEG',mp.nstr(th*180/mp.pi,70)); print('EDGE_COS',mp.nstr(c/(1-c),70)); print('COS_THETA',mp.nstr(c,70))
json.dump(dict(theta_deg=mp.nstr(th*180/mp.pi,70),edge_cos=mp.nstr(c/(1-c),70),theta_rad=mp.nstr(th,70),
     R=[[[mp.nstr(R[r,k],40) for k in range(3)] for r in range(3)] for R in Rs]),open('polished_mp.json','w'),indent=1)
# scale-free stationarity check: least-squares lambda with J^T lam = -e_theta on non-gauge cols
g,J=system(th,Rs)
A=mp.matrix(len(cols),len(cons))
for r in range(len(cons)):
    nr=mp.sqrt(sum(J[r,c]**2 for c in cols))
    for k,c in enumerate(cols): A[k,r]=J[r,c]/nr
b=mp.matrix(len(cols),1); b[0]=-1
lam=mp.lu_solve(A.T*A,A.T*b); resid=mp.norm(A*lam-b)
print('max|g| final',mp.nstr(max(abs(x) for x in g),5))
print('stationarity residual',mp.nstr(resid,5),' min lambda',mp.nstr(min(lam),8),' max lambda',mp.nstr(max(lam),8))
json.dump([mp.nstr(x,30) for x in lam],open('lambda_mp.json','w'))
