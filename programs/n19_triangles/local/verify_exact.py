# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact verification of the one-parameter family P(t), 0 < t <= T0, near the icosahedron minus a face.
Arithmetic: Q(phi) elements as (a,b) = a + b*phi (phi^2 = phi + 1), Fractions; polynomials in t as lists.
Triangle i, vertex k (unnormalized, |v|^2 = K = phi+2 exactly):
   v_{i,k}(t) = Cnum(t W_i) G_i Sigma^k Cnum(t g a) p0,      a = (1,1,1) x p0,
   Cnum(r) v = (1-|r|^2) v + 2 (r.v) r + 2 r x v   ( = (1+|r|^2) * Cayley rotation R(r) v ).
Unit vertices: v / (sqrt(K) (1+t^2|W_i|^2)(1+t^2 g^2 |a|^2)); positive denominators do not affect signs.
Separating normal for pair (i,j): n(t) = n0 + t dn (contacts) or fixed rational n (others);
need n.v > 0 on triangle i and n.v < 0 on triangle j for all 0 < t <= T0."""
import json, sys
from fractions import Fraction as F
T0=F(sys.argv[1]) if len(sys.argv)>1 else F(1,1000)
d=json.load(open('family_exact.json'))
# Q(phi)
def qa(x,y): return (x[0]+y[0],x[1]+y[1])
def qm(x,y): a,b=x; c,e=y; return (a*c+b*e, a*e+b*c+b*e)
def qs(c,x): return (c*x[0],c*x[1])
Z=(F(0),F(0)); ONE=(F(1),F(0))
PHI_LO=F(16180339887,10**10); PHI_HI=F(16180339888,10**10)
def qsign(x):
    a,b=x  # sign of a+b*phi exactly: phi=(1+s)/2, s=sqrt5: a+b/2 + (b/2) s
    p=a+b/2; q=b/2
    if q==0: return (p>0)-(p<0)
    if p>=0 and q>=0: return 1 if (p>0 or q>0) else 0
    if p<=0 and q<=0: return -1
    # opposite signs: compare p^2 vs 5 q^2
    v=p*p-5*q*q
    if v==0: return 0
    return (1 if p>0 else -1) if v>0 else (1 if q>0 else -1)
def qabs_hi(x):
    a,b=x; vals=[a+b*PHI_LO,a+b*PHI_HI]; return max(abs(v) for v in vals)
def qlo(x):
    a,b=x; return min(a+b*PHI_LO,a+b*PHI_HI)
# polys: list of Q(phi), index = power of t
def padd(p,q):
    n=max(len(p),len(q)); return [qa(p[k] if k<len(p) else Z, q[k] if k<len(q) else Z) for k in range(n)]
def pmul(p,q):
    r=[Z]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]=qa(r[i+j],qm(x,y))
    return r
def pc(x): return [x]
# vectors of polys
def vdot(u,v): return padd(padd(pmul(u[0],v[0]),pmul(u[1],v[1])),pmul(u[2],v[2]))
def vcross(u,v): return [padd(pmul(u[1],v[2]),[qs(-1,c) for c in pmul(u[2],v[1])]),
                         padd(pmul(u[2],v[0]),[qs(-1,c) for c in pmul(u[0],v[2])]),
                         padd(pmul(u[0],v[1]),[qs(-1,c) for c in pmul(u[1],v[0])])]
def vsc(p,v): return [pmul(p,c) for c in v]
def vadd(u,v): return [padd(a,b) for a,b in zip(u,v)]
def cnum(r,v):
    rr=vdot(r,r); one=[ONE]
    return vadd(vadd(vsc(padd(one,[qs(-1,c) for c in rr]),v), vsc(qs_p(2,vdot(r,v)),r)), vsc([(F(2),F(0))],vcross(r,v)))
def qs_p(c,p): return [qs(c,x) for x in p]
def const_vec(v): return [[x] for x in v]
U=[[ (F(a),F(b)) for a,b in u] for u in d['U']]
G=[[[ (F(a),F(b)) for a,b in row] for row in M] for M in d['G']]
def matvec(M,v): return [padd(padd(pmul([M[r][0]],v[0]),pmul([M[r][1]],v[1])),pmul([M[r][2]],v[2])) for r in range(3)]
sig=lambda v:[v[2],v[0],v[1]]
p0=[(F(a),F(b)) for a,b in d['p0']]; g=F(d['g'])
ones=[ONE,ONE,ONE]
a=[qa(qm(ones[1],p0[2]),qs(-1,qm(ones[2],p0[1]))), qa(qm(ones[2],p0[0]),qs(-1,qm(ones[0],p0[2]))), qa(qm(ones[0],p0[1]),qs(-1,qm(ones[1],p0[0])))]
tvec=lambda w:[[Z,x] for x in w]                 # t * w
grow=tvec([qs(g,x) for x in a])
pt=cnum(grow,const_vec(p0))                      # Cnum(t g a) p0
W=[[ (F(x),F(0)) for x in w] for w in d['W']]
faces=d['faces']
V=[]
for i in range(19):
    q=pt; tri=[]
    for k in range(3):
        tri.append(cnum(tvec(W[i]),matvec(G[i],q))); q=sig(q)
    V.append(tri)
# sanity: t=0 vertices equal icosahedron vertices of faces
for i in range(19):
    for k in range(3):
        assert all(V[i][k][c][0]==U[faces[i][k]][c] for c in range(3)), (i,k)
print('t=0 is the icosahedron minus a face: OK')
def pos_on(p,T0,strict0):
    """p(t) > 0 for 0<t<=T0 . if p(0)=0 require p(1)... uses p(t)=t^m q(t), q(0)>0, q(t)>=q0-sum|qk|T0^k"""
    p=list(p)
    while p and qsign(p[-1])==0: p.pop()
    m=0
    while m<len(p) and qsign(p[m])==0: m+=1
    if m==len(p): return False, None
    q=p[m:]
    if qsign(q[0])<=0: return False, None
    lb=qlo(q[0])-sum(qabs_hi(c)*T0**k for k,c in enumerate(q) if k>0)
    return lb>0, (m, float(qlo(q[0])), float(lb))
ok=True; worst=None; orders={0:0,1:0,2:0}
for key,val in list(d['contacts'].items())+list(d['noncontacts'].items()):
    i,j=map(int,key.split(','))
    if isinstance(val,dict):
        A_,B_=val['n0']; n0=[qa(qm(U[A_][1],U[B_][2]),qs(-1,qm(U[A_][2],U[B_][1]))), qa(qm(U[A_][2],U[B_][0]),qs(-1,qm(U[A_][0],U[B_][2]))), qa(qm(U[A_][0],U[B_][1]),qs(-1,qm(U[A_][1],U[B_][0])))]
        n=[[n0[c],(F(val['dn'][c]),F(0))] for c in range(3)]
    else:
        n=[[(F(x),F(0))] for x in val]
    for tt,sg in ((i,1),(j,-1)):
        for k in range(3):
            pp=qs_p(sg,vdot(n,V[tt][k]))
            good,info=pos_on(pp,T0,True)
            if not good: ok=False; print('FAIL',key,tt,k,info); continue
            orders[info[0]]=orders.get(info[0],0)+1
            if worst is None or info[2]<worst[0]: worst=(info[2],key,tt,k)
print('separation inequalities by vanishing order at t=0:',orders)
print('worst lower bound',worst)
# edge cosine: c(t)K = p.sigma p / denom ; need p.sigma(p) < phi*(1+t^2 g^2|a|^2)^2  (since |Cnum v| = (1+|r|^2)|v|)
pp=vdot(pt,sig(pt)); den=padd([ONE],[Z,Z,qs(g*g,vdot(const_vec(a),const_vec(a))[0])]); den2=pmul(den,den)
diff=padd(pmul([(F(0),F(1))],den2),qs_p(-1,pp))   # phi*den^2 - p.sigma p  > 0
good,info=pos_on(diff,T0,True); print('edge cosine < 1/sqrt5 on (0,T0]:',good,info); ok&=good
# orientation: det(p, sigma p, sigma^2 p) > 0  (rotations preserve det)
q1=sig(pt); q2=sig(q1); det=vdot(vcross(pt,q1),q2)
good2,info2=pos_on(det,T0,True); print('orientation det>0:',good2,info2); ok&=good2
print('ALL OK' if ok else 'FAILED', 'T0=',T0)
# exact identities: |v_{i,k}|^2 = K * D_i(t)^2 and all three edge dots of triangle i equal (equilateral)
K=(F(2),F(1))
dg=den
for i in range(19):
    dw=padd([ONE],[Z,Z,vdot(const_vec(W[i]),const_vec(W[i]))[0]]); D=pmul(dw,dg)
    target=qs_p(1,pmul([K],pmul(D,D)))
    for k in range(3):
        lhs=vdot(V[i][k],V[i][k]); diff_=padd(lhs,qs_p(-1,target))
        assert all(qsign(c)==0 for c in diff_), ('norm',i,k)
    e01=vdot(V[i][0],V[i][1]); e12=vdot(V[i][1],V[i][2]); e20=vdot(V[i][2],V[i][0])
    ref=pmul(pp,pmul(dw,dw))
    for e in (e01,e12,e20): assert all(qsign(c)==0 for c in padd(e,qs_p(-1,ref))), ('equi',i)
print('exact identities (unit after normalization, equilateral with the common edge cosine): OK')
import math
for t in (T0/10,T0):
    tf=float(t); ph=(1+5**.5)/2
    pv=[sum(float(c[0])+float(c[1])*ph for c in [x] ) for x in []]
    num=sum((float(c[0])+float(c[1])*ph)*tf**k for k,c in enumerate(pp)); dd=sum((float(c[0])+float(c[1])*ph)*tf**k for k,c in enumerate(den2))
    c=num/dd/(ph+2); print('t=%s  edge cos %.12f  theta = %.9f deg'%(t,c,math.degrees(math.acos(c/(1+c)))))
