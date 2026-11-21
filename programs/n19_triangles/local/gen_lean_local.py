# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Generate lean/SphereTriangles/N19Local.lean data: the family P(s) in RP2 indexing, integer Z[phi] polynomials.
Reparametrization t = M*s.  Usage: python3 gen_lean_local.py OUT.lean"""
import json, sys, math
from fractions import Fraction as F
src=open('verify_exact.py').read()
sys.argv=['x','1/200']
exec(src.split('def pos_on')[0])
M=4096*500
T0=F(1,200); Qs=int(1/(T0/M)); assert F(1,Qs)==T0/M
# ---- RP2 indexing
phi_f=(1+5**.5)/2
ivR=[[0,1,'p'],[0,-1,'p'],[0,1,'-p'],[0,-1,'-p'],[1,'p',0],[-1,'p',0],[1,'-p',0],[-1,'-p',0],['p',0,1],['-p',0,1],['p',0,-1],['-p',0,-1]]
def zz(c): return {0:(0,0),1:(1,0),-1:(-1,0),'p':(0,1),'-p':(0,-1)}[c]
ivZ=[[zz(c) for c in v] for v in ivR]
ifc=[[0,1,8],[0,9,1],[0,4,5],[0,8,4],[0,5,9],[1,7,6],[1,6,8],[1,9,7],[2,10,3],[2,3,11],[2,5,4],[2,4,10],[2,11,5],[3,6,7],[3,10,6],[3,7,11],[4,8,10],[5,11,9],[6,10,8],[7,9,11]]
HOLE=15
faces19=[f for n,f in enumerate(ifc) if n!=HOLE]
# my U (Q(phi) Fractions) -> RP2 index
def key(v): return tuple((int(c[0]),int(c[1])) for c in v)
mymap={}
for a,u in enumerate(U):
    mymap[a]=[b for b in range(12) if tuple(ivZ[b])==key(u)][0]
myfaces=[[mymap[x] for x in f] for f in faces]
# assign: RP2 tri r <- my tri i with cyclic shift
perm=[]
for r,f in enumerate(faces19):
    found=None
    for i,g in enumerate(myfaces):
        for sh in range(3):
            if [g[(k+sh)%3] for k in range(3)]==f: found=(i,sh)
    assert found, (r,f); perm.append(found)
inv={i:r for r,(i,sh) in enumerate(perm)}
# ---- scaling helpers
def subst(p):  # t = M s
    return [qs(F(M)**k,c) for k,c in enumerate(p)]
def lcm(a,b): return a*b//math.gcd(a,b)
def den_of(polys):
    L=1
    for p in polys:
        for c in p:
            for x in c: L=lcm(L,x.denominator)
    return L
def toint(p,L):
    out=[]
    for c in p:
        a,b=c[0]*L,c[1]*L; assert a.denominator==1 and b.denominator==1; out.append((int(a),int(b)))
    while out and out[-1]==(0,0): out.pop()
    return out
Vs=[[[subst(V[i][(k+sh)%3][c]) for c in range(3)] for k in range(3)] for (i,sh) in perm]
lam=den_of([p for tri in Vs for v in tri for p in v])
VI=[[[toint(p,lam) for p in v] for v in tri] for tri in Vs]
print('vertex scale lambda =',lam, ' t = M s, M =',M,' Q =',Qs)
# check heads
for r in range(19):
    for k in range(3):
        for c in range(3):
            h=VI[r][k][c][0] if VI[r][k][c] else (0,0)
            e=ivZ[faces19[r][k]][c]; assert h==(lam*e[0],lam*e[1]),(r,k,c,h,e)
# normals for pairs r<q in RP2 indexing
NI={}
for key_,val in list(d['contacts'].items())+list(d['noncontacts'].items()):
    i,j=map(int,key_.split(','))
    if isinstance(val,dict):
        A_,B_=val['n0']; n0=[qa(qm(U[A_][1],U[B_][2]),qs(-1,qm(U[A_][2],U[B_][1]))), qa(qm(U[A_][2],U[B_][0]),qs(-1,qm(U[A_][0],U[B_][2]))), qa(qm(U[A_][0],U[B_][1]),qs(-1,qm(U[A_][1],U[B_][0])))]
        n=[[n0[c],(F(val['dn'][c]),F(0))] for c in range(3)]
    else: n=[[(F(x),F(0))] for x in val]
    n=[subst(p) for p in n]
    r,q=inv[i],inv[j]; sgn=1
    if r>q: r,q=q,r; sgn=-1
    L=den_of(n); NI[(r,q)]=[toint([qs(sgn,c) for c in p],L) for p in n]
assert len(NI)==171
# ---- integer checker mirroring Lean
from decimal import Decimal, getcontext
getcontext().prec=80
Dd=10**40
phiD=(Decimal(1)+Decimal(5).sqrt())/2
PL=int((phiD*Dd).to_integral_value(rounding='ROUND_FLOOR')); PH=PL+1
def lbN(x): return x[0]*Dd+(x[1]*PL if x[1]>=0 else x[1]*PH)
def ubN(x): return abs(x[0])*Dd+abs(x[1])*PH
def RI(p): return 0 if not p else ubN(p[0])*Qs**(len(p)-1+1)+RI(p[1:]) if False else (0 if not p else ubN(p[0])*Qs**len(p)+RI(p[1:]))
def posQ(p): return bool(p) and RI(p[1:]) < lbN(p[0])*Qs**len(p[1:]+[0])
def posCheck(p):
    if not p: return False
    return posCheck(p[1:]) if p[0]==(0,0) else posQ(p)
# python int poly ops (mirror Lean)
def zmul(x,y): return (x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
def padd(p,q):
    if not p: return q
    if not q: return p
    return [(p[0][0]+q[0][0],p[0][1]+q[0][1])]+padd(p[1:],q[1:])
def pscale(c,p): return [zmul(c,x) for x in p]
def pmul(p,q): return [] if not p else padd(pscale(p[0],q),[(0,0)]+pmul(p[1:],q))
def pneg(p): return [(-a,-b) for a,b in p]
def pdot(u,v): return padd(padd(pmul(u[0],v[0]),pmul(u[1],v[1])),pmul(u[2],v[2]))
def pcross(u,v): return [padd(pmul(u[1],v[2]),pneg(pmul(u[2],v[1]))),padd(pmul(u[2],v[0]),pneg(pmul(u[0],v[2]))),padd(pmul(u[0],v[1]),pneg(pmul(u[1],v[0])))]
isZ=lambda p: all(x==(0,0) for x in p)
peq=lambda p,q: isZ(padd(p,pneg(q)))
Nn=[pdot(VI[r][0],VI[r][0]) for r in range(19)]
E=[pdot(VI[r][0],VI[r][1]) for r in range(19)]
ok=True
for r in range(19):
    ok&=peq(pdot(VI[r][1],VI[r][1]),Nn[r]) and peq(pdot(VI[r][2],VI[r][2]),Nn[r])
    ok&=peq(pdot(VI[r][1],VI[r][2]),E[r]) and peq(pdot(VI[r][2],VI[r][0]),E[r])
    ok&=peq(pmul(E[r],Nn[0]),pmul(E[0],Nn[r]))
    ok&=posCheck(Nn[r]) and posCheck(pdot(pcross(VI[r][0],VI[r][1]),VI[r][2]))
print('identities/orientation',ok)
cos_ok=posCheck(padd(pscale((0,1),Nn[0]),pneg(pscale((2,1),E[0])))); print('cosine',cos_ok)
def nr(r,q): return NI[(r,q)] if r<q else [pneg(p) for p in NI[(q,r)]]
sep=all(posCheck(pdot(nr(r,q),VI[r][k])) and posCheck(pneg(pdot(nr(r,q),VI[q][k]))) for r in range(19) for q in range(19) if r!=q for k in range(3))
print('separation',sep)
assert ok and cos_ok and sep
maxd=max(len(str(abs(x))) for tri in VI for v in tri for p in v for c in p for x in c)
print('max digits in vertex coefficients',maxd)
json.dump(dict(VI=VI,NI={'%d,%d'%k:v for k,v in NI.items()},lam=lam,M=M,Q=Qs,PL=PL,PH=PH,D=Dd,faces19=faces19,ivZ=ivZ),open('lean_data.json','w'))
