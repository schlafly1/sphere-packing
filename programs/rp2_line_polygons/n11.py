# Copyright (c) 2026 Roger Schlafly. Apache-2.0.

import mpmath as mp, itertools, sympy as sp
mp.mp.dps=400
X=sp.Symbol('X')
p11=[5,200,-115,-40,15,0,-1]
c=[r for r in mp.polyroots(p11,maxsteps=500,extraprec=2000) if abs(mp.im(r))<mp.mpf(10)**-300 and 0.714434<mp.re(r)<0.714435][0]; c=mp.re(c)
a=mp.sqrt((1+mp.sqrt(5)-4*c)/(5+mp.sqrt(5)))
V=[[0,0,1]]+[[mp.sqrt(1-a**2)*mp.cos(2*k*mp.pi/5), mp.sqrt(1-a**2)*mp.sin(2*k*mp.pi/5), a] for k in range(5)]+[[mp.sqrt(1-c**2)*mp.cos((2*k+1)*mp.pi/5), mp.sqrt(1-c**2)*mp.sin((2*k+1)*mp.pi/5), c] for k in range(5)]
dot=lambda u,v: sum(u[i]*v[i] for i in range(3))
n=11; G=[[dot(V[i],V[j]) for j in range(n)] for i in range(n)]
print('max |G_ij| off-diagonal - c =', mp.nstr(max(abs(G[i][j]) for i in range(n) for j in range(n) if i!=j)-c,5))
seen={}
for i in range(n):
    nb=[j for j in range(n) if j!=i and abs(abs(G[i][j])-c)<mp.mpf(10)**-100]
    for p,q in itertools.combinations(nb,2):
        s=mp.sign(G[i][p])*mp.sign(G[i][q])
        x=2*(s*G[p][q]-c**2)/(1-c**2)
        key=mp.nstr(x,30)
        seen.setdefault(key,(x,i,len(nb)))
for key,(x,i,deg) in sorted(seen.items(), key=lambda t: float(t[1][0])):
    phi=mp.degrees(mp.acos(x/2))
    poly=None
    for deg_ in range(1,25):
        pc=mp.findpoly(x,deg_,maxcoeff=10**40)
        if pc: poly=pc; break
    if poly is None:
        print('phi=%s: no polynomial of degree <= 24 found'%mp.nstr(phi,12)); continue
    P=sp.Poly(sum(sp.Integer(int(co))*X**(len(poly)-1-k) for k,co in enumerate(poly)),X)
    P=sp.Poly(sp.factor_list(P)[1][0][0],X) if len(sp.factor_list(P)[1])==1 else P
    monic=all((co/P.LC()).is_integer for co in P.all_coeffs())
    rts=[complex(r) for r in P.nroots(n=20,maxsteps=2000)]
    inr=all(abs(r.imag)<1e-10 and -2-1e-10<=r.real<=2+1e-10 for r in rts)
    print(P.as_expr()); print('center %d (%d contacts) phi=%s deg  minpoly deg %d  algebraic integer: %s  conjugates real in [-2,2]: %s  -> %s'%(i,deg,mp.nstr(phi,12),P.degree(),monic,inr,'possible' if monic and inr else 'OBSTRUCTED'))
