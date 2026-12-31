# Copyright (c) 2026 Roger Schlafly. Apache-2.0.

# Contact-direction obstruction for the optimal N-line configurations in R^3 (Cohn et al. 2026), N=5,8,...,12,
# and the positive cases N=3,4,6,7.  For each optimal configuration, at each line x_i, take the contact
# neighbors (|<x_i,x_j>| = c), sign them so <x_i,q> = +c, and compute the angle phi between two contact
# directions:  cos(phi) = (q1.q2 - c^2)/(1-c^2).  If regular d-gons attain the inscribed-cap bound then
# every such phi lies in (2pi/d)Z, so X=2cos(phi) is an algebraic integer whose conjugates are real in [-2,2].
import sympy as sp, itertools, math
c=sp.Symbol('c'); X=sp.Symbol('X')
def gram_from_vecs(V):
    n=len(V); return sp.Matrix(n,n,lambda i,j: sp.nsimplify(sum(V[i][k]*V[j][k] for k in range(3))))
def analyze(name, G, cval, cpoly=None, tol=1e-9):
    # G: sympy matrix (entries expressions in c or numbers); cval: high-precision numeric c; cpoly: minimal poly of c (in c) or None if c exact
    n=G.shape[0]
    Gn=[[float(sp.N(G[i,j].subs(c,cval),30)) for j in range(n)] for i in range(n)]
    cv=float(sp.N(cval,30))
    results=set(); bad=[]; good=[]
    for i in range(n):
        nb=[j for j in range(n) if j!=i and abs(abs(Gn[i][j])-cv)<tol]
        for a,b in itertools.combinations(nb,2):
            sa=1 if Gn[i][a]>0 else -1; sb=1 if Gn[i][b]>0 else -1
            # q1.q2 = sa*sb*G[a,b]; angle formula
            expr=sp.simplify(2*(sa*sb*G[a,b]-c**2)/(1-c**2)) if G[a,b].has(c) or True else None
            val=float(sp.N(expr.subs(c,cval),30))
            phi=math.degrees(math.acos(max(-1,min(1,val/2))))
            results.add((round(phi,6), str(expr)))
    out=[]
    for phi,es in sorted(results):
        expr=sp.sympify(es)
        if cpoly is None:
            e=sp.nsimplify(sp.simplify(expr.subs(c,cval)))
            mp=sp.minimal_polynomial(e,X)
        else:
            # eliminate c: X*(den) - num, with cpoly(c)=0
            num,den=sp.fraction(sp.together(expr))
            res=sp.resultant(sp.expand(X*den-num), cpoly, c)
            fac=sp.factor_list(res,X)[1]
            # pick factor vanishing at numeric X
            xv=sp.N(expr.subs(c,cval),40)
            mp=min((f for f,_ in fac), key=lambda f: abs(sp.N(f.subs(X,xv),40)))
        P=sp.Poly(mp,X); P=sp.Poly(P.as_expr()/P.LC(),X)
        integral=all(co.is_integer for co in P.all_coeffs())
        roots=[complex(r) for r in sp.Poly(mp,X).nroots(n=15, maxsteps=2000)]
        realin=all(abs(r.imag)<1e-12 and -2-1e-12<=r.real<=2+1e-12 for r in roots)
        ok=integral and realin
        out.append((phi, ok, P.as_expr(), integral, realin))
    print('==',name,' c=',round(cv,10),' angle(deg)=',round(math.degrees(math.acos(cv)),8))
    for phi,ok,mp,integral,realin in out:
        tag='rational multiple of 360 possible' if ok else ('NOT: '+('non-integral' if not integral else 'conjugate outside [-2,2] or non-real'))
        if ok:
            q=sp.Rational(phi).limit_denominator(1000)
            tag+=' (phi = %s deg)'%(sp.nsimplify(phi,rational=True,tolerance=1e-6))
        print('   phi=%.6f  minpoly(2cos phi)=%s  -> %s'%(phi,mp,tag))
    return out

r2=sp.sqrt(2); r3=sp.sqrt(3); r5=sp.sqrt(5); phi_g=(1+r5)/2
# N=3
analyze('N=3 axes', sp.eye(3), sp.Integer(0))
# N=4
cube=[[1,1,1],[1,1,-1],[1,-1,1],[1,-1,-1]]
analyze('N=4 cube diagonals', gram_from_vecs([[sp.Integer(x)/r3 for x in v] for v in cube]), sp.Rational(1,3))
ico=[[0,1,phi_g],[0,1,-phi_g],[1,phi_g,0],[1,-phi_g,0],[phi_g,0,1],[phi_g,0,-1]]
nrm=sp.sqrt(1+phi_g**2)
Gi=sp.Matrix(6,6,lambda i,j: sp.simplify(sum(ico[i][k]*ico[j][k] for k in range(3))/nrm**2))
analyze('N=5 five icosahedron diagonals', Gi[:5,:5], 1/r5)
analyze('N=6 icosahedron diagonals', Gi, 1/r5)
V7=[[1,0,0],[0,1,0],[0,0,1]]+[[sp.Integer(x)/r3 for x in v] for v in cube]
analyze('N=7 axes + cube diagonals', gram_from_vecs(V7), 1/r3)
# N=8 Gram
import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'grams.py')).read())
p8=1537*c**9+677*c**8-584*c**7-80*c**6+146*c**5-78*c**4-80*c**3-8*c**2+5*c+1
c8=[r for r in sp.Poly(p8,c).nroots(n=40) if r.is_real and 0.647588<r<0.647589][0]
analyze('N=8', gram8(), c8, p8)
p9=13*c**3+c**2-5*c-1
c9=[r for r in sp.Poly(p9,c).nroots(n=40) if r.is_real and 0.669362<r<0.669363][0]
analyze('N=9a', gram9a(), c9, p9)
analyze('N=9b', gram9b(), c9, p9)
# N=10 core
c10=(sp.sqrt(33)-3)/4; lat=sp.sqrt(2*c10-1); rad=sp.sqrt(2-2*c10)
V10=[[rad*sp.cos(k*sp.pi/3), rad*sp.sin(k*sp.pi/3), lat] for k in range(6)]+[[sp.cos((2*k+1)*sp.pi/6), sp.sin((2*k+1)*sp.pi/6),0] for k in range(3)]
G10=sp.Matrix(9,9,lambda i,j: sp.radsimp(sp.simplify(sum(V10[i][k]*V10[j][k] for k in range(3)))))
analyze('N=10 core (9 lines; the rattler is extra)', G10, c10)
# N=11: see n11.py
# N=12
a=1+r2
V12=[[a,1,1],[a,1,-1],[a,-1,1],[a,-1,-1],[1,a,1],[1,a,-1],[-1,a,1],[-1,a,-1],[1,1,a],[1,-1,a],[-1,1,a],[-1,-1,a]]
G12=sp.Matrix(12,12,lambda i,j: sp.radsimp(sum(V12[i][k]*V12[j][k] for k in range(3))/(a**2+2)))
analyze('N=12 rhombicuboctahedron', G12, (7+4*r2)/17)
