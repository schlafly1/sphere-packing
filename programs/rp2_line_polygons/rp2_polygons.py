# Copyright (c) 2026 Roger Schlafly. Apache-2.0.

# Verify maximal RP^2 packings of N regular d-gons built on the optimal N-line configurations:
#  N=7 (cube diagonals + coordinate axes), d=12k;  N=4 (cube diagonals), d=3k;  N=5 (five icosahedron diagonals), d=5k.
# Each RP^2 polygon lifts to P and -P on S^2.  Checks: inradius = half the line angle (the bound), each pair of the 2N
# lifted polygons has disjoint interiors (a separating great circle through an edge, or disjoint circumcaps), every contact
# is an edge-midpoint tangency, Monte Carlo overlap test, symmetry group order, and the area/density numbers.
import numpy as np, itertools, math
rng=np.random.default_rng(1)
def unit(v): v=np.asarray(v,float); return v/np.linalg.norm(v)
def rot(axis,ang,v):
    axis=unit(axis); return v*math.cos(ang)+np.cross(axis,v)*math.sin(ang)+axis*np.dot(axis,v)*(1-math.cos(ang))
def build(lines,d):
    L=[unit(x) for x in lines]
    c=max(abs(np.dot(L[i],L[j])) for i in range(len(L)) for j in range(i))
    delta=math.acos(c); r=delta/2; R=math.atan(math.tan(r)/math.cos(math.pi/d))
    pts=L+[-x for x in L]
    polys=[]
    for p in pts:
        q=[x for x in pts if abs(np.dot(p,x)-c)<1e-12][0]
        u=unit(q-np.dot(p,q)*p)
        verts=[]
        for j in range(d):
            t=rot(p,math.pi/d+2*math.pi*j/d,u)
            verts.append(math.cos(R)*p+math.sin(R)*t)
        polys.append((p,np.array(verts)))
    return pts,polys,c,r,R
def inside(poly,x,strict=True):
    p,V=poly; d=len(V)
    if np.dot(x,p)<=0: return False
    for j in range(d):
        n=np.cross(V[j],V[(j+1)%d])   # inward normal (counterclockwise about p)
        if np.dot(n,p)<0: n=-n
        if np.dot(n,x)<=1e-12: return False
    return True
def check(name,lines,d,nmc=4000):
    pts,polys,c,r,R=build(lines,d)
    n=len(pts); worst=1e9; contacts=0; tangency_ok=True
    for i in range(n):
        for j in range(i+1,n):
            pi,Vi=polys[i]; pj,Vj=polys[j]
            ang=math.acos(max(-1,min(1,np.dot(pi,pj))))
            if ang>2*R+1e-12: worst=min(worst,ang-2*R); continue
            # need a separating edge great circle
            sep=False
            for (P,V,Q) in [(pi,Vi,Vj),(pj,Vj,Vi)]:
                for k in range(d):
                    nrm=np.cross(V[k],V[(k+1)%d]);
                    if np.dot(nrm,P)<0: nrm=-nrm
                    nrm=unit(nrm)
                    if max(np.dot(Q,nrm))<=1e-12: sep=True; break
                if sep: break
            if not sep: print('  OVERLAP?',i,j,math.degrees(ang)); return False
            contacts+=1
            # edge midpoint of i toward j
            m=unit(pi+pj)
            emid=[unit(Vi[k]+Vi[(k+1)%d]) for k in range(d)]
            if min(np.linalg.norm(e-m) for e in emid)>1e-9: tangency_ok=False
    # Monte Carlo: random points in each polygon must not lie in another
    bad=0
    for i in range(n):
        p,V=polys[i]
        for _ in range(nmc//n):
            while True:
                x=unit(p+math.tan(R)*rng.normal(size=3)*0.7)
                if inside(polys[i],x): break
            for j in range(n):
                if j!=i and inside(polys[j],x): bad+=1
    # area and density (RP^2 area 2pi)
    th=2*math.acos(math.sin(math.pi/d)*math.cos(r)); area=d*th-(d-2)*math.pi
    dens=(n//2)*area/(2*math.pi)
    # symmetry group of the lifted configuration within signed permutation matrices (octahedral) or icosahedral search
    print('%s d=%d: c=%.12f, 2r=%.10f deg, r=%.10f deg, R=%.10f deg, tan r=%.12f, tan R=%.12f, contact pairs (on S^2)=%d, all separated, edge-midpoint tangency=%s, MC overlaps=%d, min gap of non-contacts=%.4f deg, area=%.10f, density=%.10f'%(name,d,c,math.degrees(2*r),math.degrees(r),math.degrees(R),math.tan(r),math.tan(R),contacts,tangency_ok,bad,math.degrees(worst),area,dens))
    return polys
def symmetry_order(polys,group):
    allv=np.vstack([V for _,V in polys])
    cnt=0
    for M in group:
        W=allv@M.T
        ok=all(np.min(np.linalg.norm(allv-w,axis=1))<1e-9 for w in W)
        cnt+=ok
    return cnt
Oh=[]
for perm in itertools.permutations(range(3)):
    for s in itertools.product([1,-1],repeat=3):
        M=np.zeros((3,3))
        for i in range(3): M[i,perm[i]]=s[i]
        Oh.append(M)
cube=[[1,1,1],[1,1,-1],[1,-1,1],[1,-1,-1]]
L7=[[1,0,0],[0,1,0],[0,0,1]]+cube
for k in [1,2,3,4,10]:
    P=check('N=7',L7,12*k)
    if k<=3: print('   symmetry group order (within O_h, which contains all symmetries of the centers):',symmetry_order(P,Oh))
print('tan r7 =',math.tan(math.acos(1/math.sqrt(3))/2),' (sqrt3-1)/sqrt2 =',(math.sqrt(3)-1)/math.sqrt(2),'  tan R(d=12) =',math.tan(math.atan(math.tan(math.acos(1/math.sqrt(3))/2)/math.cos(math.pi/12))),' 4-2sqrt3 =',4-2*math.sqrt(3))
# a non-multiple: d=24 vs d=8 or 6 should fail to be a packing at the bound with these orientations
for d in [6,8,18,30]:
    pts,polys,c,r,R=build(L7,d)
    # check tangency condition count
    print('  N=7 d=%d (12 does not divide d):'%d, end=' ')
    P=check('N=7',L7,d,nmc=0) if False else None
    ok=True
    for i in range(len(pts)):
        for j in range(len(pts)):
            if i!=j and abs(np.dot(pts[i],pts[j])-c)<1e-12:
                m=unit(pts[i]+pts[j]); V=polys[i][1]
                if min(np.linalg.norm(unit(V[k]+V[(k+1)%d])-m) for k in range(d))>1e-9: ok=False
    print('all contact directions are edge midpoints:',ok)
for k in [2,3]:
    P=check('N=4',cube,3*k)
    print('   symmetry group order:',symmetry_order(P,Oh))
g=(1+5**.5)/2
ico=[[0,1,g],[0,1,-g],[1,g,0],[1,-g,0],[g,0,1],[g,0,-1]]
for k in [1,2,3]:
    P=check('N=5',ico[:5],5*k)
for k in [2,3]:
    P=check('N=6',ico,5*k)
