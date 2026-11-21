# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Standard-frame icosahedron minus a face, C3 axis (1,1,1); exact-friendly structure.
Vertices unnormalized: cyclic perms of (0,+-1,+-phi), |u|^2 = K = phi+2.  Hole: face centered at -(1,1,1)."""
import numpy as np, itertools
phi=(1+5**.5)/2; K=phi+2
U=[]
for s1 in (1,-1):
    for s2 in (1,-1):
        b=(0,s1,s2*phi); U+= [b,(b[2],b[0],b[1]),(b[1],b[2],b[0])]
U=np.array(U,float)
def cyc(v): return np.array([v[2],v[0],v[1]])   # sigma: (x,y,z)->(z,x,y), rotation by 120 about (1,1,1)
Fall=[]
for a,b,c in itertools.combinations(range(12),3):
    if all(abs(U[x]@U[y]-phi)<1e-9 for x,y in ((a,b),(b,c),(a,c))):
        if np.linalg.det(U[[a,b,c]])<0: b,c=c,b
        Fall.append((a,b,c))
assert len(Fall)==20
ctr=lambda f: U[list(f)].sum(0)
one=np.ones(3)/3**.5
hole=[f for f in Fall if ctr(f)@one< -0.99*np.linalg.norm(ctr(f))][0]
top=[f for f in Fall if ctr(f)@one> 0.99*np.linalg.norm(ctr(f))][0]
faces=[f for f in Fall if f!=hole]
# order faces: top first, then C3 orbits (f, sigma f, sigma^2 f) with vertex labels permuted consistently
def vidx(v): return int(np.argmin(np.linalg.norm(U-v,axis=1)))
def sig_face(f): return tuple(vidx(cyc(U[x])) for x in f)
order=[top]; seen={frozenset(top)}
for f in faces:
    if frozenset(f) in seen: continue
    g=sig_face(f); h=sig_face(g)
    order+=[f,g,h]; seen|={frozenset(f),frozenset(g),frozenset(h)}
faces=order
# top face: make its labeling cyclic-consistent: sigma maps v0->v1? 
f=top; 
for r in range(3):
    ff=f[r:]+f[:r]
    if sig_face(ff)==ff[1:]+ff[:1]: top_lab=ff
faces[0]=top_lab
if __name__=='__main__':
    print('hole',hole,'top',faces[0],[U[x] for x in faces[0]])
    for f in faces: print(f, np.round(ctr(f)/np.linalg.norm(ctr(f))@one,4))
