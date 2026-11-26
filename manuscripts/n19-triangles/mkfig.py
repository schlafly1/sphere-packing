# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Figure for n19-triangles.tex: orthographic views (along the threefold axis and from the opposite side) of the
# exact rational N = 19 packing of lean/N19Opt/Feasible.lean (data: programs/n19_local/leanfeas/feasible.json).
# Writes n19fig.tex (TikZ) next to this script.  Usage: python3 mkfig.py
import json, os, numpy as np
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__))
d=json.load(open(os.path.join(HERE,'..','..','programs','n19_local','leanfeas','feasible.json')))
V=[]
for i in range(19):
    den=int(d['dens'][i]); V.append(np.array([[int(x)/den for x in d['nums'][i][k]] for k in range(3)]))
V=np.array(V)
C=V.sum(1); C/= np.linalg.norm(C,axis=1)[:,None]
best=None
for i in range(19):
    ds=sorted(np.round([C[i]@C[j] for j in range(19) if j!=i],9))
    # count groups of 3
    from collections import Counter
    cnt=Counter(ds); ok=all(v%3==0 for v in cnt.values())
    if ok: best=i; print('axis triangle',i, cnt)
ax=C[best]
# frame
a=ax; t=np.array([1.,0,0]) if abs(a[0])<.9 else np.array([0,1.,0])
e1=np.cross(a,t); e1/=np.linalg.norm(e1); e2=np.cross(a,e1)
def proj(p,sgn):
    # orthographic view along +a (sgn=1) or -a (sgn=-1); returns (x,y,depth)
    return np.array([p@e1*sgn, p@e2]), p@a*sgn
def arc(p,q,n=40):
    om=np.arccos(np.clip(p@q,-1,1)); s=np.sin(om)
    return [ (np.sin((1-t)*om)*p+np.sin(t*om)*q)/s for t in np.linspace(0,1,n)]
out=[]
for panel,sgn,dx in [('front',1,0),('back',-1,2.6)]:
    out.append(r'\draw[gray!60] (%.3f,0) circle (1);'%dx)
    for i in range(19):
        # filled visible triangles: polygon of sampled boundary, only if all centroid depth>0
        pts=[]
        for k in range(3):
            pts+=arc(V[i][k],V[i][(k+1)%3])
        P=[proj(p,sgn) for p in pts]
        if all(z>=-1e-9 for _,z in P):
            col='red!35' if i==best else 'blue!18'
            out.append(r'\filldraw[fill=%s,draw=black,line width=0.3pt] '%col + ' -- '.join('(%.4f,%.4f)'%(xy[0]+dx,xy[1]) for xy,_ in P)+' -- cycle;')
        else:
            # draw visible pieces of edges only
            seg=[]
            for xy,z in P:
                if z>=0: seg.append(xy)
                else:
                    if len(seg)>1: out.append(r'\draw[line width=0.3pt] '+' -- '.join('(%.4f,%.4f)'%(s[0]+dx,s[1]) for s in seg)+';')
                    seg=[]
            if len(seg)>1: out.append(r'\draw[line width=0.3pt] '+' -- '.join('(%.4f,%.4f)'%(s[0]+dx,s[1]) for s in seg)+';')
open(os.path.join(HERE,'n19fig.tex'),'w').write('\\begin{tikzpicture}[scale=2.6]\n'+'\n'.join(out)+'\n\\end{tikzpicture}\n')
print('lines',len(out))
