# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, json, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
from geom import load, tris, contacts
th,qs=load(); Ts=tris(th,qs); O=json.load(open('orbits.json')); names={int(k):v for k,v in O['names'].items()}
C=np.array([t.sum(1) for t in Ts]); C/=np.linalg.norm(C,axis=1)[:,None]; ax3=C[2]
cols={'A':'#EAB308','B':'#2563EB','C':'#DC2626','D':'#059669','E':'#7C3AED','F':'#DB2777','G':'#0891B2'}
def frame(z):
    z=z/np.linalg.norm(z); x=np.cross(z,[0.3,0.5,0.8]); x/=np.linalg.norm(x); return np.array([x,np.cross(z,x),z])
def mesh(T,n=24):
    P=[];F=[]
    idx={}
    for i in range(n+1):
        for j in range(n+1-i):
            k=n-i-j; p=(i*T[:,0]+j*T[:,1]+k*T[:,2])/n; idx[(i,j)]=len(P); P.append(p/np.linalg.norm(p))
    for i in range(n):
        for j in range(n-i):
            F.append((idx[(i,j)],idx[(i+1,j)],idx[(i,j+1)]))
            if i+j<n-1: F.append((idx[(i+1,j)],idx[(i+1,j+1)],idx[(i,j+1)]))
    return np.array(P),F
def arc(p,q,n=40):
    w=np.arccos(np.clip(p@q,-1,1)); t=np.linspace(0,1,n)[:,None]
    return (np.sin((1-t)*w)*p+np.sin(t*w)*q)/np.sin(w)
cts=contacts(Ts,1e-7)
views=[('Top: looking down the 3-fold axis\n(axis triangle A at center)',ax3),('Bottom: looking at the gap\n(opposite the axis triangle)',-ax3),
       ('Side view 1',np.cross(ax3,[1,0,0])),('Side view 2',np.cross(ax3,np.cross(ax3,[1,0,0])))]
fig,axs=plt.subplots(2,2,figsize=(12,12.6))
for axp,(title,z) in zip(axs.ravel(),views):
    Fm=frame(z); polys=[];fc=[]
    axp.add_patch(plt.Circle((0,0),1,color='#f3f4f6',zorder=0)); axp.add_patch(plt.Circle((0,0),1,fill=False,color='#9ca3af',lw=1))
    for i,T in enumerate(Ts):
        P,F=mesh(T); Q=P@Fm.T
        for f in F:
            if Q[list(f),2].mean()>0: polys.append(Q[list(f),:2]); fc.append(cols[names[i][0]])
    axp.add_collection(PolyCollection(polys,facecolors=fc,edgecolors=fc,linewidths=0.3,alpha=0.85))
    for i,T in enumerate(Ts):
        for e in range(3):
            A=arc(T[:,e],T[:,(e+1)%3])@Fm.T; m=A[:,2]>0
            axp.plot(np.where(m,A[:,0],np.nan),np.where(m,A[:,1],np.nan),'k',lw=0.8)
        c=C[i]@Fm.T
        if c[2]>0.15: axp.text(c[0],c[1],names[i],ha='center',va='center',fontsize=9,weight='bold',color='white')
    for c in cts:
        v=Ts[c[1]][:,c[2]]@Fm.T
        if v[2]>0: axp.plot(v[0],v[1],'o' if c[0]=='ve' else 's',ms=4,mfc='yellow' if c[0]=='ve' else 'red',mec='k',mew=0.6)
    axp.set_xlim(-1.05,1.05); axp.set_ylim(-1.05,1.05); axp.set_aspect('equal'); axp.axis('off'); axp.set_title(title,fontsize=11)
fig.suptitle('19 congruent equilateral spherical triangles, locally optimal packing (C3 symmetry)\n'
             r'$\theta^*=72.0289377397199864\ldots^\circ$; 36 touching pairs; yellow dot = vertex on edge, red square = vertex at vertex',fontsize=12)
plt.tight_layout(); plt.savefig('n19_local_opt.png',dpi=110)
