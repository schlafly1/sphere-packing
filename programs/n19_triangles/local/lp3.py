# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, itertools, sys
sys.path.insert(0,'.')
from model import *
from scipy.optimize import linprog
N=19; GAM=float(sys.argv[1]) if len(sys.argv)>1 else 0.002
Ftop=U[list(faces[0])].T
G=[U[list(f)].T@np.linalg.inv(Ftop) for f in faces]
for g in G: assert np.allclose(g@g.T,np.eye(3)) and np.linalg.det(g)>0
p0=U[faces[0][0]]; a_axis=np.cross(np.ones(3),p0)
Sig=np.array([[0,0,1],[1,0,0],[0,1,0.]])  # cyc as matrix: (x,y,z)->(z,x,y)
assert np.allclose(Sig@p0,cyc(p0))
def verts(i): return [U[x] for x in faces[i]]
vid=[list(f) for f in faces]
dgrow=[[G[i]@np.linalg.matrix_power(Sig,k)@(GAM*2*np.cross(a_axis,p0)) for k in range(3)] for i in range(N)]
cent=[ctr(f) for f in faces]
pairs=list(itertools.combinations(range(N),2))
def classify(i,j):
    s=set(vid[i])&set(vid[j]); return len(s),s
def cand_normals(i,j):
    n_,s=classify(i,j)
    if n_==2:
        a,b=sorted(s); n=np.cross(U[a],U[b]); n=n if n@cent[i]>0 else -n; return [n]
    m=list(s)[0]; out=[]
    for t in (i,j):
        for o in vid[t]:
            if o==m: continue
            n=np.cross(U[m],U[o]); n=n if n@cent[i]>0 else -n
            if all(n@U[q]>-1e-9 for q in vid[i]) and all(n@U[q]<1e-9 for q in vid[j]): out.append(n)
    return out
contacts=[(i,j) for i,j in pairs if classify(i,j)[0]>0]
print('contacts',len(contacts))
nc=len(contacts); nvar=57+3*nc+1   # omega, dn, s ; gamma fixed 1
def rows_for(ci,i,j,n):
    R=[];b=[]
    for (t,sg) in ((i,1),(j,-1)):
        for k,q in enumerate(vid[t]):
            if abs(n@U[q])>1e-9: continue
            r=np.zeros(nvar); u=U[q]
            r[3*t:3*t+3]=sg*np.cross(u,n)          # n.(om x u)=om.(u x n)
            r[57+3*ci:57+3*ci+3]=sg*u
            r[-1]=-1
            R.append(-r); b.append(sg*(n@dgrow[t][k]))   # -(sg*(dn.u+n.du)) + s <= sg*n.dgrow  ... i.e. sg*(..)+sg*n.dg >= s
    return R,b
def solve(choice,c3=False):
    A=[];b=[]
    for ci,(i,j) in enumerate(contacts):
        R,bb=rows_for(ci,i,j,choice[ci]); A+=R; b+=bb
    Aeq=[];beq=[]
    if c3:
        for o in range(6):
            i0=1+3*o
            for k in range(2):
                i,j=i0+k,i0+k+1
                for d in range(3):
                    r=np.zeros(nvar); r[3*j+d]=1; r[3*i:3*i+3]-=Sig[d]; Aeq.append(r); beq.append(0)
        for d in range(3):  # top triangle omega along axis only? sigma-invariant: Sig om = om
            r=np.zeros(nvar); r[d]=1; r[0:3]-=Sig[d]; Aeq.append(r); beq.append(0)
    c=np.zeros(nvar); c[-1]=-1
    r=linprog(c,A_ub=np.array(A),b_ub=np.array(b),A_eq=np.array(Aeq) if Aeq else None,b_eq=beq if Aeq else None,
              bounds=[(-1,1)]*(nvar-1)+[(None,1)],method='highs')
    return r
cands=[cand_normals(i,j) for i,j in contacts]
print('cands per contact',np.bincount([len(c) for c in cands]))
import random
def search(c3):
    choice=[c[0] for c in cands]; best=None
    for it in range(30):
        r=solve(choice,c3); s=-r.fun
        if best is None or s>best[0]: best=(s,list(choice),r.x)
        if s>1e-6: break
        x=r.x
        # re-pick each vertex contact: candidate with best first-order value given x (dn re-optimized freely so evaluate with om only)
        new=[]
        for ci,(i,j) in enumerate(contacts):
            if len(cands[ci])==1: new.append(cands[ci][0]); continue
            vals=[]
            for n in cands[ci]:
                m=list(classify(i,j)[1])[0]; u=U[m]
                ki=vid[i].index(m); kj=vid[j].index(m)
                dvi=np.cross(x[3*i:3*i+3],u)+dgrow[i][ki]; dvj=np.cross(x[3*j:3*j+3],u)+dgrow[j][kj]
                vals.append(n@(dvi-dvj)/np.linalg.norm(n))
            new.append(cands[ci][int(np.argmax(vals))])
        if all(np.allclose(p,q) for p,q in zip(new,choice)):
            # perturb randomly
            new=[random.choice(c) for c in cands]
        choice=new
        print(' it',it,'slack',s)
    return best
for c3 in (False,True):
    best=search(c3); print('C3' if c3 else 'free','best slack',best[0])
    np.save('best_%s.npy'%('c3' if c3 else 'free'),best[2])
    import pickle; pickle.dump(best,open('best_%s.pkl'%('c3' if c3 else 'free'),'wb'))
