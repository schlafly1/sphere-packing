# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, sys, pickle
sys.argv=['x','0.002']
exec(open('lp3.py').read().split('cands=[cand_normals')[0])
cands=[cand_normals(i,j) for i,j in contacts]
best=pickle.load(open('best_c3.pkl','rb')); choice=best[1]
# maximize growth gamma subject to slack>= 0.25*gamma*SCALE, omega bounded by 1: redo with variable gamma
nv2=nvar+1  # add gamma at end; s fixed relation
def build(choice):
    A=[];b=[]
    for ci,(i,j) in enumerate(contacts):
        n=choice[ci]
        for (t,sg) in ((i,1),(j,-1)):
            for k,q in enumerate(vid[t]):
                if abs(n@U[q])>1e-9: continue
                r=np.zeros(nv2); u=U[q]
                r[3*t:3*t+3]=sg*np.cross(u,n); r[57+3*ci:57+3*ci+3]=sg*u
                r[-1]=sg*(n@(dgrow[t][k]/GAM))   # gamma coefficient
                r[-2]=-1                          # slack s
                A.append(-r); b.append(0)
    return np.array(A),np.array(b)
A,b=build(choice)
Aeq=[]
for o in range(6):
    i0=1+3*o
    for k in range(2):
        i,j=i0+k,i0+k+1
        for d in range(3):
            r=np.zeros(nv2); r[3*j+d]=1; r[3*i:3*i+3]-=Sig[d]; Aeq.append(r)
for d in range(3):
    r=np.zeros(nv2); r[d]=1; r[0:3]-=Sig[d]; Aeq.append(r)
Aeq=np.array(Aeq)
# (1) max gamma with s>=0 : first-order rate
for frac in (0.0,):
    c=np.zeros(nv2); c[-1]=-1
    Ab=np.vstack([A, np.eye(nv2)[-2]*-1]); bb=np.r_[b,0]
    r=linprog(c,A_ub=Ab,b_ub=bb,A_eq=Aeq,b_eq=np.zeros(len(Aeq)),bounds=[(-1,1)]*57+[(-100,100)]*(3*nc)+[(None,None),(0,None)],method='highs')
    print('max gamma with s>=0 (|omega|_inf<=1):',r.x[-1])
gmax=r.x[-1]
# (2) gamma = gmax/2, maximize s  -> well-centered direction
c=np.zeros(nv2); c[-2]=-1
Aeq2=np.vstack([Aeq,np.eye(nv2)[-1]]); beq2=np.r_[np.zeros(len(Aeq)),gmax/2]
r=linprog(c,A_ub=A,b_ub=b,A_eq=Aeq2,b_eq=beq2,bounds=[(-1,1)]*57+[(-100,100)]*(3*nc)+[(None,1),(None,None)],method='highs')
print('centered: gamma',r.x[-1],'slack',r.x[-2])
x=r.x
pickle.dump(dict(choice=choice,x=x,contacts=contacts,gmax=gmax),open('centered.pkl','wb'))
om=x[:57].reshape(19,3)
print('top omega',om[0]); 
for o in range(6): print('orbit',o,'rep omega',np.round(om[1+3*o],4))
