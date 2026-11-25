# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, json
from scipy.linalg import null_space
from exact2 import Hybrid
from geom import load
th,qs=load(); H=Hybrid(th,qs); nz=H.nz; cons=H.cons_list((0,0,0)); G=H.jac(cons)
Aeq=np.zeros((3,nz)); Aeq[:,1:4]=np.eye(3)
d=null_space(np.vstack([G,np.eye(nz)[0],Aeq]),rcond=1e-9)[:,0]
W=d[1:58].reshape(19,3); W=W-W.mean(0)  # remove global rotation (least squares)
names={int(k):v for k,v in json.load(open('orbits.json'))['names'].items()}
Ts=H.M.Ts; C=np.array([t.sum(1) for t in Ts]); C/=np.linalg.norm(C,axis=1)[:,None]
s=np.abs(W).max(); W/=np.linalg.norm(W,axis=1).max()
for i in sorted(range(19),key=lambda i:names[i]):
    tw=W[i]@C[i]; tr=np.linalg.norm(W[i]-tw*C[i])
    print(names[i],'twist %+.3f  center drift %.3f'%(tw,tr))
