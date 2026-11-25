# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import json, numpy as np
from model2 import *
ctx.prec=200
D=json.load(open('data2.json')); C=Cert(D); X0=json.load(open('xtilde.json'))
xh=[arb(v).mid() for v in X0['x']]
cons=C.cons(((0,0,0),(0,0,0))); J0=C.jets(cons,xh); nc=len(cons)
G=np.zeros((nc,NV)); HL=np.zeros((NV,NV))
lam=np.array([float(arb(v)) for v in X0['lam']])
for k,(gl,h) in enumerate(J0):
    for a,ga in enumerate(gl):
        G[k,ga]=float(h.g[a].mid())
        for b,gb in enumerate(gl): HL[ga,gb]+=lam[k]*float(h.H[a][b].mid())
print('sv G', np.linalg.svd(G,compute_uv=False)[[0,-1]])
print('eig -HL/2', np.linalg.eigvalsh(-HL/2)[[0,1,2,-1]])
for rho in [1e-4,1e-3,3e-3,1e-2,3e-2,0.1,0.5,2]:
    print(rho, np.linalg.eigvalsh(-HL/2+rho*G.T@G)[0])
np.save('G.npy',G); np.save('HL.npy',HL)
