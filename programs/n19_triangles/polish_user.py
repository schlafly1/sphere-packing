# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import json, numpy as np, sys
from pack import Problem, T0
from ico import face_quats
d=json.load(open('ico19_packing.json'))
T=[np.array(t).T for t in d['triangles']]  # columns=vertices
T=[t if np.linalg.det(t)>0 else t[:,[0,2,1]] for t in T]
c=np.cos(np.deg2rad(d['theta_deg']))
print('edge cos user', T[0][:,0]@T[0][:,1], c/(1-c))
qs=face_quats(T, th=np.deg2rad(d['theta_deg']))
P=Problem(19,'s2')
th,q,mg,res=P.solve(np.deg2rad(d['theta_deg']-0.001), qs, maxiter=3000)
print(repr(np.degrees(th)), mg, res.message)
json.dump(dict(theta_deg=float(np.degrees(th)),qs=q.tolist()),open('user_polished.json','w'))
