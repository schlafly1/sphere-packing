# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, sys
sys.path.insert(0,'.')
from n19geom import *
thu,Ru,ax,Rico,phi_,worst=matching()
B=T0(np.radians(72))
hole_dir=-np.array([0,0,1.0])
print('user counterexample vs icosahedron-19 (n19geom frame, C3 axis = z, hole at -z):')
for i in range(19):
    c=nrm(Rico[i]@B.sum(1)); om=Rot.from_matrix(Ru[i]@Rico[i].T).as_rotvec()
    v=np.cross(om,c)
    print(i,'height %.3f'%c[2],'spin %+.4f rad  center move %.4f rad  toward hole %+.3f'%(om@c,np.linalg.norm(v),(v@hole_dir)/max(np.linalg.norm(v),1e-12)))
