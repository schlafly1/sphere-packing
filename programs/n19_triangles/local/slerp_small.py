# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, sys
sys.path.insert(0,'.')
from n19geom import *
thu,Ru,ax,Rico,phi,worst=matching()
rots=[Slerp([0,1],Rot.from_matrix([Rico[i],Ru[i]])) for i in range(19)]
for t in [1e-4,1e-3,1e-2,0.05,0.1]:
    R=[s([t]).as_matrix()[0] for s in rots]
    th=np.degrees(max_theta(R,it=60))
    print(t, th-72, (th-72)/t)
