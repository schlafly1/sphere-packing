# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np
from n3lib import *
s=np.sqrt(27985.0)
f0=np.array([-12,-3,4])/13; f1=np.array([57,-20,156])/s; f2=np.array([-388,2100,411])/(13*s)
C=lambda v: np.array([v[2],v[0],v[1]])
P1=np.c_[f0,f1,f2]; P2=np.c_[[C(v) for v in P1.T]].T; P3=np.c_[[C(v) for v in P2.T]].T
print('pinwheel det', np.linalg.det(P1), 'margin', packing_margin([P1,P2,P3]), classify([P1,P2,P3]))
fan=[E, Rx(np.pi/2), Rx(np.pi*1.2)]
print('fan', packing_margin(fan), classify(fan))
bad=[E, Rx(0.3), Rx(np.pi)]
print('overlap', packing_margin(bad), overlap_witness(E,Rx(0.3)))
# LP vs ray enumeration agreement on random pairs
rng=np.random.default_rng(0); dis=0
for _ in range(3000):
    A=rotvec(rng.normal(size=3)*2); B=rotvec(rng.normal(size=3)*2)
    m=sep_margin(A,B); t=overlap_witness(A,B)
    if (m>=-1e-9)==(t>1e-9): dis+=1
print('disagreements', dis)
