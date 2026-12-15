
import os
import sys, math, itertools, collections
sys.path.insert(0,(os.environ['N6PROTO'] + '/conventions')); 
import numpy as np
sys.dont_write_bytecode=True
sys.path.insert(0,(os.environ['N6PROTO'] + '/producer/src'))
import n6defs as N
CP = N.all_copies()
key = lambda r: tuple(np.round(CP[r].ravel(), 8))
grp = collections.defaultdict(list)
for r in range(4320): grp[key(r)].append(r)
print('distinct', len(grp), 'class sizes', collections.Counter(len(v) for v in grp.values()))
dec = lambda r: (r//720, (r//360)%2, (r//120)%3, r%120)
ex = next(iter(grp.values())); print('one class (a,refl,m,permidx):', [dec(r) for r in ex])
print('distinct with refl=0 only:', len({key(r) for r in range(4320) if dec(r)[1]==0}), ' refl=1 only:', len({key(r) for r in range(4320) if dec(r)[1]==1}), ' union=', len(grp))
print('distinct with a=0 only:', len({key(r) for r in range(4320) if dec(r)[0]==0}))
print('classes mixing refl 0 and 1:', sum(1 for v in grp.values() if len({dec(r)[1] for r in v})==2), 'of', len(grp))
print('classes with several a:', collections.Counter(len({dec(r)[0] for r in v}) for v in grp.values()))
print('classes with several m:', collections.Counter(len({dec(r)[2] for r in v}) for v in grp.values()))
# which triangles lie on the 3-fold axis and what the orbit structure is
import json
V=np.array(json.load(open((os.environ['N6PROTO'] + '/strong/global/rig/n6_best.json')))['vertices']); C=np.array([v.sum(0)/np.linalg.norm(v.sum(0)) for v in V])
print(np.round(C@C.T,4))
# table symmetry
T=np.fromfile((os.environ['N6PROTO'] + '/producer/data/tab_d2.table.f64'),dtype='<f8').reshape(1200,1200)
print('table: max|L-L^T|', np.abs(T-T.T).max(), ' max|L(i,j)-L(n-1-i,n-1-j)|', np.abs(T-T[::-1,::-1]).max(), ' min', T.min(), 'max', T.max())
# theta_t vs theta*
th=N.THETA; ts=math.radians(96.000227945755203110934617840390807)
print('theta_t', th, 'theta*', ts, 'diff', ts-th, ' theta_t deg', math.degrees(th))

