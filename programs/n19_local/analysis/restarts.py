# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, sys, json, time
from pack import Problem
from geom import load
seed=int(sys.argv[1]); n=int(sys.argv[2]); scales=[float(x) for x in sys.argv[3].split(',')]
th0,qs0=load('user_polished.json'); P=Problem(19,'s2'); rng=np.random.default_rng(seed)
out=open(f'restart_{seed}.jsonl','a')
for t in range(n):
    sc=scales[t%len(scales)]; t0=time.time()
    qs=qs0+rng.normal(scale=sc,size=qs0.shape)
    th,q,mg,res=P.solve(th0-np.deg2rad(float(sys.argv[4]) if len(sys.argv)>4 else 0.3),qs,maxiter=2000)
    print(f'scale {sc} theta {np.degrees(th):.12f} margin {mg:.1e} it {res.nit} {res.message} {time.time()-t0:.0f}s',flush=True)
    out.write(json.dumps(dict(seed=seed,t=t,scale=sc,theta_deg=float(np.degrees(th)),margin=float(mg),qs=q.tolist()))+'\n'); out.flush()
