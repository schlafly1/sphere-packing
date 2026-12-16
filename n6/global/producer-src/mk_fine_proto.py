import os
import numpy as np, hashlib, sys
T = np.fromfile((os.environ['N6PROTO'] + '/producer/data/tab_d2.table.f64'), '<f8').reshape(1200, 1200)
z = np.load((os.environ['N6PROTO'] + '/strong/global/rig/fine/fine_h0025.npz'))
FL = np.repeat(np.repeat(T, 4, axis=0), 4, axis=1)
I, J, lf = z['I'], z['J'], z['lower_fine']
for a in range(4):
    for b in range(4): FL[4 * I + a, 4 * J + b] = np.maximum(lf[:, a, b], T[I, J])
out = sys.argv[1]; FL.astype('<f8').tofile(out); print(out, FL.shape, hashlib.sha256(open(out, 'rb').read()).hexdigest(), 'raised', int((FL > np.repeat(np.repeat(T, 4, 0), 4, 1)).sum()))
