# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Dense sampling of the hybrid (SMM) and pinwheel (MMM) branches via the explicit parametrization
of n3param.py, all index branches, both roots.  Writes n3_sample.json."""
import sys, json, itertools
import numpy as np
from n3lib import E, Rx, classify, kind, zero_pairs, packing_margin
from n3batch import packing_margin_batch
from n3param import frame_ij, frame_ij_with

rng = np.random.default_rng(7)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
TOL = 1e-9
CTOL = 1e-12   # shared-axis tolerance on 1-|dot| (samples are exact to ~1e-15; 1e-7 misread 2 near-degenerate hybrids as SSM)
idx9 = [(i, j) for i in range(3) for j in range(3)]
out = {}

# ---- hybrids: T1=E, T2=Rx(b) (shares e1 with T1), T3 with T3[i,j]=0 and (Rx(b)^T T3)[k,l]=0 ----
hyb = dict(samples=0, valid=0, by_class={}, branches_valid=set(), b_range=[999, -999], b_special={})
ex_h = []
for (i, j), (k, l) in itertools.product(idx9, idx9):
    for root in (0, 1):
        b = rng.uniform(0, 2 * np.pi, N)
        b[: N // 10] = np.radians(rng.choice([0, 90, 180, 270], N // 10))   # same-frame sub-branch
        R2 = np.array([Rx(x) for x in b])
        w = R2[:, :, k]
        R3 = frame_ij_with(i, j, w, l, rng.uniform(0, 2 * np.pi, N), root)
        R1 = np.broadcast_to(E, (N, 3, 3)).copy()
        m = packing_margin_batch([R1, R2, R3])
        hyb['samples'] += N
        for s in np.where(m >= -TOL)[0]:
            Rs = [E, R2[s], R3[s]]
            c = classify(Rs, CTOL)
            hyb['valid'] += 1
            hyb['by_class'][c] = hyb['by_class'].get(c, 0) + 1
            if c == 'hybrid':
                hyb['branches_valid'].add((i, j, k, l))
                bd = np.degrees(b[s]) % 360
                if abs(bd - round(bd)) < 1e-9 and round(bd) % 90 == 0:
                    hyb['b_special'][int(round(bd))] = hyb['b_special'].get(int(round(bd)), 0) + 1
                else:
                    hyb['b_range'] = [min(hyb['b_range'][0], bd), max(hyb['b_range'][1], bd)]
                if len(ex_h) < 3:
                    ex_h.append(dict(b=float(bd), R3=R3[s].round(8).tolist()))
hyb['branches_valid'] = len(hyb['branches_valid'])
out['hybrid_sampling'] = hyb; out['hybrid_examples'] = ex_h
print('hybrids', hyb, flush=True)

# ---- pinwheels: T1=E, T2[i,j]=0, T3[k,l]=0, T2_m . T3_n = 0 ----
pin = dict(samples=0, valid=0, by_class={}, branches_valid=set(), min_abs_dot_offdiag=[])
for (i, j), (k, l), (mm, nn) in itertools.product(idx9, idx9, idx9):
    for root in (0, 1):
        n2 = N // 4
        R2 = frame_ij(i, j, rng.uniform(0, 2 * np.pi, n2), rng.uniform(0, 2 * np.pi, n2))
        w = R2[:, :, mm]
        R3 = frame_ij_with(k, l, w, nn, rng.uniform(0, 2 * np.pi, n2), root)
        R1 = np.broadcast_to(E, (n2, 3, 3)).copy()
        m = packing_margin_batch([R1, R2, R3])
        pin['samples'] += n2
        for s in np.where(m >= -TOL)[0]:
            Rs = [E, R2[s], R3[s]]
            c = classify(Rs, CTOL)
            pin['valid'] += 1
            pin['by_class'][c] = pin['by_class'].get(c, 0) + 1
            if c == 'pinwheel':
                pin['branches_valid'].add((i, j, k, l, mm, nn))
pin['branches_valid'] = len(pin['branches_valid'])
del pin['min_abs_dot_offdiag']
out['pinwheel_sampling'] = pin
print('pinwheels', pin, flush=True)
json.dump(out, open('n3_sample.json', 'w'), indent=1)
