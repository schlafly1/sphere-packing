# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Re-run the hybrid sampling of n3_sample.py (same seed) and inspect configurations classified SSM."""
import sys, itertools, numpy as np
from n3lib import E, Rx, classify, packing_margin, shared_axes, kind
from n3batch import packing_margin_batch
from n3param import frame_ij_with
rng = np.random.default_rng(7); N = int(sys.argv[1]); idx9 = [(i, j) for i in range(3) for j in range(3)]
for (i, j), (k, l) in itertools.product(idx9, idx9):
    for root in (0, 1):
        b = rng.uniform(0, 2 * np.pi, N)
        b[: N // 10] = np.radians(rng.choice([0, 90, 180, 270], N // 10))
        R2 = np.array([Rx(x) for x in b]); w = R2[:, :, k]
        R3 = frame_ij_with(i, j, w, l, rng.uniform(0, 2 * np.pi, N), root)
        m = packing_margin_batch([np.broadcast_to(E, (N, 3, 3)).copy(), R2, R3])
        for s in np.where(m >= -1e-9)[0]:
            Rs = [E, R2[s], R3[s]]
            if classify(Rs) == 'SSM':
                dev = [1 - np.max(np.abs(Rs[a].T @ Rs[c])) for a, c in [(0, 1), (0, 2), (1, 2)]]
                print('SSM sample: b=%.6f deg, margin=%.3e, 1-max|dot| per pair=%s' % (np.degrees(b[s]) % 360, m[s], ['%.2e' % d for d in dev]))
                print('  strict margin (tol 0):', packing_margin(Rs), ' kinds at tol 1e-12:', [kind(Rs[a], Rs[c], 1e-12) for a, c in [(0, 1), (0, 2), (1, 2)]])
