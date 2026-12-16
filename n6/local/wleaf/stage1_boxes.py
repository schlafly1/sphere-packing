#!/usr/bin/env python3
"""stage1_boxes.py - the Stage-1 slabs as search roots for wprod --search.
Domain (problem box, split variables): a_k, b_k in [-W, W], c_k in [-C60, C60]. Stage-1 box S = local25 top.pkl 'start'.
The top of the full tree cuts c_1 at S.lo (slab below = root 0), then at S.hi (slab above = root 1), then c_2 ... c_5.
Slab 2m+side has c_k (k = m+1) outside S, c_1..c_{k-1} already inside S, c_{k+1}..c_5 over the whole domain."""
import os
import pickle, json, numpy as np, struct
P = json.load(open('local25w.problem.json'))
box = [[struct.unpack('>d', bytes.fromhex(a))[0], struct.unpack('>d', bytes.fromhex(b))[0]] for a, b in P['box'][:15]]
top = pickle.load(open(os.environ.get('ARB_TREE', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'local25', 'cert_W2.5_wc2.5')) + '/top.pkl', 'rb'))
slo, shi = top['start']
for q in range(15):
    assert box[q][0] <= slo[q] and shi[q] <= box[q][1], q
    if q % 3 != 2: assert box[q][0] == slo[q] and box[q][1] == shi[q], q
cur = np.array(box); out = []; meta = []
for k in range(1, 6):
    q = 3 * k - 1
    for side in (0, 1):
        lo, hi = cur[:, 0].copy(), cur[:, 1].copy()
        if side == 0: hi[q] = slo[q]; cur[q, 0] = slo[q]
        else: lo[q] = shi[q]; cur[q, 1] = shi[q]
        out.append(np.concatenate([lo, hi])); meta.append(dict(k=k, var=q, side=side, c_deg=[float(np.degrees(lo[q])), float(np.degrees(hi[q]))]))
assert np.array_equal(cur[:, 0], slo) and np.array_equal(cur[:, 1], shi)
np.array(out, '<f8').tofile('stage1_slabs.f64')
json.dump(dict(start_lo=list(map(float, slo)), start_hi=list(map(float, shi)), slabs=meta), open('stage1_slabs.json', 'w'), indent=1)
print(json.dumps(meta))
