#!/usr/bin/env python3
"""export_tasks.py - local25 task files (npz + info pkl) to a flat binary for wprod.
Record per node: lo[15] hi[15] clo[15] chi[15] (f64), parent kind nt (i32), nt x (i p j a (i8) w (f64)).
kind: 0 split, 1 psatz, 2 vin (a = -1), 3 lin (w = 1), 4 fbbt (w = 1), 5 lp (HiGHS weights)."""
import sys, struct, pickle, numpy as np, os
SRC = os.environ.get('ARB_TREE', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'local25', 'cert_W2.5_wc2.5'))
def export(t, outdir):
    d = dict(np.load(f'{SRC}/t{t:05d}.npz')); info = pickle.load(open(f'{SRC}/t{t:05d}_info.pkl', 'rb'))
    n = len(d['kind']); out = [struct.pack('<i', n)]
    for k in range(n):
        out.append(np.concatenate([d['lo'][k], d['hi'][k], d['clo'][k], d['chi'][k]]).astype('<f8').tobytes())
        kind = int(d['kind'][k]); I = info[k]; terms = []
        if kind == 2: terms = [(I[1], I[2], I[3], -1, 1.0)]
        elif kind in (3, 4): e = I[1]; terms = [(e[0], e[1], e[2], e[3], 1.0)]
        elif kind == 5: terms = [(e[0], e[1], e[2], e[3], w) for e, w in zip(I[1], I[2])]
        out.append(struct.pack('<iii', int(d['parent'][k]), kind, len(terms)))
        for (i, p, j, a, w) in terms: out.append(struct.pack('<bbbbd', i, p, j, a, w))
    open(f'{outdir}/t{t:05d}.bin', 'wb').write(b''.join(out))
if __name__ == '__main__':
    outdir = sys.argv[1]; os.makedirs(outdir, exist_ok=True)
    ts = range(1024) if sys.argv[2] == 'all' else [int(x) for x in sys.argv[2].split(',')]
    for t in ts: export(t, outdir)
    print('exported', len(ts))
