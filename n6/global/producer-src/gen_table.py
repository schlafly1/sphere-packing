#!/usr/bin/env python3
"""Write the coarse pair table in the DRAFT 2 text format ('realfp-grid-table 1' / 'draft 1', rows start with
"L ", 'qs <fnv>' = FNV-1a 64 of the Lean-emitted witness problem), plus a raw little-endian float64 copy
(TABLE.f64, the L values as written) for n6prod and the 'table ...' line (TABLE.hdr) for the problem text.

L values: rig_h01 'lower' (ptrig already floors them at 2r - 1e-12). Draft 2 (issue E3) lets the checker
treat cells with L <= zlo as passing exactly when W.hi <= zlo, so the raw values are written by default;
--lift writes max(L, zlo) instead (equivalent for the checker, different sha256).
--lower-file F: an .npy of the same shape with lowered values (cells that failed re-certification).

usage: gen_table.py OUT.table [--qs-file QS.problem] [--lift] [--lower-file F.npy]"""
import sys, os, argparse, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from n6defs import *

def fnv64(data):
    h = 0xcbf29ce484222325
    for b in data: h = ((h ^ b) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return '%016x' % h

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('out'); ap.add_argument('--lift', action='store_true')
    ap.add_argument('--qs-file', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'qs.problem'))
    ap.add_argument('--lower-file', default=None)
    ap.add_argument('--src', default=os.path.join(RIG, 'rig_h01.npz'))
    A = ap.parse_args()
    T = np.load(A.src); L = T['lower'].astype(np.float64)
    assert L.shape == (N_CELLS, N_CELLS) and abs(float(T['h']) - 0.1) < 1e-15
    assert float(T['theta']) == THETA
    if A.lower_file: L = np.minimum(L, np.load(A.lower_file))
    nfloor = int((L <= ZLO).sum())
    if A.lift: L = np.maximum(L, ZLO)
    assert np.all(np.isfinite(L))
    assert check_header()
    qs = fnv64(open(A.qs_file, 'rb').read())
    lines = ['realfp-grid-table 1', 'draft 1', 'axes 2', 'period 2 3',
             f'axis {N_CELLS} {f2b(HLO)} {f2b(HHI)}', f'axis {N_CELLS} {f2b(HLO)} {f2b(HHI)}',
             f'zlo {f2b(ZLO)}', f'qs {qs}', f'cells {N_CELLS * N_CELLS}']
    head = ('\n'.join(lines) + '\n').encode()
    be = L.astype('>f8')                         # big-endian bit patterns
    hexrows = [b'L ' + be[i].tobytes().hex().encode() + b'\n' for i in range(N_CELLS)]
    body = head + b''.join(hexrows)
    dig = hashlib.sha256(body).hexdigest()
    with open(A.out, 'wb') as f: f.write(body); f.write(f'# sha256 {dig}\n'.encode())
    L.astype('<f8').tofile(A.out + '.f64')
    hdr = f'table {dig} {N_CELLS} {N_CELLS} 2 3 {f2b(HLO)} {f2b(HHI)} {f2b(HLO)} {f2b(HHI)} {f2b(ZLO)}'
    open(A.out + '.hdr', 'w').write(hdr + '\n')
    print(f'wrote {A.out}: {len(body)} bytes, sha256 {dig}, qs {qs}; cells at or below zlo: {nfloor}; lifted: {A.lift}')
    print(f'L min {L.min()!r} max {L.max()!r}')

if __name__ == '__main__': main()
