#!/usr/bin/env python3
"""Lower-and-retry for refined cells that realfp-grid batch could not certify at the rig value (as 'tab.py jobs' says: lower L and retry).
Ladder: L - d for d in DELTAS (never below the coarse parent value); a cell that fails every rung falls back to the coarse value
(inherited, covered by tab_d2's own certificate). Writes data/fine/cert/lower_v2.npz (I, J, L_new, rung) and the v2 dense file."""
import numpy as np, subprocess, os, sys, shutil
P = (os.environ['N6PROTO'] + '/producer'); os.chdir(P)
F = np.fromfile('data/fine/cert/failed_v1.i32', '<i4').reshape(-1, 2)
T = np.fromfile('data/tab_d2.table.f64', '<f8').reshape(1200, 1200)
V1 = np.memmap('data/fine/tab_fine_v1.f64', '<f8', 'r', shape=(4800, 4800))
DELTAS = [1e-5, 3e-5, 1e-4, 2e-4, 4e-4, 7e-4]
newL = {}; rung = {}; todo = [tuple(x) for x in F.tolist()]
for r, d in enumerate(DELTAS):
    if not todo: break
    pad = 'data/fine/cert/rung%d' % r; shutil.rmtree(pad + '.npz.parts', ignore_errors=True)
    W = np.memmap(pad + '.f64', '<f8', 'w+', shape=(4800, 4800)); cells = []
    for (I, J) in todo:
        v = float(V1[I, J]) - d; c = float(T[I // 4, J // 4])
        if v > c: W[I, J] = v; cells.append((I, J))
    W.flush(); del W
    if not cells: break
    np.array(cells, '<i4').tofile(pad + '.i32')
    subprocess.run(['python3', 'src/fine_cert.py', pad + '.i32', pad + '.f64', pad + '.npz', '--threads', '6', '--chunk', '5000'], check=True, stdout=open(pad + '.log', 'w'))
    z = np.load(pad + '.npz'); okc = set()
    for I, J, L, o in zip(z['I'], z['J'], z['L'], z['ok']):
        if o: newL[(int(I), int(J))] = float(L); rung[(int(I), int(J))] = r; okc.add((int(I), int(J)))
    todo = [c for c in todo if c not in okc]; os.remove(pad + '.f64')
    print('rung', r, 'delta', d, 'tried', len(cells), 'ok', len(okc), 'left', len(todo), flush=True)
for (I, J) in todo: newL[(I, J)] = float(T[I // 4, J // 4]); rung[(I, J)] = -1
K = sorted(newL); np.savez('data/fine/cert/lower_v2.npz', I=np.array([k[0] for k in K], '<i4'), J=np.array([k[1] for k in K], '<i4'), L=np.array([newL[k] for k in K]), rung=np.array([rung[k] for k in K]))
print('fallback to coarse', len(todo))
