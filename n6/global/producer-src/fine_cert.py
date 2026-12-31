#!/usr/bin/env python3
"""Certify refined (fine) pair-table cells with realfp's own table-cell machinery, read-only: grid/n6/tab.py's cell_box and
qs template (the same per-cell jobs as 'tab.py jobs' for tab_d2), run through realfp-grid batch (sr = 1).
Fine cell (I, J) of the N = 4800 grid: box a in [RD(I*hlo_f), RU((I+1)*hhi_f)], b likewise, w in [zlo, L_f(I, J)], hlo_f/hhi_f = 'tab.py header 4800'.
usage: fine_cert.py CELLS.i32 VALUES.f64(dense 4800^2) OUT.npz [--threads K] [--chunk C]
Writes OUT.npz: I, J, L (the value certified), ok (bool), cert_hex_len; failures listed. Restartable per chunk (OUT.parts/)."""
import sys, os, argparse, subprocess, hashlib, numpy as np
REPO = os.environ['REALFP']
def _n6_helpers():
    # realfp's former grid/n6/ (tab.py, n6ref.py) now lives in this repository, n6/realfp/;
    # fall back to REALFP/grid/n6 when REALFP is an older realfp checkout that still has it.
    here = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'realfp'))
    old = os.path.join(os.environ.get('REALFP', ''), 'grid', 'n6')
    return here if os.path.isfile(os.path.join(here, 'n6ref.py')) else old
sys.path.insert(0, _n6_helpers())
from tab import cell_box, qs_template, header_vals, fnv64
from n6ref import bits, unbits
ap = argparse.ArgumentParser(); ap.add_argument('cells'); ap.add_argument('values'); ap.add_argument('out'); ap.add_argument('--threads', type=int, default=8); ap.add_argument('--chunk', type=int, default=4000)
ap.add_argument('--qs', default=(os.environ['N6PROTO'] + '/producer/data/qs.problem')); ap.add_argument('--bin', default=REPO + '/grid/build/realfp-grid')
A = ap.parse_args()
N = 4800; hlo, hhi = header_vals(N, 2, 3); assert (bits(hlo), bits(hhi)) == ('3f3c987103b761f4', '3f3c987103b761f6')
ZLO = unbits('3ff60277ac037689'); assert fnv64(open(A.qs, 'rb').read()) == '4a3c710c65d40894'
C = np.fromfile(A.cells, '<i4').reshape(-1, 2); V = np.memmap(A.values, '<f8', 'r', shape=(N, N))
tmpl, bi = qs_template(A.qs); work = A.out + '.parts'; os.makedirs(work, exist_ok=True)
for c0 in range(0, len(C), A.chunk):
    pf_out = '%s/p%07d.npz' % (work, c0)
    if os.path.exists(pf_out): continue
    cells = []
    for (I, J) in C[c0:c0 + A.chunk]:
        L = float(V[I, J]); assert L > ZLO
        box = cell_box(int(I), int(J), hlo, hhi, hlo, hhi, ZLO, L); U = list(tmpl)
        for k in range(3): U[bi[k]] = 'box %s %s' % (bits(box[k][0]), bits(box[k][1]))
        pf = os.path.join(work, 'c_%d_%d.prob' % (I, J)); open(pf, 'w').write('\n'.join(U)); cells.append((int(I), int(J), L, pf, pf[:-5] + '.cert'))
    procs = []
    for s_ in range(A.threads):
        lst = os.path.join(work, 'list%d.txt' % s_)
        with open(lst, 'w') as f:
            for (_, _, _, pf, c) in cells[s_::A.threads]: f.write('%s %s\n' % (pf, c))
        procs.append(subprocess.Popen(['nice', '-n', '19', A.bin, 'batch', lst, '--threads', '1'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
    for p in procs: p.wait()
    I_, J_, L_, ok, hl, hs = [], [], [], [], [], []
    for (I, J, L, pf, c) in cells:
        try:
            hx = [t for t in open(c).read().split('\n') if t and not t.startswith('#')][0]; good = True
        except Exception: hx = ''; good = False
        I_.append(I); J_.append(J); L_.append(L); ok.append(good); hl.append(len(hx)); hs.append(hashlib.sha256(hx.encode()).hexdigest()[:16])
        for f in (pf, c, c + '.sha256'):
            if os.path.exists(f): os.remove(f)
    np.savez(pf_out + '.tmp.npz', I=np.array(I_, '<i4'), J=np.array(J_, '<i4'), L=np.array(L_), ok=np.array(ok), hexlen=np.array(hl), hexsha=np.array(hs))
    os.replace(pf_out + '.tmp.npz', pf_out); print('chunk', c0, 'ok', sum(ok), 'of', len(ok), flush=True)
parts = sorted(os.listdir(work)); Z = [np.load(os.path.join(work, p)) for p in parts if p.endswith('.npz')]
R = {k: np.concatenate([z[k] for z in Z]) for k in ('I', 'J', 'L', 'ok', 'hexlen', 'hexsha')}
np.savez(A.out, **R); print('total', len(R['ok']), 'ok', int(R['ok'].sum()), 'failed', [(int(a), int(b)) for a, b, o in zip(R['I'], R['J'], R['ok']) if not o][:50])
