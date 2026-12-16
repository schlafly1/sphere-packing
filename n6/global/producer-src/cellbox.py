#!/usr/bin/env python3
"""Table cell boxes, draft 1 section 4.2, with the draft's exact reference rounding:
cell (i, j) = [RD(i*hlo0), RU((i+1)*hhi0)] x [RD(j*hlo1), RU((j+1)*hhi1)] x [zlo, L[i][j]].
Each axis edge depends on one index only, so the 1201 edges per axis are computed once with exact
Fractions and reused.

usage:
  cellbox.py check TABLE                    header test, edge containment vs ptrig's boxes, stats
  cellbox.py sample TABLE TMPL OUTDIR N SEED   write N random non-vacuous cells as format-4 problems
                                            (TMPL = a 3-variable qs problem; its 3 box lines are
                                            replaced) plus list files for 'realfp-grid batch'
  cellbox.py rows TABLE I0 I1 OUT.f64       all boxes of rows I0..I1-1 (n1 x 3 x 2 binary64 per row)"""
import sys, os, math, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import numpy as np
from n6defs import rd, ru, f2b, b2f, check_header, ZLO, N_CELLS
from selfcheck import parse_table

def edges(n, hlo, hhi):
    lo = [rd(F(i) * F(hlo)) for i in range(n)]          # RD(0 * h) = 0
    hi = [ru(F(i + 1) * F(hhi)) for i in range(n)]
    return lo, hi
def cell_box(i, j, E0, E1, zlo, L):
    return [(E0[0][i], E0[1][i]), (E1[0][j], E1[1][j]), (zlo, L)]

def load(tfile):
    dig, hdr, L = parse_table(tfile)
    ax = [(int(a[0]), b2f(a[1]), b2f(a[2])) for a in hdr['axis']]
    zlo = b2f(hdr['zlo'][0][0])
    return dig, ax, zlo, L

def main():
    mode = sys.argv[1]
    dig, ax, zlo, L = load(sys.argv[2])
    E = [edges(*a) for a in ax]
    if mode == 'check':
        assert all(check_header(n, hlo, hhi) for n, hlo, hhi in ax), 'header test fails'
        h = math.radians(0.1); ok = True; worst = 0.0
        for e, (n, hlo, hhi) in enumerate(ax):
            lo, hi = E[e]
            for i in range(n):
                # ptrig cell (i*h - 1e-9, (i+1)*h + 1e-9) must contain the exact box edges (so its L carries over)
                if not (i * h - 1e-9 <= lo[i] and hi[i] <= (i + 1) * h + 1e-9): ok = False
                worst = max(worst, abs(lo[i] - i * h), abs(hi[i] - (i + 1) * h))
            # the rounded edges enclose the real cell [i p/n, (i+1) p/n]: guaranteed by hlo <= p/n <= hhi (header test)
        vac = int((L <= zlo).sum())
        print(f'table {dig[:16]}...: header ok; exact boxes inside ptrig boxes: {ok}; max |edge - i*h| = {worst:.3e}; vacuous cells (L <= zlo): {vac} of {L.size}')
        print('edge examples (axis 0, i = 0, 1, 1199):', [(f2b(E[0][0][i]), f2b(E[0][1][i])) for i in (0, 1, 1199)])
    elif mode == 'sample':
        tmpl, out, N, seed = sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
        T = open(tmpl).read().split('\n'); bi = [k for k, s in enumerate(T) if s.startswith('box ')]; assert len(bi) == 3
        os.makedirs(out, exist_ok=True); rng = np.random.default_rng(seed)
        cand = np.argwhere(L > zlo); pick = cand[rng.choice(len(cand), size=N, replace=False)]
        names = []
        with open(os.path.join(out, 'cells.tsv'), 'w') as f:
            for i, j in pick:
                i, j = int(i), int(j); b = cell_box(i, j, E[0], E[1], zlo, float(L[i, j]))
                U = list(T)
                for k in range(3): U[bi[k]] = f'box {f2b(b[k][0])} {f2b(b[k][1])}'
                nm = f'c_{i}_{j}'; open(os.path.join(out, nm + '.prob'), 'w').write('\n'.join(U)); names.append(nm)
                f.write(f'{nm}\t{i}\t{j}\t' + '\t'.join(f2b(x) for bb in b for x in bb) + '\n')
        for s in range(8):
            with open(os.path.join(out, f'list{s}.txt'), 'w') as f:
                for nm in names[s::8]: f.write(f'{out}/{nm}.prob {out}/{nm}.cert\n')
        print(len(names), 'cell problems written')
    elif mode == 'rows':
        i0, i1, outf = int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
        n1 = ax[1][0]; A = np.zeros((i1 - i0, n1, 3, 2))
        for i in range(i0, i1):
            for j in range(n1): A[i - i0, j] = cell_box(i, j, E[0], E[1], zlo, float(L[i, j]))
        A.astype('<f8').tofile(outf); print(A.shape, 'written')

if __name__ == '__main__': main()
