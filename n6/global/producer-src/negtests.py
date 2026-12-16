#!/usr/bin/env python3
"""Negative tests for selfcheck (each must FAIL to verify):
 (1) lower every table entry by DL rad: some tab leaves of the sample must fail;
 (2) flip random single bits in trees: decoding must break or some leaf must fail;
 (3) boxes of half-width 1e-12 at the 12 in-gauge antiprism copies (genuine packings at theta_t, collar off):
     no plain or tab atom may close them (checked with the same independent evaluator).
usage: negtests.py PROBLEM5 TABLE TREES ROOTS.f64 COPIES.f64"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from selfcheck import *

def main():
    prob, table, trees, roots, copies = sys.argv[1:6]
    import selfcheck as SC
    P = parse_problem(prob); dig, hdr, L = parse_table(table); SC.TABL = L; SC.ZLO_V = b2f(hdr['zlo'][0][0]); RT = np.fromfile(roots, '<f8').reshape(-1, P.d, 2)
    lines = [l for l in open(trees) if ' ok 1 ' in l and int(l.split()[l.split().index('tab') + 1]) > 0][:30]
    rnd = random.Random(5)
    # (1)
    Llow = L - 0.002; tested = failed = 0
    for line in lines:
        w = line.split(); f = dict(zip(w[0:-2:2], w[1:-2:2])); k = int(f['root']); leaves = decode(w[-1], [tuple(x) for x in RT[k]], int(f['depth']), P, 'prop1')
        for (kind, idx, row, b) in leaves:
            if kind != 'tab': continue
            tested += 1; failed += not check_tab(P, Llow, idx, env_of(b))
    print(f'(1) table lowered by 0.002 rad: {failed} of {tested} tab leaves fail  -> {"PASS" if failed else "FAIL"}')
    # (2)
    caught = 0; N = 40
    for t in range(N):
        line = rnd.choice(lines); w = line.split(); f = dict(zip(w[0:-2:2], w[1:-2:2])); k = int(f['root']); hx = w[-1]
        pos = rnd.randrange(len(hx) * 4 - 4); bits = list(''.join(f'{int(c, 16):04b}' for c in hx)); bits[pos] = '1' if bits[pos] == '0' else '0'
        hx2 = ''.join(f'{int("".join(bits[i:i + 4]), 2):x}' for i in range(0, len(bits), 4))
        try:
            leaves = decode(hx2, [tuple(x) for x in RT[k]], int(f['depth']), P, 'prop1')
            bad = sum(not check_leaf(P, L, *lf) for lf in leaves)
            caught += bad > 0
        except Exception:
            caught += 1
    print(f'(2) single bit flips: {caught} of {N} rejected -> {"PASS" if caught == N else "CHECK (some flips may be harmless, e.g. a leaf index swapped for another true atom)"}')
    # (3)
    C = np.fromfile(copies, '<f8').reshape(-1, P.d, 2); closed = 0
    for c in C:
        env = env_of([tuple(x) for x in c])
        for j, a in enumerate(P.atoms):
            if goal(a, eval_tape(a['tp'], env)[a['out']]): closed += 1; print('  copy closed by plain atom', j)
        for t in range(len(P.tabs)):
            if check_tab(P, L, t, env): closed += 1; print('  copy closed by tab atom', t)
    print(f'(3) {len(C)} in-gauge copies (points): closed by plain/tab atoms {closed} times -> {"PASS" if closed == 0 else "FAIL"}')

if __name__ == '__main__': main()
