#!/usr/bin/env python3
"""run_gen.py - parallel driver for gen_local.py (same text; slots built in worker processes)."""
import sys, os, json, hashlib, multiprocessing as mp
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_local as G

def work(s):
    i, p, j = G.slots()[s]
    out = ['conj 3\n']; sz = []
    for a in range(3):
        t, n = G.atom_block(G.gexpr(i, p, j, a), True, G.STRICT, 2); out.append(t); sz.append(n)
    return s, ''.join(out), sz

if __name__ == '__main__':
    out = sys.argv[1]; nw = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    # header and H atom from the serial code path (monkeypatch the slot loop by building pieces here)
    import math
    from fractions import Fraction
    S = G.slots()
    res = {}
    with mp.Pool(nw) as pool:
        for s, txt, sz in pool.imap_unordered(work, range(len(S))):
            res[s] = (txt, sz); print('slot', s, S[s], sz, flush=True)
    orig = G.atom_block
    cache = iter([res[s][0] for s in range(len(S))])
    # re-run main with the slot blocks taken from the workers
    def main2():
        G_main_src = None
    # replicate gen_local.main, substituting worker output for the slot loop
    import json as _j, mpmath
    from gen_local import mpq
    E = _j.load(open(os.environ.get('LOCAL25', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'local25')) + '/exact.json'))
    mpmath.mp.prec = 400
    def hull(st):
        mid, rad = st.strip('[]').split('+/-')
        m, r = mpmath.mpf(mid), mpmath.mpf(rad)
        return G.rd_q(mpq(m - r * 2)), G.ru_q(mpq(m + r * 2))
    W = float(math.nextafter(math.radians(2.5), math.inf)); wc = float(math.nextafter(math.radians(2.5), -math.inf))
    C60 = G.ru_q(mpq(mpmath.pi / 3))
    box = []
    for k in range(1, 6): box += [(-W, W), (-W, W), (-C60, C60)]
    box += [hull(E['theta']), hull(E['t']), hull(E['phi'])]
    L = ['realfp-grid-problem 5', 'draft 1', 'd %d' % G.D, 'split %d' % G.DS, 'wleaf 1', 'xcut 1', 'splitrule widest']
    L += ['box %s %s' % (G.hex16(G.fb(a)), G.hex16(G.fb(b))) for a, b in box]
    L.append('atoms %d' % (len(S) + 1))
    parts = ['\n'.join(L) + '\n'] + [res[s][0] for s in range(len(S))]
    parts.append('conj 10\n')
    for k in range(1, 6):
        cv = G.var(3 * k - 1)
        parts.append(G.atom_block(cv, True, Fraction(wc), 1)[0]); parts.append(G.atom_block(cv, False, Fraction(-wc), 1)[0])
    parts.append('tables 0\ntabatoms 0\nfams 0\nend\n')
    text = ''.join(parts)
    open(out, 'w').write(text)
    sizes = [x for s in range(len(S)) for x in res[s][1]]
    meta = dict(file=out, sha256=hashlib.sha256(text.encode()).hexdigest(), fnv1a64='%016x' % G.fnv1a64(text.encode()),
                bytes=len(text), slots=[list(s) for s in S] + ['H'], max_tape=max(sizes), min_tape=min(sizes),
                W=G.hex16(G.fb(W)), wc=G.hex16(G.fb(wc)), box=[[G.hex16(G.fb(a)), G.hex16(G.fb(b))] for a, b in box])
    json.dump(meta, open(out + '.json', 'w'), indent=1)
    print(json.dumps({k: v for k, v in meta.items() if k not in ('slots', 'box')}), flush=True)
