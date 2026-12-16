#!/usr/bin/env python3
"""Pass 0 (mode A, E7): assemble the chunk v5 file and the roots file from n6prod --top output, and check them
with an independent decoder (own code, shares only selfcheck's reference split rule and leaf checks).

  mkchunk.py PROBLEM5 TABLE PREFIX [--cuts] [--auto] [--sample-jobs N] [--out-prefix OUT]
    PREFIX.top / .rec / .open.f64 / .open.depth come from n6prod --top L.
  writes OUT.chunk (realfp-grid chunk v5, section 6.3) and OUT.roots (realfp-grid-roots 1, section 6.2), both with sha256 trailer.
  checks: top bits decode to exactly the records (kind, depth), the open leaves' boxes equal PREFIX.open.f64 bit for bit,
  and N sampled job records are true (mpmath). With --cuts the top uses the proposed E2 form '1' split | '01 v s [t i j]' cut | '00' record."""
import sys, os, struct, hashlib, argparse, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import selfcheck as SC
from selfcheck import *

def fnv64(data):
    h = 0xcbf29ce484222325
    for b in data: h = ((h ^ b) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return '%016x' % h
ROWS_SHA = '226e6edd9d72aba2e5f2dd0f7cee6180c4c38bd7446bb6ecd687f20398c076a0'   # [D4] section 6.4 rows source
ROWS_LINE = '# rows n6_best.json sha256 ' + ROWS_SHA
def f2b(x): return struct.pack('>d', x).hex()

def decode_top(topbits, recs, box0, P, cuts, L):
    bits = ''.join(f'{int(c, 16):04b}' for c in topbits); pos = [0]
    def rd(w):
        v = 0
        for _ in range(w):
            v = 2 * v + (int(bits[pos[0]]) if pos[0] < len(bits) else 0); pos[0] += 1
        return v
    stack = [(list(box0), 0)]; ri = 0; jobs = []; opens = []; nsplit = ncut = 0
    while stack:
        b, l = stack.pop()
        if rd(1):
            v = split_var_w(b, l, P.weights); mm = midF(*b[v]); nsplit += 1
            lb = list(b); lb[v] = (b[v][0], mm); rb = list(b); rb[v] = (mm, b[v][1])
            stack.append((rb, l + 1)); stack.append((lb, l + 1)); continue
        if cuts and rd(1):                       # cut
            v = rd(wOf(P.d)); s = rd(2); lo, hi = b[v]; mm = midF(lo, hi)
            if s == 3: t_ = rd(wOf(len(P.tables))); assert t_ == 0; i_ = rd(wOf(L.shape[0])); j_ = rd(wOf(L.shape[1])); p = float(L[i_, j_])
            else: p = {0: midF(lo, mm), 1: mm, 2: midF(mm, hi)}[s]
            assert lo < p < hi
            lb = list(b); lb[v] = (lo, p); rb = list(b); rb[v] = (p, hi); ncut += 1
            stack.append((rb, l + 1)); stack.append((lb, l + 1)); continue
        kind, depth, hx = recs[ri]; ri += 1
        assert depth == l, f'record {ri}: depth {depth} != {l}'
        (jobs if kind == 'job' else opens).append((b, l, hx))
    assert ri == len(recs), 'unused records'
    rest = bits[pos[0]:]; assert len(rest) < 4 and set(rest) <= {'0'}
    return jobs, opens, nsplit, ncut

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('problem'); ap.add_argument('table'); ap.add_argument('prefix')
    ap.add_argument('--no-cuts', dest='cuts', action='store_false', default=True); ap.add_argument('--auto', action='store_true')
    ap.add_argument('--sample-jobs', type=int, default=3000); ap.add_argument('--emit-jobs', action='store_true', help='write OUT.jobs.f64 / OUT.jobs.trees (job records as roots + tree lines) for verify_lean'); ap.add_argument('--out-prefix', default=None)
    A = ap.parse_args(); out = A.out_prefix or A.prefix
    P = parse_problem(A.problem); dig, hdr, L = parse_table(A.table)
    SC.TABL = L; SC.ZLO_V = b2f(hdr['zlo'][0][0]); SC.AUTO_OK = A.auto
    pf = fnv64(open(A.problem, 'rb').read())
    top = open(A.prefix + '.top').read().strip()
    recs = []
    for line in open(A.prefix + '.rec'):
        w = line.split()
        recs.append(('job', int(w[1]), w[2]) if w[0] == 'job' else ('open', int(w[1]), None))
    jobs, opens, nsplit, ncut = decode_top(top, recs, P.box0, P, A.cuts, L)
    R = np.fromfile(A.prefix + '.open.f64', '<f8').reshape(-1, P.d, 2); D = np.fromfile(A.prefix + '.open.depth', '<i4')
    assert len(R) == len(opens) == len(D)
    for k, (b, l, _) in enumerate(opens):
        assert D[k] == l and all(R[k, i, 0] == b[i][0] and R[k, i, 1] == b[i][1] for i in range(P.d)), f'root {k} box mismatch'
    print(f'decoded top: {nsplit} splits, {ncut} cuts, {len(jobs)} job records, {len(opens)} open leaves; open boxes == n6prod roots bit for bit')
    # chunk v5
    L5 = ['# realfp-grid chunk v5', '# draft 2', '# problem fnv ' + pf, '# campaign pass 0 index 0', ROWS_LINE, 'root -',
          'box ' + ' '.join(f2b(x) for lo, hi in P.box0 for x in (lo, hi)), 'top ' + top]
    for kind, depth, hx in recs: L5.append(f'job {depth} {hx}' if kind == 'job' else f'open {depth}')
    L5.append(f'end {len(jobs)} {len(opens)}')
    body = ('\n'.join(L5) + '\n').encode(); open(out + '.chunk', 'wb').write(body + f'# sha256 {hashlib.sha256(body).hexdigest()}\n'.encode())
    # roots file (open leaves in preorder = the chunk's open records)
    R5 = ['realfp-grid-roots 1', 'draft 2', ROWS_LINE, 'problem fnv ' + pf, f'd {P.d}', f'roots {len(opens)}']   # [D4] draft 2: per-root depth
    for k in range(len(opens)): R5.append(f'{int(D[k])} ' + ' '.join(f2b(float(x)) for i in range(P.d) for x in R[k, i]))
    body = ('\n'.join(R5) + '\n').encode(); open(out + '.roots', 'wb').write(body + f'# sha256 {hashlib.sha256(body).hexdigest()}\n'.encode())
    import json
    summ = dict(pass_=0, problem_fnv=pf, rows_source='n6_best.json', rows_sha256=ROWS_SHA, chunk=out + '.chunk',
                chunk_sha256=hashlib.sha256(open(out + '.chunk', 'rb').read()).hexdigest(), roots=out + '.roots',
                roots_sha256=hashlib.sha256(open(out + '.roots', 'rb').read()).hexdigest(), jobs=len(jobs), opens=len(opens),
                splits=nsplit, cuts=ncut, depth_min=int(D.min()), depth_max=int(D.max()))
    json.dump(summ, open(out + '.summary.json', 'w'), indent=1)
    print(f'wrote {out}.chunk ({os.path.getsize(out + ".chunk")} bytes) and {out}.roots ({os.path.getsize(out + ".roots")} bytes); problem fnv {pf}')
    if A.emit_jobs:
        arr = np.array([[x for lo_hi in b for x in lo_hi] for (b, l, hx) in jobs], dtype='<f8'); arr.tofile(out + '.jobs.f64')
        with open(out + '.jobs.trees', 'w') as f:
            for k, (b, l, hx) in enumerate(jobs): f.write(f'open 0 root {k} depth {l} ok 1 hex {hx}\n')
        print('wrote', out + '.jobs.f64', len(jobs), 'job records')
    # sampled job records: decode the job tree on the node's box and check every leaf with mpmath
    rnd = random.Random(11); sel = rnd.sample(jobs, min(A.sample_jobs, len(jobs))); bad = 0; nl = 0
    for (b, l, hx) in sel:
        for lf in decode(hx, b, l, P, 'prop1' if A.cuts else 'draft1'):
            nl += 1
            if not check_leaf(P, L, *lf): bad += 1
    print(f'job records checked (mpmath): {len(sel)} of {len(jobs)} records, {nl} leaves, {bad} bad')

if __name__ == '__main__': main()
