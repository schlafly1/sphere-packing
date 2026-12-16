#!/usr/bin/env python3
"""Independent self-check of n6prod / n6prod_fine trees (no code shared with n6prod). selfcheck.py + the proposed fine leaf:
   01110 + t-escape (wOf(NT) ones) + t: tab atom t on the refined table (--fine FILE.f64 N, dense N x N, real cells [k p/N, (k+1) p/N]).
   --all-fine checks every fine leaf (other leaves sampled, --max-leaves-per-root); --cells-out writes the refined cells the fine leaves used.

1. Parses the problem text and the table text file (verifies the table's sha256 trailer and the
   header line in the problem).
2. Decodes each tree with the grammar of draft 1 section 3.1 (or the prop1 cut extension) and the
   split rule copied verbatim from the draft's reference Python (section 3.2), so a split that the
   C producer chose differently would put every later leaf on the wrong box.
3. Re-evaluates every leaf (or a random subset per root) with mpmath intervals at 120 bits, every
   operation widened outward by 2^-100 (1 + |x|), so each enclosure is rigorous:
     plain: goal on the atom's enclosure; tab: W.hi <= L over every cell met by the real angle
     range, where the bearing range is computed by a DIFFERENT method from argMod2 (corner angles of
     the (X, Y) rectangle around its center angle) and the cells are the real cells [k p/n, (k+1) p/n]
     with p = 2 pi / 3 from mpmath's pi; fam: every collar atom >= c_W on the row's box.
   This checks that each leaf's mathematical claim is true. It does not prove that realfp's checker
   (binary64 directed rounding) also accepts it; that needs rfg_x_leaf / realfp-grid verify.
usage: selfcheck.py PROBLEM5 TABLE TREES [--enc draft1|prop1] [--max-leaves-per-root N] [--seed S]"""
import sys, struct, hashlib, argparse, random, math, time
import numpy as np
import mpmath as mp
mp.mp.prec = 120
EPS = mp.mpf(2) ** -100
def b2f(h): return struct.unpack('>d', bytes.fromhex(h))[0]

# ---------- rigorous mp intervals ----------
class I:
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi): s.lo, s.hi = lo, hi
def wid(lo, hi): return I(lo - EPS * (1 + abs(lo)), hi + EPS * (1 + abs(hi)))
def pt(x): x = mp.mpf(x); return I(x, x)
def add(a, b): return wid(a.lo + b.lo, a.hi + b.hi)
def sub(a, b): return wid(a.lo - b.hi, a.hi - b.lo)
def mul(a, b):
    p = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi]; return wid(min(p), max(p))
def neg(a): return I(-a.hi, -a.lo)
def inv(a):
    if a.lo <= 0 <= a.hi: return I(mp.mpf('-inf'), mp.mpf('inf'))
    return wid(1 / a.hi, 1 / a.lo)
HALFPI = mp.pi / 2
def cos_i(a):
    if a.hi - a.lo >= 2 * mp.pi: return I(mp.mpf(-1), mp.mpf(1))
    lo = min(mp.cos(a.lo), mp.cos(a.hi)); hi = max(mp.cos(a.lo), mp.cos(a.hi))
    k = mp.ceil(a.lo / mp.pi)
    while k * mp.pi <= a.hi:
        if int(k) % 2 == 0: hi = mp.mpf(1)
        else: lo = mp.mpf(-1)
        k += 1
    r = wid(lo, hi); return I(max(r.lo, mp.mpf(-1)), min(r.hi, mp.mpf(1)))
def sin_i(a): return cos_i(I(a.lo - HALFPI, a.hi - HALFPI)) if True else None
def sin_i(a):
    # independent of cos_i: critical points at pi/2 + k pi
    if a.hi - a.lo >= 2 * mp.pi: return I(mp.mpf(-1), mp.mpf(1))
    lo = min(mp.sin(a.lo), mp.sin(a.hi)); hi = max(mp.sin(a.lo), mp.sin(a.hi))
    k = mp.ceil((a.lo - HALFPI) / mp.pi)
    while HALFPI + k * mp.pi <= a.hi:
        if int(k) % 2 == 0: hi = mp.mpf(1)
        else: lo = mp.mpf(-1)
        k += 1
    r = wid(lo, hi); return I(max(r.lo, mp.mpf(-1)), min(r.hi, mp.mpf(1)))
def acos_i(a):
    c = lambda x: mp.acos(max(mp.mpf(-1), min(mp.mpf(1), x)))
    return wid(c(a.hi), c(a.lo))
def atan_i(a): return wid(mp.atan(a.lo), mp.atan(a.hi))
FNS = {2: sin_i, 3: cos_i, 4: atan_i, 12: acos_i}

def eval_tape(tp, env):
    consts, code = tp; R = []
    for (op, a, b) in code:
        if op == 0: R.append(env[a])
        elif op == 1: R.append(I(mp.mpf(consts[a][0]), mp.mpf(consts[a][1])))
        elif op == 2: R.append(add(R[a], R[b]))
        elif op == 3: R.append(sub(R[a], R[b]))
        elif op == 4: R.append(mul(R[a], R[b]))
        elif op == 5: R.append(neg(R[a]))
        elif op == 7: R.append(mul(R[a], inv(R[b])))
        elif op == 9: R.append(FNS[b](R[a]))
        elif op == 11: R.append(inv(R[a]))
        else: raise ValueError(f'op {op}')
    return R

# ---------- parsing ----------
class Prob: pass
def parse_problem(fn):
    L = open(fn).read().split('\n'); p = [0]
    def nx(): s = L[p[0]]; p[0] += 1; return s
    P = Prob()
    assert nx() == 'realfp-grid-problem 5' and nx() == 'draft 1'
    P.d = int(nx().split()[1]); s_ = nx(); P.auto = (s_ == 'auto 1')   # [D4] flag line
    if P.auto: s_ = nx()
    assert s_ == 'splitrule weighted'; nx()
    P.weights = []
    for i in range(P.d):
        w = nx().split()
        P.weights.append(('c', b2f(w[1])) if w[0] == 'c' else ('sinmax', int(w[1]), b2f(w[2])))
    P.box0 = [tuple(b2f(x) for x in nx().split()[1:3]) for i in range(P.d)]
    def tape():
        nk = int(nx().split()[1]); consts = [tuple(b2f(x) for x in nx().split()) for _ in range(nk)]
        nc = int(nx().split()[1]); code = [tuple(int(x) for x in nx().split()) for _ in range(nc)]
        no = int(nx().split()[1]); outs = [int(x) for x in nx().split()]; assert len(outs) == no
        return (consts, code), outs
    def patom():
        g = nx().split(); nx()
        tp, outs = tape(); nx(); k = int(nx().split()[1]); [nx() for _ in range(k)]
        return dict(upper=g[1] == 'le', c=b2f(g[2]), tp=tp, out=outs[0])
    P.atoms = [patom() for _ in range(int(nx().split()[1]))]
    P.tables = [nx().split()[1:] for _ in range(int(nx().split()[1]))]
    P.tabs = []
    for _ in range(int(nx().split()[1])):
        t = int(nx().split()[1]); tp, outs = tape(); ax = nx().split()[1:]
        P.tabs.append(dict(tab=t, tp=tp, outs=outs, arg=[a == 'arg' for a in ax]))
    P.fams = []
    for _ in range(int(nx().split()[1])):
        c, K, r = map(int, nx().split()[1:])
        atoms = [patom() for _ in range(r)]
        rows = [[b2f(x) for x in nx().split()] for _ in range(K)]
        P.fams.append(dict(c=c, K=K, atoms=atoms, rows=rows))
    assert nx() == 'end'
    return P
def parse_table(fn):
    raw = open(fn, 'rb').read(); i = raw.rindex(b'# sha256 '); body = raw[:i]
    dig = raw[i + 9:].strip().decode(); assert hashlib.sha256(body).hexdigest() == dig, 'table sha256 mismatch'
    lines = body.split(b'\n'); hdr = {}
    k = 0
    while not lines[k].startswith(b'cells'):
        w = lines[k].decode().split(); hdr.setdefault(w[0], []).append(w[1:]); k += 1
    k += 1; n0 = int(hdr['axis'][0][0]); n1 = int(hdr['axis'][1][0])
    assert all(x.startswith(b'L ') for x in lines[k:k + n0]) and lines[k + n0:] == [b''], 'rows must start with "L "'
    L = np.frombuffer(bytes.fromhex(b''.join(x[2:] for x in lines[k:k + n0]).decode()), dtype='>f8').reshape(n0, n1).astype(np.float64)
    return dig, hdr, L

# ---------- reference split rule (draft 1 section 3.2, verbatim) ----------
PI = struct.unpack('>d', bytes.fromhex('400921fb54442d18'))[0]
def m_sin(lo, hi):
    if hi >= 1.0 and lo <= PI - 1.0: return 1.0
    return min(max(min(lo, PI - lo), min(hi, PI - hi)), 1.0)
def split_var_w(box, l, weights):
    d = len(box); best = None; bs = None
    for t in range(d):
        i = (l % d + t) % d; lo, hi = box[i]
        if not lo < hi: continue
        wt = weights[i][1] if weights[i][0] == 'c' else weights[i][2] * m_sin(*box[weights[i][1]])
        s = (hi - lo) * wt
        if best is None or bs < s: best, bs = i, s
    return l % d if best is None else best
def midF(lo, hi): return lo * 0.5 + hi * 0.5
def wOf(n): return 0 if n <= 1 else (n - 1).bit_length()

TABL = None; ZLO_V = None; AUTO_OK = False
def decode(hexs, box, l0, P, enc):
    """yield (kind, index, row, box) for every leaf in preorder; checks the grammar."""
    bits = ''.join(f'{int(c, 16):04b}' for c in hexs); pos = [0]
    def rd(w):
        v = 0
        for _ in range(w):
            v = 2 * v + (int(bits[pos[0]]) if pos[0] < len(bits) else 0); pos[0] += 1
        return v
    k, m, F = len(P.atoms), len(P.tabs), len(P.fams)
    out = []
    stack = [(list(box), l0)]
    while stack:
        b, l = stack.pop()
        if rd(1):
            v = split_var_w(b, l, P.weights); mm = midF(*b[v])
            lb = list(b); lb[v] = (b[v][0], mm); rb = list(b); rb[v] = (mm, b[v][1])
            stack.append((rb, l + 1)); stack.append((lb, l + 1)); continue
        c = (rd(1), rd(1))
        if c == (0, 0):
            j = rd(wOf(k)); assert j < k; out.append(('plain', j, None, b)); continue
        if c == (0, 1): raise ValueError('centred leaf')
        if c == (1, 0):
            if not AUTO_OK: raise ValueError('second-order leaf')
            out.append(('auto', None, None, b)); continue     # proposal: 010 = first plain-then-tab atom that passes
        if rd(1) == 0: raise ValueError('mono node')
        if rd(1) == 0:
            t = rd(wOf(m))
            if t == (1 << wOf(m)) - 1 and t >= m:
                t = rd(wOf(m)); assert t < m; out.append(('fine', t, None, b)); continue
            assert t < m; out.append(('tab', t, None, b)); continue
        if enc == 'prop1' and rd(1) == 1:
            v = rd(wOf(P.d)); s = rd(2); lo, hi = b[v]; mm = midF(lo, hi)
            if s == 3: t_ = rd(wOf(len(P.tables))); assert t_ == 0; i_ = rd(wOf(TABL.shape[0])); j_ = rd(wOf(TABL.shape[1])); p = float(TABL[i_, j_])
            else: p = {0: midF(lo, mm), 1: mm, 2: midF(mm, hi)}[s]
            assert lo < p < hi
            lb = list(b); lb[v] = (lo, p); rb = list(b); rb[v] = (p, hi)
            stack.append((rb, l + 1)); stack.append((lb, l + 1)); continue
        f = rd(wOf(F)); r = rd(wOf(P.fams[f]['K'])); assert r < P.fams[f]['K']
        out.append(('fam', f, r, b))
    rest = bits[pos[0]:]
    assert len(rest) < 4 and set(rest) <= {'0'}, f'{len(rest)} trailing bits'
    return out

# ---------- leaf checks ----------
def env_of(box): return [I(mp.mpf(lo), mp.mpf(hi)) for lo, hi in box]
def goal(a, F): return (F.hi <= a['c']) if a['upper'] else (F.lo >= a['c'])
P_MP = 2 * mp.pi / 3
def arg_range(X, Y):
    """enclosure of a representative of arg(X + iY) over the rectangle, by corner angles around the
    center angle (the rectangle must not contain 0). None if it does."""
    if X.lo <= 0 <= X.hi and Y.lo <= 0 <= Y.hi: return None
    if not all(map(mp.isfinite, (X.lo, X.hi, Y.lo, Y.hi))): return None
    c0 = mp.atan2((Y.lo + Y.hi) / 2, (X.lo + X.hi) / 2)
    rel = []
    for x in (X.lo, X.hi):
        for y in (Y.lo, Y.hi):
            a = mp.atan2(y, x) - c0
            while a > mp.pi: a -= 2 * mp.pi
            while a < -mp.pi: a += 2 * mp.pi
            rel.append(a)
    return wid(c0 + min(rel), c0 + max(rel))
def cells(U, n):
    k0 = int(mp.floor(U.lo / (P_MP / n))); k1 = int(mp.floor(U.hi / (P_MP / n)))
    return None if k1 - k0 + 1 >= n else (k0, k1)
def check_tab(P, L, t, env):
    ta = P.tabs[t]; R = eval_tape(ta['tp'], env); o = ta['outs']
    W = R[o[0]]; rng = []
    for e in range(2):
        S, Y, X = R[o[1 + 3 * e]], R[o[2 + 3 * e]], R[o[3 + 3 * e]]
        if ta['arg'][e]:
            A = arg_range(X, Y)
            if A is None: rng.append(None); continue
            U = sub(S, A)
        else: U = S
        rng.append(cells(U, L.shape[e]))
    n0, n1 = L.shape
    ii = range(n0) if rng[0] is None else [k % n0 for k in range(rng[0][0], rng[0][1] + 1)]
    jj = range(n1) if rng[1] is None else [k % n1 for k in range(rng[1][0], rng[1][1] + 1)]
    sub_ = L[np.ix_(list(ii), list(jj))]
    if L is FINEL and USED is not None:
        ia = np.array(list(ii)); ja = np.array(list(jj)); R = FINEL[np.ix_(ia, ja)] > COARSE_UP[np.ix_(ia // SUBF, ja // SUBF)]
        for a_, b_ in zip(*np.nonzero(R)): USED.add((int(ia[a_]), int(ja[b_])))
    # draft 2 (E3), literally: every cell in range has W.hi <= zlo, or (zlo < L and W.hi <= L)
    if W.hi <= mp.mpf(ZLO_V): return True
    m = float(sub_.min())
    return bool(ZLO_V < m and W.hi <= mp.mpf(m))
def check_leaf(P, L, kind, idx, row, box):
    env = env_of(box)
    if kind == 'plain':
        a = P.atoms[idx]; return goal(a, eval_tape(a['tp'], env)[a['out']])
    if kind == 'tab': return check_tab(P, L, idx, env)
    if kind == 'fine': return check_tab(P, FINEL, idx, env)
    if kind == 'auto':
        return any(goal(a, eval_tape(a['tp'], env)[a['out']]) for a in P.atoms) or any(check_tab(P, L, t, env) for t in range(len(P.tabs)))
    fam = P.fams[idx]; rv = fam['rows'][row]
    env2 = env + [I(mp.mpf(rv[2 * u]), mp.mpf(rv[2 * u + 1])) for u in range(fam['c'])]
    return all(goal(a, eval_tape(a['tp'], env2)[a['out']]) for a in fam['atoms'])

FINEL = None; COARSE_UP = None; SUBF = 4; USED = None
def main():
    ap = argparse.ArgumentParser(); ap.add_argument('problem'); ap.add_argument('table'); ap.add_argument('trees', nargs='+')
    ap.add_argument('--enc', default='prop1'); ap.add_argument('--max-leaves-per-root', type=int, default=400)
    ap.add_argument('--fine', nargs=2, default=None); ap.add_argument('--all-fine', action='store_true'); ap.add_argument('--cells-out', default=None)
    ap.add_argument('--seed', type=int, default=1); ap.add_argument('--auto', action='store_true'); ap.add_argument('--depths', default=None); ap.add_argument('--roots', default=None, help='ROOTS.f64 to cross-check root boxes')
    A = ap.parse_args(); rnd = random.Random(A.seed)
    global TABL, ZLO_V, AUTO_OK
    P = parse_problem(A.problem); dig, hdr, L = parse_table(A.table); TABL = L; ZLO_V = b2f(hdr['zlo'][0][0]); AUTO_OK = A.auto
    if A.auto: assert P.auto, '--auto needs the D4 flag line auto 1'
    assert P.tables and P.tables[0][0] == dig, 'problem table line does not name this table'
    assert b2f(hdr['zlo'][0][0]) == b2f(P.tables[0][9])
    global FINEL, COARSE_UP, SUBF, USED
    if A.fine:
        n = int(A.fine[1]); FINEL = np.fromfile(A.fine[0], '<f8').reshape(n, n); FINEL = np.maximum(FINEL, ZLO_V); SUBF = n // L.shape[0]; COARSE_UP = np.maximum(L, ZLO_V)
        USED = set() if A.cells_out else None
    RT = np.fromfile(A.roots, dtype='<f8').reshape(-1, P.d, 2) if A.roots else None
    tot = dict(roots=0, leaves=0, checked=0, bad=0, kinds={}); t0 = time.time()
    for fn in A.trees:
        for line in open(fn):
            w = line.split(); f = dict(zip(w[0:-2:2], w[1:-2:2])); hexs = w[-1] if w[-2] == 'hex' else ''
            if f.get('ok') != '1': continue
            k = int(f['root']); box = [tuple(x) for x in RT[k]] if RT is not None else None
            leaves = decode(hexs, box, int(f['depth']), P, A.enc)
            if 'plain' in f:
                nl = int(f['plain']) + int(f['tab']) + int(f['fam']) + int(f.get('fine', 0))
                assert len(leaves) == nl, (k, len(leaves), nl)
                assert sum(1 for x in leaves if x[0] == 'fine') == int(f.get('fine', 0))
            fl = [x for x in leaves if x[0] == 'fine'] if A.all_fine else []; ot = [x for x in leaves if x[0] != 'fine'] if A.all_fine else leaves
            sel = fl + (ot if len(ot) <= A.max_leaves_per_root else rnd.sample(ot, A.max_leaves_per_root))
            for (kind, idx, row, b) in sel:
                ok = check_leaf(P, L, kind, idx, row, b)
                tot['kinds'][kind] = tot['kinds'].get(kind, 0) + 1
                if not ok:
                    tot['bad'] += 1
                    if tot['bad'] <= 10: print('BAD leaf', k, kind, idx, row, [(struct.pack('>d', lo).hex(), struct.pack('>d', hi).hex()) for lo, hi in b][:3], flush=True)
            tot['roots'] += 1; tot['leaves'] += len(leaves); tot['checked'] += len(sel)
    tot['secs'] = round(time.time() - t0, 1)
    if A.fine and A.cells_out: np.array(sorted(USED), dtype='<i4').reshape(-1, 2).tofile(A.cells_out); tot['fine_cells_used'] = len(USED)
    print(tot)

if __name__ == '__main__': main()
