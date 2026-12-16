#!/usr/bin/env python3
"""Write the N=6 search problem as 'realfp-grid-problem 5' (draft 1) text.

STAND-IN: per the draft (section 1), the real problem text must come from Lean (problemTextX of a
Lean XProb value). Until lean's emitter exists, this script builds the same atoms as expression
DAGs, compiles them to version-4 style tapes (op a b triples, interval constants as bit pairs), and
writes the text. It also writes problem_atoms.lean.txt, a Lean-like rendering of every atom, which
is what the Lean XProb value should encode; once Lean emits the file, the producer reads that file
instead (n6prod reads only the text, never these Python objects).

Variables x0..x14: (t_k, psi_k, sigma_k) for k = 1..5. Triangle 0 = pole, spin 0.
Plain atoms (17): 14 closest-pair (pairs != (0,1)), 3 order. Tab atoms (15): one per pair.
Family (1): geocollar, c = 10 row constants (tc_k, psic_k), K = 4320 rows, r = 5 atoms.

usage: gen_problem.py OUTDIR [--collar 2.0] [--eps 1e-9] [--table TABLEFILE]"""
import sys, os, argparse, hashlib, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from n6defs import *

class E:
    __slots__ = ('op', 'a', 'b', 'v')
    def __init__(s, op, a=None, b=None, v=None): s.op, s.a, s.b, s.v = op, a, b, v
    def key(s): return (s.op, id(s.a) if s.a is not None else None, id(s.b) if s.b is not None else None, s.v)
    def __add__(s, o): return E('add', s, o)
    def __sub__(s, o): return E('sub', s, o)
    def __mul__(s, o): return E('mul', s, o)
    def __neg__(s): return E('neg', s)
_cache = {}
def H(e):                       # hash-cons so structurally equal subterms share one node
    k = (e.op, id(e.a) if e.a is not None else None, id(e.b) if e.b is not None else None, e.v)
    if k not in _cache: _cache[k] = e
    return _cache[k]
def var(i): return H(E('var', v=i))
def const(lo, hi=None): return H(E('const', v=(lo, lo if hi is None else hi)))
def add(a, b): return H(E('add', a, b))
def sub(a, b): return H(E('sub', a, b))
def mul(a, b): return H(E('mul', a, b))
def neg(a): return H(E('neg', a))
FN = {'sin': 2, 'cos': 3, 'atan': 4, 'acos': 12}
def fn(name, a): return H(E('fn', a, v=FN[name]))
sin = lambda a: fn('sin', a); cos = lambda a: fn('cos', a); acos = lambda a: fn('acos', a)
OPC = {'var': 0, 'const': 1, 'add': 2, 'sub': 3, 'mul': 4, 'neg': 5, 'fn': 9}

def tape(outs):
    """compile expressions to (consts, code, out registers); operands precede uses; shared nodes once."""
    reg = {}; code = []; consts = []; cidx = {}
    def go(e):
        if id(e) in reg: return reg[id(e)]
        if e.op == 'var': ins = (0, e.v, 0)
        elif e.op == 'const':
            if e.v not in cidx: cidx[e.v] = len(consts); consts.append(e.v)
            ins = (1, cidx[e.v], 0)
        elif e.op in ('add', 'sub', 'mul'): x = go(e.a); y = go(e.b); ins = (OPC[e.op], x, y)
        elif e.op == 'neg': ins = (5, go(e.a), 0)
        elif e.op == 'fn': ins = (9, go(e.a), e.v)
        code.append(ins); reg[id(e)] = len(code) - 1; return reg[id(e)]
    rs = [go(e) for e in outs]
    return consts, code, rs

def lean_of(e):
    if e.op == 'var': return f'(.var {e.v})'
    if e.op == 'const':
        lo, hi = e.v
        return f'(.const {lo!r})' if lo == hi else f'(.iconst {lo!r} {hi!r})'
    if e.op == 'neg': return f'(.neg {lean_of(e.a)})'
    if e.op == 'fn': return f'(.{[k for k, v in FN.items() if v == e.v][0]} {lean_of(e.a)})'
    return f'(.{e.op} {lean_of(e.a)} {lean_of(e.b)})'

# ---- the geometry
def tri(k):
    """(t, psi, sigma) expressions of triangle k (0 = pole)."""
    if k == 0: return None
    b = 3 * (k - 1); return var(b), var(b + 1), var(b + 2)
def pair_exprs(i, j):
    """(d, s0, Y0, X0, s1, Y1, X1) for pair i < j, exactly the shape of rigbnb.pair_q."""
    tj, pj, sj = tri(j)
    if i == 0:
        st = sin(tj)
        d = tj                                            # d(T0, Tj) = t_j exactly
        s0, Y0, X0 = const(0.0), mul(st, sin(pj)), mul(st, cos(pj))   # bearing of j from the pole
        s1, Y1, X1 = sj, const(0.0), neg(st)              # bearing of the pole from j (= pi)
        return d, s0, Y0, X0, s1, Y1, X1
    ti, pi_, si = tri(i)
    ci, sni, cj, snj = cos(ti), sin(ti), cos(tj), sin(tj)
    D = sub(pj, pi_); cD, sD = cos(D), sin(D)
    d = acos(add(mul(ci, cj), mul(mul(sni, snj), cD)))
    Y0 = mul(snj, sD); X0 = sub(mul(mul(ci, snj), cD), mul(sni, cj))
    Y1 = mul(sni, neg(sD)); X1 = sub(mul(mul(cj, sni), cD), mul(snj, ci))
    return d, si, Y0, X0, sj, Y1, X1
PAIRS = [(i, j) for i in range(6) for j in range(i + 1, 6)]
NEG_TINY = -5e-324                 # RD(0 - 2^-1100) = -2^-1074
POS_TINY = 5e-324                  # RU(0 + 2^-1100) =  2^-1074

def build(collar_deg=2.0, eps=1e-9, table_line=None):
    global _cache; _cache = {}
    plain = []                     # (name, expr, 'le'/'ge', c)
    t1 = var(0)
    for (i, j) in PAIRS:
        if (i, j) == (0, 1): continue
        d = pair_exprs(i, j)[0]
        plain.append((f'closest({i},{j})', sub(d, t1), 'le', NEG_TINY))
    for k in range(2, 5):
        plain.append((f'order({k},{k+1})', sub(tri(k)[0], tri(k + 1)[0]), 'ge', POS_TINY))
    tabs = [(f'pair({i},{j})', pair_exprs(i, j)) for (i, j) in PAIRS]
    cW, Weff = collar_const(collar_deg, mp.mpf(eps))
    fam = []
    for k in range(1, 6):
        tk, pk, _ = tri(k); tc, pc = var(15 + 2 * (k - 1)), var(16 + 2 * (k - 1))
        e = sub(cos(sub(tk, tc)), mul(mul(sin(tk), sin(tc)), sub(const(1.0), cos(sub(pk, pc)))))
        fam.append((f'collar({k})', e, 'ge', cW))
    return plain, tabs, fam, cW, Weff

def weights():
    w = []
    for k in range(5): w += [('c', 1.0), ('sinmax', 3 * k, 1.0), ('c', 1.0)]
    return w

def atom_block(expr, goal, c):
    consts, code, rs = tape([expr])
    L = [f'goal {goal} {f2b(c)}', 'ord 0', f'consts {len(consts)}'] + [f'{f2b(a)} {f2b(b)}' for a, b in consts]
    L += [f'tape {len(code)}'] + [f'{o} {a} {b}' for o, a, b in code] + ['outs 1', str(rs[0]), 'econds 0', 'conds 0']
    return L

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('outdir'); ap.add_argument('--collar', type=float, default=2.0)
    ap.add_argument('--eps', type=float, default=1e-9); ap.add_argument('--table', default=None)
    A = ap.parse_args(); os.makedirs(A.outdir, exist_ok=True)
    plain, tabs, fam, cW, Weff = build(A.collar, A.eps)
    import numpy as np
    CP = all_copies()
    L = ['realfp-grid-problem 5', 'draft 1', 'd 15', 'splitrule weighted', 'weights 15']
    for w in weights(): L.append(f'c {f2b(w[1])}' if w[0] == 'c' else f'sinmax {w[1]} {f2b(w[2])}')
    for lo, hi in box0(): L.append(f'box {f2b(lo)} {f2b(hi)}')
    L.append(f'atoms {len(plain)}')
    for nm, e, g, c in plain: L += atom_block(e, g, c)
    if A.table:
        hdr = open(A.table + '.hdr').read().strip()     # written by gen_table.py: the 'table ...' line
        L += ['tables 1', hdr]
    else: L += ['tables 0']
    L.append(f'tabatoms {len(tabs)}')
    for nm, ex in tabs:
        consts, code, rs = tape(list(ex))
        L += ['tab 0', f'consts {len(consts)}'] + [f'{f2b(a)} {f2b(b)}' for a, b in consts]
        L += [f'tape {len(code)}'] + [f'{o} {a} {b}' for o, a, b in code] + ['outs 7', ' '.join(map(str, rs)), 'axes arg arg']
    L.append('fams 1'); L.append(f'fam 10 {len(CP)} {len(fam)}')
    for nm, e, g, c in fam: L += atom_block(e, g, c)
    for row in CP:
        vals = []
        for k in range(5):
            for u in (0, 1): x = float(row[k][u]); vals += [f2b(x), f2b(x)]   # degenerate rows (eps = C6 distance)
        L.append(' '.join(vals))
    L.append('end')
    txt = '\n'.join(L) + '\n'
    open(os.path.join(A.outdir, 'problem5.txt'), 'w').write(txt)
    fnv = 0xcbf29ce484222325
    for byte in txt.encode():
        fnv ^= byte; fnv = (fnv * 0x100000001b3) & 0xffffffffffffffff
    with open(os.path.join(A.outdir, 'problem_atoms.lean.txt'), 'w') as f:
        f.write('-- N=6 atoms (Lean-like rendering for the XProb value; stand-in until Lean emits problemTextX)\n')
        for nm, e, g, c in plain: f.write(f'-- {nm}: goal {g} {c!r} (bits {f2b(c)})\n{lean_of(e)}\n')
        for nm, ex in tabs: f.write(f'-- tab {nm}: (w, s0, Y0, X0, s1, Y1, X1)\n' + '\n'.join(lean_of(x) for x in ex) + '\n')
        for nm, e, g, c in fam: f.write(f'-- fam {nm}: goal {g} {c!r} (bits {f2b(c)}); vars 15..24 = row constants\n{lean_of(e)}\n')
    print(f'wrote problem5.txt: {len(txt)} bytes, fnv {fnv:016x}; plain {len(plain)}, tab {len(tabs)}, fam rows {len(CP)}, c_W {f2b(cW)} (W_eff {mp.nstr(mp.degrees(Weff), 15)} deg)')
    open(os.path.join(A.outdir, 'problem5.fnv'), 'w').write(f'{fnv:016x}\n')

if __name__ == '__main__': main()
