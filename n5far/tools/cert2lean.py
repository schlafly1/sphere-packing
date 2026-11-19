"""Convert rfar certificate subtrees into N5Far `Tree` terms (demo / feasibility).

Fixed point: a real x is the integer floor/ceil(x * 2^80).  Box lows are rounded down, highs up; split points down
(any split point is sound in Lean).  Witnesses: 'a x y z' -> round(w * 2^60); 'q ...' -> its w0 only (first order).
Spin-free kills: the pair (a, b) the Lean test needs is found here with mpmath interval arithmetic.
"""
import lzma, sys
from fractions import Fraction
from math import floor, ceil
from mpmath import iv
iv.prec = 120
S = 1 << 80
fx = float.fromhex

def fl(x): return floor(Fraction(x) * S)
def ce(x): return ceil(Fraction(x) * S)
def wint(x): return round(Fraction(fx(x)) * (1 << 60))

def lint(n): return f"({n})" if n < 0 else str(n)

class Node:
    __slots__ = ("kind", "box", "dom", "south", "steps", "end", "kids", "r", "d", "m", "nodes")

def parse(lines, box, dom, south):
    """pre-order parse; box = [lo0..lo7, hi0..hi7] (floats); returns Node"""
    n = Node(); n.box = list(box); n.dom = {i: list(v) for i, v in dom.items()}; n.south = south; n.kids = []
    t = next(lines).split()
    if t[0] == 'C': n.kind = 'C'; n.nodes = 1; return n
    if t[0] == 'K': n.kind = 'K'; n.r = int(t[1]); n.nodes = 1; return n
    if t[0] == 'P': n.kind = 'P'; n.nodes = 1; return n
    if t[0] == 'S': n.kind = 'S'; n.steps = []; return _split(lines, n, t, dom)
    assert t[0] == 'A', t
    n.kind = 'A'; n.steps = []; dom = {i: list(v) for i, v in dom.items()}
    while True:
        t = next(lines).split()
        if t[0] == 'u':
            i, L, idx = map(int, t[1:4]); dom[i].remove((L, idx))
            ws = t[4:]; ws = ws[1:4] if ws[0] in ('a', 'q') else ws[0:3]
            n.steps.append(('u', i, L, idx, [wint(x) for x in ws]))
        elif t[0] == 'b':
            i, L, idx, j = map(int, t[1:5]); ws = t[5:]; p = 0; W = []
            while p < len(ws):
                if ws[p] in ('a', 'q'):
                    k = 4 if ws[p] == 'a' else 22
                    W.append([wint(x) for x in ws[p + 1:p + 4]]); p += k
                else:  # old format: bare 3-vectors
                    W.append([wint(x) for x in ws[p:p + 3]]); p += 3
            assert len(W) == len(dom[j]); dom[i].remove((L, idx))
            n.steps.append(('b', i, L, idx, j, W))
        elif t[0] == 'R':
            i = int(t[1]); dom[i] = [x for (L, idx) in dom[i] for x in ((L + 1, 2 * idx), (L + 1, 2 * idx + 1))]
            n.steps.append(('r', i))
        elif t[0] == 'X':
            n.end = ('X', int(t[1])); n.nodes = 1; return n
        elif t[0] == 'E':
            break
    t = next(lines).split()
    if t[0] == 'U': n.end = ('U',); n.nodes = 1; return n
    return _split(lines, n, t, dom)

def _split(lines, n, t, dom):
    d, m = int(t[1]), fx(t[2]); n.d = d; n.m = m
    l = list(n.box); l[d + 8] = m; r = list(n.box); r[d] = m
    n.kids = [parse(lines, l, dom, n.south), parse(lines, r, dom, n.south)]
    n.end = ('S',); n.nodes = 1 + sum(k.nodes for k in n.kids)
    return n

def centres(box):
    c = [[iv.mpf(0), iv.mpf(0), iv.mpf(1)]]
    for i in range(1, 5):
        t = iv.mpf([box[2 * i - 2], box[2 * i + 6]]); p = iv.mpf([box[2 * i - 1], box[2 * i + 7]])
        c.append([iv.sin(t) * iv.cos(p), iv.sin(t) * iv.sin(p), iv.cos(t)])
    return c

def kill_pair(box, r):
    if r == 1: return (0, 0)
    c = centres(box); ct1 = iv.cos(iv.mpf([box[0], box[8]])); ct4 = iv.cos(iv.mpf([box[6], box[14]]))
    best = None
    for a in range(5):
        for b in range(a + 1, 5):
            d = sum(c[a][k] * c[b][k] for k in range(3))
            if r == 2: m = d.a - iv.mpf(1) / 7
            elif r == 3: m = d.a - ct1.b if (a, b) != (0, 1) else None
            else: m = ct4.a - d.b if a == 1 else None
            if m is not None and (best is None or m.a > best[0]): best = (m.a, a, b)
    return best[1:]

def lbox(box):
    return "[" + ", ".join(f"⟨{lint(fl(box[j]))}, {lint(ce(box[j + 8]))}⟩" for j in range(8)) + "]"

def ldom(dom):
    return "[" + ", ".join("[" + ", ".join(f"({L}, {k})" for (L, k) in dom[i]) + "]" for i in range(1, 5)) + "]"

def lw(w): return f"({lint(w[0])}, {lint(w[1])}, {lint(w[2])})"

def lstep(s):
    if s[0] == 'u': return f".u {s[1]} {s[2]} {s[3]} {lw(s[4])}"
    if s[0] == 'b': return f".b {s[1]} {s[2]} {s[3]} {s[4]} [" + ", ".join(lw(w) for w in s[5]) + "]"
    return f".r {s[1]}"

def lterm(n):
    if n.kind == 'C': return ".collar"
    if n.kind == 'K':
        a, b = kill_pair(n.box, n.r); return f"(.kill {n.r} {a} {b})"
    if n.kind == 'P': raise ValueError("delegated subtree")
    if n.end[0] == 'U': raise ValueError("open leaf")
    if n.end[0] == 'X': tail = f"(.empty {n.end[1]})"
    else: tail = f"(.split {n.d} {lint(fl(n.m))} {lterm(n.kids[0])} {lterm(n.kids[1])})"
    if n.kind == 'S': return tail
    return f"(.ac [" + ", ".join(lstep(s) for s in n.steps) + f"] {tail})"

def load(path):
    f = lzma.open(path, 'rt') if path.endswith('.xz') else open(path)
    hdr = f.readline().split(); vals = [fx(x) for x in hdr[2:18]]
    box = vals[0::2] + vals[1::2]
    dom = {i: [(4, k) for k in range(16)] for i in range(1, 5)}
    sys.setrecursionlimit(1000000)
    root = parse(iter(f), box, dom, hdr[18] == 'south=1')
    return hdr[1], root

def walk(n):
    yield n
    for k in n.kids: yield from walk(k)

def leaf_theorem(name, n):
    s = "true" if n.south else "false"
    return (f"theorem {name} : chkWith inCollar killOK {s}\n  {lbox(n.box)}\n  {ldom(n.dom)}\n  {lterm(n)} = true := by\n"
            f"  decide +kernel\n")
