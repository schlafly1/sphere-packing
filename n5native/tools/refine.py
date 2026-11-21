#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""refine.py OUTDIR [--target SEC] [--depth D] [--maxcells N]
Cell refinement for the south half r1: start from r1 itself; a cell whose *estimated* Lean cost exceeds TARGET is
replaced by its planner-aligned top tree of depth D (`n5shard --topbox D CELL`, the cell as a fresh unit), repeatedly.
The result is ONE flat TopT of r1 (refining a leaf by a split tree keeps `topOK` valid), so it composes with a single
`topT_acc` (split across modules by genfull.py).
Cost estimate (no runs): production rfar units (work_top/units/*.unit, gen_index nodes) spread their own nodes
uniformly over their box; est(cell) = RATE * sum_u nodes_u * vol(u ∩ cell)/vol(u), RATE = Lean CPU s per production
node from the 85-unit sample (bench/s85b). Writes OUTDIR/top.json (tree, leaves = cell indices) and OUTDIR/cells.jsonl."""
import json, sys, os, subprocess, glob, numpy as np
sys.setrecursionlimit(1000000)
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
arg = lambda k, dflt: type(dflt)(sys.argv[sys.argv.index(k) + 1]) if k in sys.argv else dflt
TARGET = arg('--target', 1800.0); D = arg('--depth', 3); MAXC = arg('--maxcells', 200000)
RATE = 5807.722 / 5077749          # s per production node (bench/s85b vs gen_index)
# Record only: the cost estimate reads the C++ rfar production units and their node counts, which are not in this
# repository (set N5_RFAR_UNITS and N5_GEN_INDEX). The partition it chose is lean/N5Native/FullR1 (any partition
# is sound: `topOK` is re-checked by the kernel). It also calls the `n5bench` tool of the development tree.
U = os.environ['N5_RFAR_UNITS']; gi = json.load(open(os.environ['N5_GEN_INDEX']))
ids, LO, HI, W = [], [], [], []
for f in glob.glob(f'{U}/r1*.unit'):
    t = open(f).read().split(); u = t[0]
    v = [float.fromhex(x) * 2.0**56 for x in t[1:17]]
    ids.append(u); LO.append(v[0::2]); HI.append(v[1::2]); W.append(gi[u]['nodes'] if u in gi else 0)
LO, HI, W = np.array(LO), np.array(HI), np.array(W, float)
WID = np.maximum(HI - LO, 1.0)
def est(box):
    b = np.array(box, float)
    ov = np.clip(np.minimum(HI, b[:, 1]) - np.maximum(LO, b[:, 0]), 0, None) / WID
    return float(RATE * (W * ov.prod(axis=1)).sum())
r1 = subprocess.run(['.lake/build/bin/n5bench', '--print', '--printonly', 'units/r1.unit'], capture_output=True, text=True, cwd='.').stdout
import re
r1box = [[int(a), int(b)] for a, b in re.findall(r'⟨(-?\d+), (-?\d+)⟩', r1)]
if '--rootcell' in sys.argv:    # dry tests: refine one cell (a line of a cells.jsonl) instead of r1
    f, i = sys.argv[sys.argv.index('--rootcell') + 1].split(':'); r1box = json.loads(open(f).readlines()[int(i)])['box']
def topbox(box):
    c = json.dumps({"id": "c", "south": True, "box": box})
    return json.loads(subprocess.run(['.lake/build/bin/n5shard', '--topbox', str(D), c], capture_output=True, text=True).stdout)
ncalls = [0]
def refine(box, e):
    """returns tree node: {'leaf': box, 'est': e} or {'s','m','l','r'}"""
    if e <= TARGET or ncalls[0] >= MAXC: return {'leaf': box, 'est': e}
    ncalls[0] += 1
    t = topbox(box)
    if 'leaf' in t: return {'leaf': box, 'est': e, 'unsplittable': True}
    def walk(j):
        if 'leaf' in j: return refine(j['leaf'], est(j['leaf']))
        return {'s': j['s'], 'm': j['m'], 'l': walk(j['l']), 'r': walk(j['r'])}
    return walk(t)
tree = refine(r1box, est(r1box))
cells = []
def number(j):
    if 'leaf' in j: j['cell'] = len(cells); cells.append(j); return
    number(j['l']); number(j['r'])
number(tree)
with open(f'{out}/cells.jsonl', 'w') as f:
    for i, c in enumerate(cells): f.write(json.dumps({'id': f'c{i}', 'south': True, 'box': c['leaf'], 'est': c['est']}) + '\n')
json.dump({'r1box': r1box, 'tree': tree, 'rootcell': '--rootcell' in sys.argv}, open(f'{out}/top.json', 'w'))
E = sorted((c['est'] for c in cells), reverse=True)
print(f'cells {len(cells)}, topbox calls {ncalls[0]}, est total {sum(E)/3600:.1f} h, max {E[0]:.0f} s, '
      f'>{TARGET:.0f}s: {sum(1 for e in E if e > TARGET)}, unsplittable {sum(1 for c in cells if c.get("unsplittable"))}, '
      f'est<1s: {sum(1 for e in E if e < 1)}')
