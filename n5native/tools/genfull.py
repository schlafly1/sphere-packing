#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""genfull.py REFINEDIR NAME [--modules K] [--part P] [--only J]
Lean layout of the full `Acc uR1` proof from refine.py output (top.json, cells.jsonl), under N5Native/<NAME>/:
  C<k>.lean  cell modules (import N5Native.GenAndChk only): `def c_i : UnitB`, `theorem ok_i : genAndChk c_i = true
             := by native_decide`; cells packed into K modules by LPT on the estimated cost (+0.5 s per cell).
  T<j>.lean  part modules: the top tree is cut into parts of <= P leaves; `acc_p<j> : Acc (part box) :=
             topT_acc _ sub (by decide) ⟨genAndChk_acc _ ok_i, …, trivial⟩` (imports Assemble + its cells' C modules).
  Root.lean  `acc_r1 : Acc uR1 := topT_acc uR1 rootTree (by decide) ⟨acc_p…⟩`, `far_root : FarSearchClaimRoot`.
  N5.lean    (imports Root + N5Native.Final/FinalUnique) `n5` and `n5_unique`, unconditional.
--only J: test layout with only part J (its cells repacked into K modules, no Root/N5).
Writes NAME/plan.json: module -> cells, est seconds (for the multi-host plan)."""
import json, sys, os, heapq
HEADER = ('/-\nCopyright (c) 2026 Roger Schlafly. All rights reserved.\n'
          'Released under Apache 2.0 license as described in the file LICENSE.\n-/\n')
sys.setrecursionlimit(1000000)
R, NAME = sys.argv[1], sys.argv[2]
arg = lambda k, dflt: type(dflt)(sys.argv[sys.argv.index(k) + 1]) if k in sys.argv else dflt
K = arg('--modules', 150); PL = arg('--part', 800); ONLY = arg('--only', -1)
T = json.load(open(f'{R}/top.json')); C = [json.loads(l) for l in open(f'{R}/cells.jsonl')]
def setb(b, d, lo=None, hi=None):
    b = [list(x) for x in b]
    if lo is not None: b[d][0] = lo
    if hi is not None: b[d][1] = hi
    return b
def nleaves(j): return 1 if 'leaf' in j else nleaves(j['l']) + nleaves(j['r'])
parts = []                                  # (box, subtree)
def cut(j, box):
    if nleaves(j) <= PL: parts.append((box, j)); return {'part': len(parts) - 1}
    return {'s': j['s'], 'm': j['m'], 'l': cut(j['l'], setb(box, j['s'], hi=j['m'])), 'r': cut(j['r'], setb(box, j['s'], lo=j['m']))}
rootT = cut(T['tree'], T['r1box'])
def cellsof(j): return [j['cell']] if 'leaf' in j else cellsof(j['l']) + cellsof(j['r'])
pcells = [cellsof(s) for _, s in parts]
use = range(len(parts)) if ONLY < 0 else [ONLY]
ucells = [i for p in use for i in pcells[p]]
# LPT packing
heap = [(0.0, k, []) for k in range(K)]; heapq.heapify(heap)
for i in sorted(ucells, key=lambda i: -C[i]['est']):
    t, k, l = heapq.heappop(heap); l.append(i); heapq.heappush(heap, (t + C[i]['est'] + 0.5, k, l))
mods = sorted([(k, l, t) for t, k, l in heap if l])
modof = {}
for k, l, t in mods:
    for i in l: modof[i] = k
dd = f'N5Native/{NAME}'; os.makedirs(dd, exist_ok=True)
for f in os.listdir(dd):
    if f.endswith('.lean'): os.remove(f'{dd}/{f}')
ns = f'N5Native.{NAME}'
lit = lambda b: '⟨true, [' + ', '.join(f'⟨{a}, {c}⟩' for a, c in b) + ']⟩'
for k, l, t in mods:
    out = ['import N5Native.GenAndChk', f'/-! cells, estimated {t/3600:.2f} h -/', f'namespace {ns}', 'open N5Native N5F64']
    for i in sorted(l):
        out += [f'def c_{i} : UnitB := {lit(C[i]["box"])}', f'theorem ok_{i} : genAndChk c_{i} = true := by native_decide']
    open(f'{dd}/C{k}.lean', 'w').write(HEADER + '\n'.join(out + [f'end {ns}', '']))
def tlit(j):
    if 'leaf' in j: return f'(.leaf c_{j["cell"]})'
    if 'part' in j: return f'(.leaf pu_{j["part"]})'
    return f'(.split {j["s"]} {j["m"]} {tlit(j["l"])} {tlit(j["r"])})'
for p in use:
    box, sub = parts[p]; cs = pcells[p]
    out = ['import N5Native.Assemble'] + [f'import {ns}.C{k}' for k in sorted({modof[i] for i in cs})]
    out += ['set_option maxRecDepth 1000000', f'namespace {ns}', 'open N5Native N5F64',
            f'def pu_{p} : UnitB := {lit(box)}', f'def pt_{p} : TopT := {tlit(sub)}',
            f'theorem acc_p{p} : Acc pu_{p} := topT_acc pu_{p} pt_{p} (by decide) ⟨'
            + ', '.join(f'genAndChk_acc _ ok_{i}' for i in cs) + ', trivial⟩', f'end {ns}', '']
    open(f'{dd}/T{p}.lean', 'w').write(HEADER + '\n'.join(out))
if T.get('rootcell'):     # dry test on one r1 cell: compose all parts into Acc of that cell
    out = ['import N5Native.Assemble'] + [f'import {ns}.T{p}' for p in range(len(parts))]
    out += ['set_option maxRecDepth 1000000', f'namespace {ns}', 'open N5Native N5F64',
            f'def rootU : UnitB := {lit(T["r1box"])}', f'def rootT : TopT := {tlit(rootT)}',
            'theorem acc_root : Acc rootU := topT_acc rootU rootT (by decide) ⟨' + ', '.join(f'acc_p{p}' for p in range(len(parts))) + ', trivial⟩',
            '#print axioms acc_root', f'end {ns}', '']
    open(f'{dd}/Root.lean', 'w').write(HEADER + '\n'.join(out))
elif ONLY < 0:
    out = ['import N5Native.Assemble'] + [f'import {ns}.T{p}' for p in range(len(parts))]
    out += ['set_option maxRecDepth 1000000', f'namespace {ns}', 'open N5Native N5F64',
            f'def rootT : TopT := {tlit(rootT)}',
            'theorem acc_r1 : Acc uR1 := topT_acc uR1 rootT (by decide) ⟨' + ', '.join(f'acc_p{p}' for p in range(len(parts))) + ', trivial⟩',
            'theorem far_root : N5Pilot.AC.FarSearchClaimRoot := farSearchClaimRoot_of_r1 acc_r1',
            '#print axioms far_root', f'end {ns}', '']
    open(f'{dd}/Root.lean', 'w').write(HEADER + '\n'.join(out))
    open(f'{dd}/N5.lean', 'w').write(HEADER + '\n'.join([f'import {ns}.Root', 'import N5Native.Final', 'import N5Native.FinalUnique',
        f'namespace {ns}', 'open Real SphereTriangles N5Pilot N5Pilot.Geom N5Pilot.Seam N5Pilot.AC N5Native',
        # explicit statements (copied from N5Native.Final / FinalUnique); `theorem n5 := ...` does not parse
        '', '/-- **N = 5** (existence form): every packing of five triangles with parameter -1/8 is congruent to one realizing the',
        'extremal pose family (from the far-search claim, proved here by the sharded `native_decide` run). -/',
        'theorem n5 (P : FiveTrianglePacking (-1 / 8)) :', '    ∃ P\' : FiveTrianglePacking (-1 / 8), Congr P P\' ∧',
        '      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ,', '        (∀ n : Fin 5, PoseMatches (P\'.triangles (σ n)) x n) ∧',
        '        (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub :=', '  n5_of_r1 acc_r1 P',
        '', '/-- **N = 5 uniqueness**: every such packing is congruent to the explicit configuration `vtx`. -/',
        'theorem n5_unique (P : FiveTrianglePacking (-1 / 8)) :', '    ∃ P\' : FiveTrianglePacking (-1 / 8), Congr P P\' ∧',
        '      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧', '        ∀ (n : Fin 5) (p : Fin 3), (P\'.triangles (σ n)).v p = toVec (vtx n p) :=',
        '  n5_unique_of_r1 acc_r1 P',
        '', '#print axioms n5', '#print axioms n5_unique', f'end {ns}', '']))
json.dump({'modules': {f'C{k}': {'cells': l, 'est_s': t} for k, l, t in mods}, 'parts': {f'T{p}': pcells[p] for p in use}},
          open(f'{dd}/plan.json', 'w'))
ts = [t for _, _, t in mods]
print(f'parts {len(parts)} (used {len(list(use))}), cells {len(ucells)}, modules {len(mods)}, est total {sum(ts)/3600:.1f} h, '
      f'module est max {max(ts)/3600:.2f} h min {min(ts)/3600:.2f} h')
