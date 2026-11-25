# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Generate N19Opt/Feasible.lean from feasible.json (adapted from programs/n19_triangles/gen_lean.py)."""
import json, itertools
d = json.load(open('feasible.json'))
cn, cd = d['c']; p, s = d['t']
pairs = list(itertools.combinations(range(19), 2))
def tup(v): return "(%s, %s, %s)" % tuple(v)
src = open('../../n19_triangles/gen_lean.py').read()
L = []
L.append(f"""/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  An explicit near-optimal packing of nineteen congruent equilateral spherical triangles.

  This is the locally optimal N = 19 packing `P*` (vertex angle θ* ≈ 72.0289377397°), shrunk
  concentrically by about 5·10⁻²¹ in edge cosine and made exact: every vertex has rational
  coordinates and lies exactly on the unit sphere, all 19 triangles are exactly equilateral with
  the same edge cosine `cFeas`, and every pair is strictly separated by a plane through the origin
  with an integer normal.  The edge cosine `c*` of `P*` satisfies `0 < cFeas - c* < 10⁻²⁰`
  (numerical: c* comes from the interval certificate, it is not proved in Lean).

  Construction: the reference triangle `(a,b,b), (b,a,b), (b,b,a)` with
  `a = (s² - 2p²)/(s² + 2p²)`, `b = 2ps/(s² + 2p²)`, `p/s = {p}/{s}`, moved by nineteen
  rational rotations given by integer quaternions of size about 10³⁰.

  All integer facts are checked by `decide +kernel`, that is, by evaluation in the Lean kernel.
-/
module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic

@[expose] public section

namespace SphereTriangles
namespace N19Opt

open SphericalTriangle

noncomputable section

/-- A vector with integer coordinates `p` divided by `D`. -/
def V (D : ℤ) (p : ℤ × ℤ × ℤ) : Vec3 := ![(p.1 : ℝ) / D, (p.2.1 : ℝ) / D, (p.2.2 : ℝ) / D]

/-- The integer vector `p` as a real vector. -/
def W (p : ℤ × ℤ × ℤ) : Vec3 := ![(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

def dotI (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

def crossI (p q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2, p.1 * q.2.1 - p.2.1 * q.1)

lemma dot_V (D D' : ℤ) (p q : ℤ × ℤ × ℤ) :
    dot (V D p) (V D' q) = (dotI p q : ℝ) / ((D : ℝ) * D') := by
  simp only [dot, V, dotI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

lemma dot_W (n p : ℤ × ℤ × ℤ) (D : ℤ) : dot (W n) (V D p) = (dotI n p : ℝ) / D := by
  simp only [dot, W, V, dotI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

lemma det_V (D : ℤ) (p q r : ℤ × ℤ × ℤ) :
    det3 (V D p) (V D q) (V D r) = (dotI (crossI p q) r : ℝ) / (D : ℝ) ^ 3 := by
  simp only [det3, cross, dot, V, dotI, crossI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

/-- Common denominators of the nineteen triangles. -/
def den : Fin 19 → ℤ := ![""" + ",\n  ".join(d['dens']) + """]

/-- Integer numerators of the vertices. -/
def num : Fin 19 → Fin 3 → ℤ × ℤ × ℤ := ![""")
L.append(",\n".join("  ![" + ",\n    ".join(tup(v) for v in r) + "]" for r in d['nums']) + "]")
L.append("""
/-- Integer separating normals for the pairs `i < j` (lexicographic order). -/
def nrmList : List (ℤ × ℤ × ℤ) := [""")
L.append(",\n".join("  " + tup(d['normals']['%d,%d' % (i, j)]) for i, j in pairs) + "]")
L.append(f"""
/-- Position of the pair `i < j` in `nrmList`. -/
def pairIdx (i j : ℕ) : ℕ := i * 19 - i * (i + 1) / 2 + (j - i - 1)

/-- The separating normal for `(i, j)`; positive on triangle `i`, negative on triangle `j`. -/
def nrm (i j : Fin 19) : ℤ × ℤ × ℤ :=
  if i.val < j.val then nrmList.getD (pairIdx i.val j.val) (0, 0, 0)
  else let n := nrmList.getD (pairIdx j.val i.val) (0, 0, 0); (-n.1, -n.2.1, -n.2.2)

/-- The common edge cosine of the explicit packing (within `10⁻²⁰` above the optimum `c*`). -/
def cFeas : ℝ := {cn} / {cd}

theorem den_pos : ∀ i, 0 < den i := by decide +kernel

theorem num_unit : ∀ i k, dotI (num i k) (num i k) = den i * den i := by decide +kernel

theorem num_equi : ∀ i, ({cd} : ℤ) * dotI (num i 0) (num i 1) = {cn} * (den i * den i) ∧
    ({cd} : ℤ) * dotI (num i 1) (num i 2) = {cn} * (den i * den i) ∧
    ({cd} : ℤ) * dotI (num i 2) (num i 0) = {cn} * (den i * den i) := by decide +kernel

theorem num_det : ∀ i, 0 < dotI (crossI (num i 0) (num i 1)) (num i 2) := by decide +kernel

theorem num_sep : ∀ i j : Fin 19, i ≠ j → ∀ k : Fin 3,
    0 < dotI (nrm i j) (num i k) ∧ dotI (nrm i j) (num j k) < 0 := by decide +kernel
""")
# reuse the proof part verbatim from gen_lean.py (tri .. tri_disjoint), with cN19 -> cFeas and constants substituted
start = src.index('/-- The nineteen triangles. -/'); end = src.index('/-- `cN19 < 1/√5`')
body = src[start:end].replace('{cd}', str(cd)).replace('{cn}', str(cn)).replace('cN19', 'cFeas')
L.append(body)
L.append(f"""/-- `cFeas` lies in `(0.4462, 0.4463)`; the vertex angle `θ = arccos(c/(1+c))` is about 72.02893774°. -/
theorem cFeas_bounds : (0.4462 : ℝ) < cFeas ∧ cFeas < 0.4463 := by
  unfold cFeas; constructor <;> norm_num

/-- **Explicit near-optimal N = 19 packing.** Nineteen congruent equilateral spherical triangles
    with edge cosine `cFeas` and pairwise disjoint interiors. -/
theorem n19opt_feasible :
    ∃ T : Fin 19 → SphericalTriangle,
      (∀ i, (T i).IsEquilateralWithEdgeCos cFeas) ∧ ∀ i j, i ≠ j → DisjointInteriors (T i) (T j) :=
  ⟨tri, tri_equi, tri_disjoint⟩

end

end N19Opt
end SphereTriangles
""")
open('../../../lean/N19Opt/Feasible.lean', 'w').write("\n".join(L))
