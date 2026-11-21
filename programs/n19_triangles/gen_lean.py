# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import json, math, itertools
from fractions import Fraction as Fr
d=json.load(open('exact19.json'))
tris=[[[Fr(*x) for x in v] for v in t] for t in d['tris']]
cn,cd=d['c']
rows=[]; Ds=[]
for t in tris:
    D=1
    for v in t:
        for x in v: D=D*x.denominator//math.gcd(D,x.denominator)
    Ds.append(D)
    rows.append([[int(x*D) for x in v] for v in t])
pairs=list(itertools.combinations(range(19),2))
N=d['normals']
def tup(p): return f"({p[0]}, {p[1]}, {p[2]})"
L=[]
L.append("""/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Nineteen congruent equilateral spherical triangles with vertex angle above 72°.

  An explicit packing, found numerically by R. Schlafly and made exact here: every vertex has
  rational coordinates and lies exactly on the unit sphere, all 19 triangles are exactly
  equilateral with the same edge cosine `cN19 = 37618800/84254041`, and every pair is strictly
  separated by a plane through the origin with integer normal.  Since `cN19 < 1/√5 = cIco`, the
  vertex angle exceeds 72° (`cos θ = c/(1+c)`, about 72.0207°), so the icosahedron minus one face
  (θ = 72°) is not an optimal packing of 19 triangles.

  Construction: a reference triangle with vertices `(a,b,b), (b,a,b), (b,b,a)`,
  `a = 26287/27537`, `b = 5800/27537`, moved by six rational rotations (integer quaternions);
  the cyclic coordinate permutation (a rotation by 120° about (1,1,1)) gives the other twelve,
  and the reference triangle itself is on the 3-fold axis.

  All integer facts are checked by `decide +kernel`, that is, by evaluation in the Lean kernel.
-/
module

public import RP2.N10
public meta import RP2.N10

@[expose] public section

namespace SphereTriangles
namespace N19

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
def den : Fin 19 → ℤ := ![""" + ", ".join(map(str,Ds)) + """]

/-- Integer numerators of the vertices. -/
def num : Fin 19 → Fin 3 → ℤ × ℤ × ℤ := ![""")
L.append(",\n".join("  ![" + ", ".join(tup(v) for v in r) + "]" for r in rows) + "]")
L.append("""
/-- Integer separating normals for the pairs `i < j` (lexicographic order). -/
def nrmList : List (ℤ × ℤ × ℤ) := [""")
L.append(",\n".join("  "+tup(N[f'{i},{j}']) for i,j in pairs) + "]")
L.append(f"""
/-- Position of the pair `i < j` in `nrmList`. -/
def pairIdx (i j : ℕ) : ℕ := i * 19 - i * (i + 1) / 2 + (j - i - 1)

/-- The separating normal for `(i, j)`; positive on triangle `i`, negative on triangle `j`. -/
def nrm (i j : Fin 19) : ℤ × ℤ × ℤ :=
  if i.val < j.val then nrmList.getD (pairIdx i.val j.val) (0, 0, 0)
  else let n := nrmList.getD (pairIdx j.val i.val) (0, 0, 0); (-n.1, -n.2.1, -n.2.2)

/-- The common edge cosine. -/
def cN19 : ℝ := {cn} / {cd}

theorem den_pos : ∀ i, 0 < den i := by decide +kernel

theorem num_unit : ∀ i k, dotI (num i k) (num i k) = den i * den i := by decide +kernel

theorem num_equi : ∀ i, ({cd} : ℤ) * dotI (num i 0) (num i 1) = {cn} * (den i * den i) ∧
    ({cd} : ℤ) * dotI (num i 1) (num i 2) = {cn} * (den i * den i) ∧
    ({cd} : ℤ) * dotI (num i 2) (num i 0) = {cn} * (den i * den i) := by decide +kernel

theorem num_det : ∀ i, 0 < dotI (crossI (num i 0) (num i 1)) (num i 2) := by decide +kernel

theorem num_sep : ∀ i j : Fin 19, i ≠ j → ∀ k : Fin 3,
    0 < dotI (nrm i j) (num i k) ∧ dotI (nrm i j) (num j k) < 0 := by decide +kernel

/-- The nineteen triangles. -/
def tri (i : Fin 19) : SphericalTriangle where
  v k := V (den i) (num i k)
  unit_vertices k := by
    rw [dot_V, num_unit]; have := den_pos i
    have h : ((den i : ℝ)) ≠ 0 := by exact_mod_cast this.ne'
    push_cast; field_simp
  pos_oriented := by
    show det3 (V (den i) (num i 0)) (V (den i) (num i 1)) (V (den i) (num i 2)) > 0
    rw [det_V]
    have h1 : (0 : ℝ) < dotI (crossI (num i 0) (num i 1)) (num i 2) := by exact_mod_cast num_det i
    have h2 : (0 : ℝ) < den i := by exact_mod_cast den_pos i
    positivity

lemma dot_eq_c (i : Fin 19) (k l : Fin 3)
    (h : ({cd} : ℤ) * dotI (num i k) (num i l) = {cn} * (den i * den i)) :
    dot ((tri i).v k) ((tri i).v l) = cN19 := by
  show dot (V (den i) (num i k)) (V (den i) (num i l)) = cN19
  rw [dot_V, cN19]
  have h2 : (den i : ℝ) ≠ 0 := by exact_mod_cast (den_pos i).ne'
  have h' : ({cd} : ℝ) * dotI (num i k) (num i l) = {cn} * ((den i : ℝ) * den i) := by
    exact_mod_cast h
  field_simp
  linarith

theorem tri_equi (i : Fin 19) : (tri i).IsEquilateralWithEdgeCos cN19 := by
  obtain ⟨h1, h2, h3⟩ := num_equi i
  exact ⟨dot_eq_c i 0 1 h1, dot_eq_c i 1 2 h2, dot_eq_c i 2 0 h3⟩

theorem tri_disjoint (i j : Fin 19) (hij : i ≠ j) : DisjointInteriors (tri i) (tri j) := by
  have hD : ∀ m : Fin 19, (0 : ℝ) < den m := fun m => by exact_mod_cast den_pos m
  apply disjoint_of_plane_separates _ _ (W (nrm i j))
  · intro k
    show dot (W (nrm i j)) (V (den i) (num i k)) > 0
    rw [dot_W]
    have : (0 : ℝ) < dotI (nrm i j) (num i k) := by exact_mod_cast (num_sep i j hij k).1
    exact div_pos this (hD i)
  · intro k
    show dot (W (nrm i j)) (V (den j) (num j k)) ≤ 0
    rw [dot_W]
    have : (dotI (nrm i j) (num j k) : ℝ) < 0 := by exact_mod_cast (num_sep i j hij k).2
    exact div_nonpos_of_nonpos_of_nonneg this.le (hD j).le

/-- `cN19 < 1/√5`: the common vertex angle is larger than 72°. -/
theorem cN19_lt : cN19 < 1 / Real.sqrt 5 := by
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [lt_div_iff₀ h5, cN19]
  nlinarith [hs, h5]

theorem cN19_lt_cIco : cN19 < RP2.cIco := by rw [RP2.cIco_eq]; exact cN19_lt

/-- **N = 19 triangles.** There are 19 congruent equilateral spherical triangles with pairwise
    disjoint interiors whose edge cosine is below the icosahedral value `1/√5`, that is, whose
    vertex angle exceeds 72°. -/
theorem n19_exists :
    ∃ (c : ℝ) (T : Fin 19 → SphericalTriangle), c < RP2.cIco ∧
      (∀ i, (T i).IsEquilateralWithEdgeCos c) ∧ ∀ i j, i ≠ j → DisjointInteriors (T i) (T j) :=
  ⟨cN19, tri, cN19_lt_cIco, tri_equi, tri_disjoint⟩

end

end N19
end SphereTriangles
""")
open('../../lean/SphereTriangles/N19.lean','w').write("\n".join(L))
print(max(len(str(x)) for r in rows for v in r for x in v), Ds[:3])
