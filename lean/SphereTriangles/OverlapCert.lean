/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  hRed pilot, Layer A: trig-free, sound overlap atom with rational data.

  A certificate consists of rational (integer/D) approximations of the vertices of two
  spherical triangles (Euclidean error ≤ ε = E/D per vertex, which may include the Lipschitz
  radius of a whole pose cell), and an exact rational unit point p = P/Dp. If
  `AtomCore.atomCheckZ` returns `true`, then *every* pair of real triangles within ε of the data
  overlaps (`not_disjoint_of_atomCheckZ`). The test is: each approximate edge normal `a_{k+1} × a_{k+2}`
  has `(a_{k+1} × a_{k+2})·p > ε(2+ε)`, the worst-case perturbation of that number (Euclidean
  vertex errors ≤ ε; Cauchy–Schwarz).
-/
module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic
public import SphereTriangles.AtomCore
public meta import SphereTriangles.AtomCore


@[expose] public section

namespace SphereTriangles
open SphericalTriangle

namespace OverlapCert

lemma cs (x y : Vec3) : dot x y ^ 2 ≤ dot x x * dot y y := by
  unfold dot
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

lemma abs_dot_le {x y : Vec3} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : dot x x ≤ s ^ 2)
    (hy : dot y y ≤ t ^ 2) : |dot x y| ≤ s * t := by
  have h0 : 0 ≤ dot x x := by unfold dot; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : 0 ≤ dot y y := by unfold dot; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have := cs x y
  have h2 : dot x y ^ 2 ≤ (s * t) ^ 2 := by
    calc dot x y ^ 2 ≤ dot x x * dot y y := this
      _ ≤ s ^ 2 * t ^ 2 := mul_le_mul hx hy h1 (sq_nonneg s)
      _ = (s * t) ^ 2 := by ring
  exact abs_le_of_sq_le_sq' h2 (mul_nonneg hs ht) |> fun h => abs_le.2 h

lemma cross_self_le (w p : Vec3) : dot (cross w p) (cross w p) ≤ dot w w * dot p p := by
  have e : dot (cross w p) (cross w p) = dot w w * dot p p - dot w p ^ 2 := by
    simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]; ring
  rw [e]; nlinarith [sq_nonneg (dot w p)]

lemma det_as_dot (u w p : Vec3) : dot (cross u w) p = dot u (cross w p) := by
  simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]; ring

def sub3 (x y : Vec3) : Vec3 := fun i => x i - y i

/-- Perturbation bound for `(v × w)·p` with Euclidean errors ≤ ε. -/
lemma cross_dot_err {v w p a b : Vec3} {ε : ℝ} (he : 0 ≤ ε)
    (hv : dot v v = 1) (hw : dot w w = 1) (hp : dot p p = 1)
    (ha : dot (sub3 v a) (sub3 v a) ≤ ε ^ 2) (hb : dot (sub3 w b) (sub3 w b) ≤ ε ^ 2) :
    dot (cross a b) p - ε * (2 + ε) ≤ dot (cross v w) p := by
  -- |a| ≤ 1 + ε
  have hva : |dot v (sub3 v a)| ≤ 1 * ε := abs_dot_le zero_le_one he (by rw [hv]; norm_num) ha
  have haa : dot a a ≤ (1 + ε) ^ 2 := by
    have e : dot a a = dot v v - 2 * dot v (sub3 v a) + dot (sub3 v a) (sub3 v a) := by
      simp only [dot, sub3]; ring
    rw [e, hv]; nlinarith [(abs_le.1 hva).1]
  have t1 : |dot (sub3 v a) (cross w p)| ≤ ε * 1 :=
    abs_dot_le he zero_le_one ha (by have := cross_self_le w p; rw [hw, hp] at this; norm_num; linarith)
  have t2 : |dot (sub3 w b) (cross p a)| ≤ ε * (1 + ε) :=
    abs_dot_le he (by linarith) hb (by
      have := cross_self_le p a; rw [hp] at this; linarith)
  have e : dot (cross v w) p - dot (cross a b) p =
      dot (sub3 v a) (cross w p) + dot (sub3 w b) (cross p a) := by
    simp only [dot, cross, sub3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]; ring
  have := (abs_le.1 t1).1; have := (abs_le.1 t2).1
  nlinarith

open AtomCore

/-- Real data of an integer atom. -/
noncomputable def scl (u : ZV) (D : Int) : Vec3 := fun i => (u i : ℝ) / D

lemma cross_dot_scl (u w P : ZV) (D Dp : Int) (hD : (D : ℝ) ≠ 0) (hDp : (Dp : ℝ) ≠ 0) :
    dot (cross (scl u D) (scl w D)) (scl P Dp) = (dotZ (crossZ u w) P : ℝ) / (D ^ 2 * Dp) := by
  have e : (dotZ (crossZ u w) P : ℝ) = ((u 1 : ℝ) * w 2 - (u 2 : ℝ) * w 1) * P 0 +
      ((u 2 : ℝ) * w 0 - (u 0 : ℝ) * w 2) * P 1 + ((u 0 : ℝ) * w 1 - (u 1 : ℝ) * w 0) * P 2 := by
    simp [dotZ, crossZ, mk3]
  rw [e, eq_div_iff (by positivity)]
  simp only [dot, cross, scl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  field_simp

lemma tri_interiorZ {T : SphericalTriangle} {A : Fin 3 → ZV} {P : ZV} {D Dp E : Int}
    (hD : 0 < D) (hDp : 0 < Dp) (hE : 0 ≤ E)
    (hT : ∀ k, dot (sub3 (T.v k) (scl (A k) D)) (sub3 (T.v k) (scl (A k) D)) ≤ ((E : ℝ) / D) ^ 2)
    (hp : dot (scl P Dp) (scl P Dp) = 1)
    (h : triCheckZ A P D Dp E = true) : scl P Dp ∈ T.openInterior := by
  simp only [triCheckZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨hp, ?_⟩
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDpR : (0 : ℝ) < Dp := by exact_mod_cast hDp
  have heR : (0 : ℝ) ≤ (E : ℝ) / D := div_nonneg (by exact_mod_cast hE) hDR.le
  have lift : ∀ u w : ZV, E * (2 * D + E) * Dp < dotZ (crossZ u w) P →
      ((E : ℝ) / D) * (2 + (E : ℝ) / D) < dot (cross (scl u D) (scl w D)) (scl P Dp) := by
    intro u w hq
    rw [cross_dot_scl u w P D Dp hDR.ne' hDpR.ne']
    have hq' : (E : ℝ) * (2 * D + E) * Dp < (dotZ (crossZ u w) P : ℝ) := by exact_mod_cast hq
    rw [lt_div_iff₀ (by positivity)]
    have : (E : ℝ) / D * (2 + (E : ℝ) / D) * (D ^ 2 * Dp) = (E : ℝ) * (2 * D + E) * Dp := by
      field_simp
    rw [this]; exact hq'
  have fin : ∀ (i j : Fin 3), E * (2 * D + E) * Dp < dotZ (crossZ (A i) (A j)) P →
      dot (cross (T.v i) (T.v j)) (scl P Dp) > 0 := by
    intro i j hq
    have := cross_dot_err heR (T.unit_vertices i) (T.unit_vertices j) hp (hT i) (hT j)
    have := lift _ _ hq
    linarith
  intro k
  match k with
  | 0 => exact fin 1 2 h0
  | 1 => exact fin 2 0 h1
  | 2 => exact fin 0 1 h2

/-- **Soundness of the integer overlap atom** (the exact function run by `lake exe checkatoms`):
    any two real triangles whose vertices lie within Euclidean distance `E/D` of `A/D`, `B/D`
    overlap (their open interiors share the point `P/Dp`). -/
theorem not_disjoint_of_atomCheckZ {T₁ T₂ : SphericalTriangle} {A B : Fin 3 → ZV} {P : ZV}
    {D Dp E : Int}
    (h1 : ∀ k, dot (sub3 (T₁.v k) (scl (A k) D)) (sub3 (T₁.v k) (scl (A k) D)) ≤ ((E : ℝ) / D) ^ 2)
    (h2 : ∀ k, dot (sub3 (T₂.v k) (scl (B k) D)) (sub3 (T₂.v k) (scl (B k) D)) ≤ ((E : ℝ) / D) ^ 2)
    (h : atomCheckZ A B P D Dp E = true) : ¬ DisjointInteriors T₁ T₂ := by
  simp only [atomCheckZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hD, hDp⟩, hE⟩, hP⟩, ha⟩, hb⟩ := h
  have hpR : dot (scl P Dp) (scl P Dp) = 1 := by
    have hPR : ((dotZ P P : Int) : ℝ) = (Dp : ℝ) * Dp := by exact_mod_cast hP
    have hDpR : (Dp : ℝ) ≠ 0 := by exact_mod_cast hDp.ne'
    simp only [dot, scl, dotZ] at hPR ⊢
    push_cast at hPR
    field_simp; linarith
  intro hd
  exact Set.disjoint_left.1 hd (tri_interiorZ hD hDp hE h1 hpR ha) (tri_interiorZ hD hDp hE h2 hpR hb)

end OverlapCert
end SphereTriangles
