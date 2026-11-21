/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 4: meaning of the 8 far-region B&B coordinates (of the former Python far search
  `n5_far.py`; see docs/HISTORY.md), and soundness of the
  `pairdist` kill.
  x = (t₁, ψ₁, t₂, ψ₂, t₃, ψ₃, t₄, ψ₄): triangle T₀ is centred at the north pole N, and Tᵢ
  (i = 1..4) at cen tᵢ ψᵢ (colatitude tᵢ, azimuth ψᵢ). `Normalized x` is the normalisation
  the search assumes (proved separately for some ordering of any packing):
  · t₁ is the minimum pairwise centre distance;
  · t₁ ≤ t₂, t₃ ≤ t₄, ψ₂ ≤ ψ₃;
  · every centre is within t₄ of both N and c₁ (T₄ maximises max(d(c₀,c_k), d(c₁,c_k))).
-/
module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic


@[expose] public section

namespace SphereTriangles.Far

/-- Great-circle distance between unit vectors. -/
noncomputable def sdist (u v : Vec3) : ℝ := Real.arccos (dot u v)

noncomputable def cen (t ψ : ℝ) : Vec3 :=
  ![Real.sin t * Real.cos ψ, Real.sin t * Real.sin ψ, Real.cos t]

def N : Vec3 := ![0, 0, 1]

/-- Centres c₀ = N, c_{i} = cen x(2i−2) x(2i−1). -/
noncomputable def centre (x : Fin 8 → ℝ) : Fin 5 → Vec3
  | ⟨0, _⟩ => N
  | ⟨1, _⟩ => cen (x 0) (x 1)
  | ⟨2, _⟩ => cen (x 2) (x 3)
  | ⟨3, _⟩ => cen (x 4) (x 5)
  | ⟨4, _⟩ => cen (x 6) (x 7)

structure Normalized (x : Fin 8 → ℝ) : Prop where
  pin : ∀ a b : Fin 5, a ≠ b → x 0 ≤ sdist (centre x a) (centre x b)
  t12 : x 0 ≤ x 2
  t13 : x 0 ≤ x 4
  t24 : x 2 ≤ x 6
  t34 : x 4 ≤ x 6
  psi23 : x 3 ≤ x 5
  far0 : ∀ k, sdist (centre x 0) (centre x k) ≤ x 6
  far1 : ∀ k, sdist (centre x 1) (centre x k) ≤ x 6

lemma dot_comm (u v : Vec3) : dot u v = dot v u := by unfold dot; ring

lemma sq_le_gram {a b c : Vec3} (ha : dot a a = 1) (hb : dot b b = 1) (hc : dot c c = 1) :
    (dot a c - dot a b * dot b c) ^ 2 ≤ (1 - dot a b ^ 2) * (1 - dot b c ^ 2) := by
  have key : (1 - dot a b ^ 2) * (1 - dot b c ^ 2) - (dot a c - dot a b * dot b c) ^ 2 =
      (a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)) ^ 2 := by
    unfold dot at *
    linear_combination ((b 0 * c 0 + b 1 * c 1 + b 2 * c 2) ^ 2 - (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2)) * ha + ((a 0 * c 0 + a 1 * c 1 + a 2 * c 2) ^ 2 - (c 0 * c 0 + c 1 * c 1 + c 2 * c 2)) * hb + ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 - 1) * hc
  nlinarith [sq_nonneg (a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0))]

lemma dot_sq_le {a b : Vec3} (ha : dot a a = 1) (hb : dot b b = 1) : dot a b ^ 2 ≤ 1 := by
  have key : 1 - dot a b ^ 2 = (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
      (a 1 * b 2 - a 2 * b 1) ^ 2 := by
    unfold dot at *
    linear_combination (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * ha - hb
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 1 * b 2 - a 2 * b 1)]

lemma dot_mem {a b : Vec3} (ha : dot a a = 1) (hb : dot b b = 1) : -1 ≤ dot a b ∧ dot a b ≤ 1 := by
  have := dot_sq_le ha hb
  constructor <;> nlinarith

/-- Spherical triangle inequality (Mathlib only has this as `proof_wanted angle_triangle`). -/
theorem sdist_triangle {a b c : Vec3} (ha : dot a a = 1) (hb : dot b b = 1) (hc : dot c c = 1) :
    sdist a c ≤ sdist a b + sdist b c := by
  unfold sdist
  set x := dot a b; set y := dot b c; set z := dot a c
  have hα := Real.arccos_nonneg x; have hβ := Real.arccos_nonneg y
  by_cases hs : Real.pi ≤ Real.arccos x + Real.arccos y
  · exact (Real.arccos_le_pi z).trans hs
  push_neg at hs
  obtain ⟨x0, x1⟩ := dot_mem ha hb; obtain ⟨y0, y1⟩ := dot_mem hb hc
  have hg := sq_le_gram ha hb hc
  have hab : |z - x * y| ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
    rw [← Real.sqrt_mul (by nlinarith)]; exact Real.abs_le_sqrt hg
  have hcos : Real.cos (Real.arccos x + Real.arccos y) ≤ z := by
    rw [Real.cos_add, Real.cos_arccos x0 x1, Real.cos_arccos y0 y1, Real.sin_arccos, Real.sin_arccos]
    linarith [(abs_le.1 hab).1]
  calc Real.arccos z ≤ Real.arccos (Real.cos (Real.arccos x + Real.arccos y)) :=
by
          rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
          linarith [Real.monotone_arcsin hcos]
    _ = _ := Real.arccos_cos (by linarith) hs.le

end SphereTriangles.Far

namespace SphereTriangles.Far

lemma sdist_comm (u v : Vec3) : sdist u v = sdist v u := by unfold sdist; rw [dot_comm]

lemma cen_unit (t ψ : ℝ) : dot (cen t ψ) (cen t ψ) = 1 := by
  simp only [dot, cen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq ψ]

lemma N_unit : dot N N = 1 := by simp [dot, N]

lemma centre_unit (x : Fin 8 → ℝ) (k : Fin 5) : dot (centre x k) (centre x k) = 1 := by
  match k with
  | ⟨0, _⟩ => exact N_unit
  | ⟨1, _⟩ => exact cen_unit _ _
  | ⟨2, _⟩ => exact cen_unit _ _
  | ⟨3, _⟩ => exact cen_unit _ _
  | ⟨4, _⟩ => exact cen_unit _ _

/-- Centre-box bound (an obligation of the replay, discharged per box by the concavity /
    south-pole-cap bound of `filter_and_tighten`): every centre is within `Dc k` of the
    reference unit vector `C k`. -/
def CentreBound (x : Fin 8 → ℝ) (C : Fin 5 → Vec3) (Dc : Fin 5 → ℝ) : Prop :=
  ∀ k, dot (C k) (C k) = 1 ∧ sdist (centre x k) (C k) ≤ Dc k

/-- `pairdist`, t₁ part: t₁ ≤ d(Cₐ, C_b) + Dcₐ + Dc_b for every pair. -/
theorem pairdist_t1 {x : Fin 8 → ℝ} (hx : Normalized x) {C : Fin 5 → Vec3} {Dc : Fin 5 → ℝ}
    (hc : CentreBound x C Dc) {a b : Fin 5} (hab : a ≠ b) :
    x 0 ≤ sdist (C a) (C b) + Dc a + Dc b := by
  have u := centre_unit x
  have h1 := sdist_triangle (u a) (hc a).1 (u b)
  have h2 := sdist_triangle (hc a).1 (hc b).1 (u b)
  have := hx.pin a b hab
  have e : sdist (C b) (centre x b) = sdist (centre x b) (C b) := sdist_comm _ _
  linarith [(hc a).2, (hc b).2]

/-- `pairdist`, t₄ part: t₄ ≥ d(C₁, C_j) − Dc₁ − Dc_j (and likewise from N). -/
theorem pairdist_t4 {x : Fin 8 → ℝ} (hx : Normalized x) {C : Fin 5 → Vec3} {Dc : Fin 5 → ℝ}
    (hc : CentreBound x C Dc) (i : Fin 5) (hi : i = 0 ∨ i = 1) (j : Fin 5) :
    sdist (C i) (C j) - Dc i - Dc j ≤ x 6 := by
  have u := centre_unit x
  have h1 := sdist_triangle (hc i).1 (u i) (hc j).1
  have h2 := sdist_triangle (u i) (u j) (hc j).1
  have hf : sdist (centre x i) (centre x j) ≤ x 6 := by
    rcases hi with rfl | rfl
    · exact hx.far0 j
    · exact hx.far1 j
  have e : sdist (C i) (centre x i) = sdist (centre x i) (C i) := sdist_comm _ _
  linarith [(hc i).2, (hc j).2]

/-- The `pairdist` kill: a box is empty of normalized configurations once its t₁ lower bound
    exceeds some pair's upper bound, or its t₄ upper bound is below some lower bound. -/
theorem pairdist_kill {x : Fin 8 → ℝ} (hx : Normalized x) {C : Fin 5 → Vec3} {Dc : Fin 5 → ℝ}
    (hc : CentreBound x C Dc) (lo0 hi6 : ℝ) (h0 : lo0 ≤ x 0) (h6 : x 6 ≤ hi6)
    (hk : (∃ a b, a ≠ b ∧ sdist (C a) (C b) + Dc a + Dc b < lo0) ∨
      (∃ i j, (i = 0 ∨ i = 1) ∧ hi6 < sdist (C i) (C j) - Dc i - Dc j)) : False := by
  rcases hk with ⟨a, b, hab, h⟩ | ⟨i, j, hi, h⟩
  · linarith [pairdist_t1 hx hc hab]
  · linarith [pairdist_t4 hx hc i hi j]

end SphereTriangles.Far
