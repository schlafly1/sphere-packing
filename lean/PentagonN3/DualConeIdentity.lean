/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The Gram matrix of the inward edge normals of a regular spherical pentagon, and the key identity
`f(τ) - 1/2 = (5 + √5)(τ² - 4) / (2 · den)`, where `τ = tan R` and
  `f(τ) = ⟨e₀, e₂⟩ = ((5 + √5)τ² - 4√5) / ((5 + √5)τ² - 4√5 + 20)`
is the skip-two inner product of unit inward edge normals.

Write `C = cos² R`, `S = sin² R`. The raw normals `n_k = v_k × v_{k+1}` all have squared length
`gram0`, adjacent normals have inner product `gram1`, and skip-two normals have inner product
`gram2`, where (division free)
  `8 gram2 = S((5 + √5)S - 4√5 C)`,
  `8 gram0 = S((5 + √5)S - 4√5 C + 20 C)`,
  `gram1 - gram2 = 5(√5 - 1)CS/4`,  `gram0 - gram1 = 5(3 - √5)CS/4`,
  `2 gram2 - gram0 = (5 + √5) S (S - 4C)/8`.
-/
module

public import PentagonN3.Pentagon
public meta import PentagonN3.Pentagon

@[expose] public section

namespace PentagonN3

open Fin.CommRing

noncomputable section

open RegularPentagon

/-! ### Gram values as polynomials in `C = cos² R`, `S = sin² R` -/

/-- `⟨n_k, n_k⟩` -/
def g0 (cC sS : ℝ) : ℝ := (cC + sS) ^ 2 - (cC + sS * c1) ^ 2
/-- `⟨n_k, n_{k+1}⟩` -/
def g1 (cC sS : ℝ) : ℝ := (cC + sS * c1) ^ 2 - (cC + sS * c2) * (cC + sS)
/-- `⟨n_k, n_{k+2}⟩` -/
def g2 (cC sS : ℝ) : ℝ := (cC + sS * c2) ^ 2 - (cC + sS * c2) * (cC + sS * c1)

lemma g1_sub_g2 (cC sS : ℝ) : g1 cC sS - g2 cC sS = 5 * (sqrt5 - 1) * cC * sS / 4 := by
  unfold g1 g2 c1 c2; linear_combination (-sS^2/16) * sqrt5_sq

lemma g0_sub_g1 (cC sS : ℝ) : g0 cC sS - g1 cC sS = 5 * (3 - sqrt5) * cC * sS / 4 := by
  unfold g0 g1 c1 c2; linear_combination (-sS^2/8) * sqrt5_sq

lemma g2_eq (cC sS : ℝ) : g2 cC sS = sS * ((5 + sqrt5) * sS - 4 * sqrt5 * cC) / 8 := by
  unfold g2 c1 c2; linear_combination (sS^2/8) * sqrt5_sq

lemma g0_eq (cC sS : ℝ) :
    g0 cC sS = sS * ((5 + sqrt5) * sS - 4 * sqrt5 * cC + 20 * cC) / 8 := by
  unfold g0 c1; linear_combination (-sS^2/16) * sqrt5_sq

lemma two_g2_sub_g0 (cC sS : ℝ) :
    2 * g2 cC sS - g0 cC sS = (5 + sqrt5) * sS * (sS - 4 * cC) / 8 := by
  unfold g0 g2 c1 c2; linear_combination (5*sS^2/16) * sqrt5_sq

/-- Squared length of the raw inward normals. -/
def gram0 (R : ℝ) : ℝ := g0 (Real.cos R ^ 2) (Real.sin R ^ 2)
/-- Inner product of adjacent raw inward normals. -/
def gram1 (R : ℝ) : ℝ := g1 (Real.cos R ^ 2) (Real.sin R ^ 2)
/-- Inner product of skip-two raw inward normals. -/
def gram2 (R : ℝ) : ℝ := g2 (Real.cos R ^ 2) (Real.sin R ^ 2)

/-- `h d = ⟨v_i, v_{i+d}⟩`. -/
def hval (R : ℝ) (d : Fin 5) : ℝ := Real.cos R ^ 2 + Real.sin R ^ 2 * cx d

/-- Lagrange: `⟨n_i, n_j⟩ = h(d)² - h(d+1) h(d-1)` with `d = j - i`. -/
lemma normal_dot_normal {R : ℝ} (P : RegularPentagon R) (i j : Fin 5) :
    dot (P.normal i) (P.normal j) =
      hval R (j - i) ^ 2 - hval R (j - i + 1) * hval R (j - i - 1) := by
  unfold normal
  rw [lagrange, vertex_dot, vertex_dot, vertex_dot, vertex_dot]
  have e1 : j + 1 - (i + 1) = j - i := by abel
  have e2 : j + 1 - i = j - i + 1 := by abel
  have e3 : j - (i + 1) = j - i - 1 := by abel
  rw [e1, e2, e3]; unfold hval; ring

lemma normal_dot_normal_cases {R : ℝ} (P : RegularPentagon R) (i j : Fin 5) :
    dot (P.normal i) (P.normal j) = gram0 R ∨ dot (P.normal i) (P.normal j) = gram1 R ∨
      dot (P.normal i) (P.normal j) = gram2 R := by
  rw [normal_dot_normal]
  generalize j - i = d
  induction d using fin5_cases <;>
    simp only [hval, gram0, gram1, gram2, g0, g1, g2, cx0, cx1, cx2, cx3, cx4, Fin.isValue,
      Fin.reduceAdd, Fin.reduceSub]
  · left; ring
  · right; left; ring
  · right; right; trivial
  · right; right; ring
  · right; left; ring

/-- Positivity facts for `0 < R < π/2`. -/
lemma trig_pos {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2) :
    0 < Real.sin R ∧ 0 < Real.cos R :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hR0 (by linarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hR1⟩⟩

lemma gram_order {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2) :
    gram2 R < gram1 R ∧ gram1 R < gram0 R := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have hCS : 0 < Real.cos R ^ 2 * Real.sin R ^ 2 := by positivity
  have a := g1_sub_g2 (Real.cos R ^ 2) (Real.sin R ^ 2)
  have b := g0_sub_g1 (Real.cos R ^ 2) (Real.sin R ^ 2)
  unfold gram0 gram1 gram2
  constructor <;> nlinarith [sqrt5_gt_two, sqrt5_lt_three]

lemma gram0_pos {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2) : 0 < gram0 R := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have := g0_eq (Real.cos R ^ 2) (Real.sin R ^ 2)
  unfold gram0; rw [this]
  have h1 : 0 < Real.sin R ^ 2 := by positivity
  have h2 : 0 < Real.cos R ^ 2 := by positivity
  have h3 : 0 < (5 + sqrt5) * Real.sin R ^ 2 - 4 * sqrt5 * Real.cos R ^ 2 + 20 * Real.cos R ^ 2 := by
    nlinarith [sqrt5_gt_two, sqrt5_lt_three]
  positivity

/-- All entries of the Gram matrix of the raw inward normals lie in `[gram2, gram0]`. -/
lemma normal_dot_normal_bounds {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (P : RegularPentagon R) (i j : Fin 5) :
    gram2 R ≤ dot (P.normal i) (P.normal j) ∧ dot (P.normal i) (P.normal j) ≤ gram0 R := by
  obtain ⟨h21, h10⟩ := gram_order hR0 hR1
  rcases normal_dot_normal_cases P i j with h | h | h <;> rw [h] <;> constructor <;> linarith

/-- `S > 4C` (i.e. `tan R > 2`) gives `gram2 > 0`; `S ≥ 4C` gives `gram2 ≥ 0`. -/
lemma gram2_nonneg {R : ℝ} (h : 4 * Real.cos R ^ 2 ≤ Real.sin R ^ 2) : 0 ≤ gram2 R := by
  unfold gram2; rw [g2_eq]
  have hS : 0 ≤ Real.sin R ^ 2 := sq_nonneg _
  have hC : 0 ≤ Real.cos R ^ 2 := sq_nonneg _
  have : 0 ≤ (5 + sqrt5) * Real.sin R ^ 2 - 4 * sqrt5 * Real.cos R ^ 2 := by
    nlinarith [sqrt5_gt_two, sqrt5_lt_three]
  positivity

lemma two_gram2_sub_gram0 (R : ℝ) :
    2 * gram2 R - gram0 R = (5 + sqrt5) * Real.sin R ^ 2 * (Real.sin R ^ 2 - 4 * Real.cos R ^ 2) / 8 :=
  two_g2_sub_g0 _ _

/-! ### The function `f(τ)` -/

/-- Denominator `(5 + √5)τ² - 4√5 + 20` (positive for every real `τ`). -/
def fDen (τ : ℝ) : ℝ := (5 + sqrt5) * τ ^ 2 - 4 * sqrt5 + 20

/-- `f(τ) = ((5 + √5)τ² - 4√5) / ((5 + √5)τ² - 4√5 + 20)`: the inner product of skip-two unit
inward edge normals of a regular pentagon with circumradius `arctan τ`. -/
def fTan (τ : ℝ) : ℝ := ((5 + sqrt5) * τ ^ 2 - 4 * sqrt5) / fDen τ

lemma fDen_pos (τ : ℝ) : 0 < fDen τ := by
  unfold fDen; nlinarith [sqrt5_gt_two, sqrt5_lt_three, sq_nonneg τ]

/-- **Key identity.** `f(τ) - 1/2 = (5 + √5)(τ² - 4) / (2 · den)`. -/
theorem fTan_sub_half (τ : ℝ) :
    fTan τ - 1 / 2 = (5 + sqrt5) * (τ ^ 2 - 4) / (2 * fDen τ) := by
  have h := (fDen_pos τ).ne'
  unfold fTan
  field_simp
  unfold fDen; ring

/-- `f(τ) ≥ 1/2 ↔ τ² ≥ 4`, with equality only at `τ² = 4`. -/
theorem half_le_fTan_iff (τ : ℝ) : 1 / 2 ≤ fTan τ ↔ 4 ≤ τ ^ 2 := by
  have h := fTan_sub_half τ
  have hd := fDen_pos τ
  have h5 : 0 < 5 + sqrt5 := by linarith [sqrt5_nonneg]
  constructor
  · intro hf
    have : 0 ≤ (5 + sqrt5) * (τ ^ 2 - 4) / (2 * fDen τ) := by linarith
    have := (div_nonneg_iff.mp this)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · nlinarith
    · linarith
  · intro hτ
    have : 0 ≤ (5 + sqrt5) * (τ ^ 2 - 4) / (2 * fDen τ) := by
      apply div_nonneg <;> nlinarith
    linarith

theorem fTan_eq_half_iff (τ : ℝ) : fTan τ = 1 / 2 ↔ τ ^ 2 = 4 := by
  have h := fTan_sub_half τ
  have hd := (fDen_pos τ).ne'
  have h5 : (5 + sqrt5) ≠ 0 := by linarith [sqrt5_nonneg]
  constructor
  · intro hf
    rw [hf, sub_self] at h
    have := h.symm
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 h5
      · linarith
    · exact absurd h1 (by positivity)
  · intro hτ
    rw [hτ, sub_self, mul_zero, zero_div] at h
    linarith

/-- The Gram ratio is `f(tan R)`: `gram2 / gram0 = f(tan R)`. -/
theorem gram2_div_gram0 {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2) :
    gram2 R / gram0 R = fTan (Real.tan R) := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have hg0 := (gram0_pos hR0 hR1).ne'
  have hd := (fDen_pos (Real.tan R)).ne'
  have hsin : Real.sin R = Real.tan R * Real.cos R := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  unfold fTan
  rw [div_eq_div_iff hg0 hd]
  unfold gram0 gram2 fDen
  rw [g2_eq, g0_eq, hsin]
  ring

/-- **Inner products of unit inward edge normals.** With `e_k = n_k / |n_k|` (all `|n_k|² =
gram0`), the skip-two inner product is `⟨e₀, e₂⟩ = ⟨n₀, n₂⟩ / ⟨n₀, n₀⟩ = f(tan R)`. -/
theorem skip_two_normal_cos {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (P : RegularPentagon R) :
    dot (P.normal 0) (P.normal 2) / dot (P.normal 0) (P.normal 0) = fTan (Real.tan R) := by
  rw [← gram2_div_gram0 hR0 hR1, normal_dot_normal, normal_dot_normal]
  rw [show (2 : Fin 5) - 0 = 2 from rfl, show (2 : Fin 5) + 1 = 3 from rfl,
    show (2 : Fin 5) - 1 = 1 from rfl, show (0 : Fin 5) - 0 = 0 from rfl,
    show (0 : Fin 5) + 1 = 1 from rfl, show (0 : Fin 5) - 1 = 4 from rfl]
  simp only [hval, gram0, gram2, g0, g2, cx0, cx1, cx2, cx3, cx4]
  congr 1; ring

end

end PentagonN3
