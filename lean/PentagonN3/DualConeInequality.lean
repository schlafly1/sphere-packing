/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The sharp dual-cone inequality for a regular spherical pentagon.

For unit vectors `n₁, n₂` in the dual cone `P* = {n : ⟨n, v_k⟩ ≥ 0 ∀ k}`, and when `f(τ) ≥ 0`
(in particular whenever `tan R ≥ 2`),
  `⟨n₁, n₂⟩ ≥ f(tan R)`,   equivalently `gram0 · ⟨n₁, n₂⟩ ≥ gram2`.

Proof (elementary, division free):
1. `P*` is the nonnegative cone of the five inward normals `n_k = v_k × v_{k+1}`
   (`dualCone_subset_normalCone`). We triangulate the polar pentagon from `n₀` into the cones
   `(n₀, n₁, n₂)`, `(n₀, n₂, n₃)`, `(n₀, n₃, n₄)` and use the vector Cramer identity; the
   coefficients are nonnegative because `n_j × n_{j+1} = det(v_j, v_{j+1}, v_{j+2}) v_{j+1}`.
2. All Gram entries `⟨n_i, n_j⟩` lie in `[gram2, gram0]`; expanding `x = Σ αᵢ nᵢ`, `y = Σ βⱼ nⱼ`
   gives `⟨x, y⟩ ≥ gram2 (Σα)(Σβ)` and `|x|² ≤ gram0 (Σα)²`, `|y|² ≤ gram0 (Σβ)²`.
-/
module

public import PentagonN3.DualConeIdentity
public meta import PentagonN3.DualConeIdentity

@[expose] public section

namespace PentagonN3

open Fin.CommRing

noncomputable section

open RegularPentagon

/-- Bilinear expansion of the inner product of two nonnegative combinations. -/
lemma dot_sum_sum (r s : Fin 5 → Vec3) (α β : Fin 5 → ℝ) :
    dot (∑ k, α k • r k) (∑ l, β l • s l) = ∑ k, ∑ l, α k * β l * dot (r k) (s l) := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]
  ring

/-- **Abstract Gram inequality.** If all `⟨r_k, r_l⟩ ∈ [lo, hi]` with `lo ≥ 0`, then any two unit
vectors in the nonnegative cone of the `r_k` satisfy `lo ≤ hi · ⟨n₁, n₂⟩`. -/
theorem gram_cone_inequality (r : Fin 5 → Vec3) (lo hi : ℝ) (hlo : 0 ≤ lo)
    (hlow : ∀ k l, lo ≤ dot (r k) (r l)) (hhigh : ∀ k l, dot (r k) (r l) ≤ hi)
    (n₁ n₂ : Vec3) (h₁ : dot n₁ n₁ = 1) (h₂ : dot n₂ n₂ = 1)
    (D₁ D₂ : ℝ) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (α β : Fin 5 → ℝ)
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hn₁ : D₁ • n₁ = ∑ k, α k • r k) (hn₂ : D₂ • n₂ = ∑ k, β k • r k) :
    lo ≤ hi * dot n₁ n₂ := by
  set A := ∑ k, α k with hA
  set B := ∑ k, β k with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun k _ => hα k)
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun k _ => hβ k)
  have hhi : 0 ≤ hi := le_trans hlo (le_trans (hlow 0 0) (hhigh 0 0))
  -- ⟨D₁n₁, D₂n₂⟩ ≥ lo A B
  have e12 : D₁ * D₂ * dot n₁ n₂ = ∑ k, ∑ l, α k * β l * dot (r k) (r l) := by
    rw [← dot_sum_sum, ← hn₁, ← hn₂, dot_smul_left, dot_smul_right]; ring
  have l12 : lo * (A * B) ≤ D₁ * D₂ * dot n₁ n₂ := by
    rw [e12]
    calc lo * (A * B) = ∑ k, ∑ l, α k * β l * lo := by
          rw [hA, hB, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          ring
      _ ≤ ∑ k, ∑ l, α k * β l * dot (r k) (r l) := by
          refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))
          exact mul_le_mul_of_nonneg_left (hlow k l) (mul_nonneg (hα k) (hβ l))
  -- |D n|² ≤ hi (Σ)²
  have uself : ∀ (D : ℝ) (n : Vec3) (γ : Fin 5 → ℝ), dot n n = 1 → (∀ k, 0 ≤ γ k) →
      D • n = ∑ k, γ k • r k → D ^ 2 ≤ hi * (∑ k, γ k) ^ 2 := by
    intro D n γ hn hγ hDn
    have e : D ^ 2 = ∑ k, ∑ l, γ k * γ l * dot (r k) (r l) := by
      rw [← dot_sum_sum, ← hDn, dot_smul_left, dot_smul_right, hn]; ring
    rw [e]
    calc ∑ k, ∑ l, γ k * γ l * dot (r k) (r l) ≤ ∑ k, ∑ l, γ k * γ l * hi := by
          refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))
          exact mul_le_mul_of_nonneg_left (hhigh k l) (mul_nonneg (hγ k) (hγ l))
      _ = hi * (∑ k, γ k) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          ring
  have u1 := uself D₁ n₁ α h₁ hα hn₁
  have u2 := uself D₂ n₂ β h₂ hβ hn₂
  -- D₁ D₂ ≤ hi A B
  have hprod : D₁ * D₂ ≤ hi * (A * B) := by
    have hsq : (D₁ * D₂) ^ 2 ≤ (hi * (A * B)) ^ 2 := by
      have := mul_le_mul u1 u2 (by positivity) (by positivity)
      nlinarith
    have h0 : 0 ≤ hi * (A * B) := by positivity
    by_contra hlt
    push Not at hlt
    have : (hi * (A * B)) ^ 2 < (D₁ * D₂) ^ 2 := by
      have hp := mul_pos hD₁ hD₂
      nlinarith
    linarith
  -- conclude
  have key : D₁ * D₂ * lo ≤ D₁ * D₂ * (hi * dot n₁ n₂) := by
    have : lo * (D₁ * D₂) ≤ lo * (hi * (A * B)) := mul_le_mul_of_nonneg_left hprod hlo
    nlinarith
  exact le_of_mul_le_mul_left key (mul_pos hD₁ hD₂)

/-- **Spanning lemma.** The dual cone `P*` lies in the nonnegative cone of the five inward
normals: every `n ∈ P*` satisfies `D n = Σ α_k n_k` with `D > 0`, `α_k ≥ 0`. -/
theorem dualCone_subset_normalCone {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (P : RegularPentagon R) (n : Vec3) (hn : n ∈ P.dualCone) :
    ∃ D : ℝ, 0 < D ∧ ∃ α : Fin 5 → ℝ, (∀ k, 0 ≤ α k) ∧ D • n = ∑ k, α k • P.normal k := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  set K := Real.sin R ^ 2 * Real.cos R * s1 with hK
  have hKpos : 0 < K := by have := s1_pos; positivity
  have hA2 : 0 < areaVal 2 := by rw [av2]; linarith [sqrt5_lt_three]
  have hA3 : 0 < areaVal 3 := by rw [av3]; linarith [sqrt5_gt_two]
  have hA4 : 0 < areaVal 4 := by rw [av4]; linarith [sqrt5_lt_three]
  have T : ∀ m k, dot (P.normal m) (P.vertex k) = K * areaVal (k - m) := by
    intro m k; rw [normal_dot_vertex, hK]; ring
  -- consecutive normals: n_m × n_{m+1} = K · areaVal 2 · v_{m+1}
  have CC : ∀ m : Fin 5, cross (P.normal m) (P.normal (m + 1)) =
      (K * areaVal 2) • P.vertex (m + 1) := by
    intro m
    have h := cross_cross_shared (P.vertex m) (P.vertex (m + 1)) (P.vertex (m + 1 + 1))
    have hd : det3 (P.vertex m) (P.vertex (m + 1)) (P.vertex (m + 1 + 1)) = K * areaVal 2 := by
      show dot (P.normal m) _ = _
      rw [T]; congr 2; ring
    rw [hd] at h; exact h
  have c01 : cross (P.normal 0) (P.normal 1) = (K * areaVal 2) • P.vertex 1 := CC 0
  have c12 : cross (P.normal 1) (P.normal 2) = (K * areaVal 2) • P.vertex 2 := CC 1
  have c23 : cross (P.normal 2) (P.normal 3) = (K * areaVal 2) • P.vertex 3 := CC 2
  have c34 : cross (P.normal 3) (P.normal 4) = (K * areaVal 2) • P.vertex 4 := CC 3
  have c40 : cross (P.normal 4) (P.normal 0) = (K * areaVal 2) • P.vertex 0 := CC 4
  have hv : ∀ k, 0 ≤ dot n (P.vertex k) := hn
  have g1 : 0 ≤ dot n (cross (P.normal 0) (P.normal 1)) := by
    rw [c01, dot_smul_right]; exact mul_nonneg (by positivity) (hv 1)
  have g4 : 0 ≤ dot n (cross (P.normal 4) (P.normal 0)) := by
    rw [c40, dot_smul_right]; exact mul_nonneg (by positivity) (hv 0)
  -- triple products of the normals
  have d012 : det3 (P.normal 0) (P.normal 1) (P.normal 2) = K * areaVal 2 * (K * areaVal 4) := by
    rw [det3, c01, dot_smul_left, dot_comm, T]; rfl
  have d023 : det3 (P.normal 0) (P.normal 2) (P.normal 3) = K * areaVal 2 * (K * areaVal 3) := by
    rw [det3_eq_dot_cross, c23, dot_smul_right, T]; rfl
  have d034 : det3 (P.normal 0) (P.normal 3) (P.normal 4) = K * areaVal 2 * (K * areaVal 4) := by
    rw [det3_eq_dot_cross, c34, dot_smul_right, T]; rfl
  rcases le_total (dot n (cross (P.normal 0) (P.normal 2))) 0 with g2 | g2
  · -- cone (n₀, n₁, n₂)
    have hcr := cramer (P.normal 0) (P.normal 1) (P.normal 2) n
    rw [dot_cross_swap n (P.normal 0) (P.normal 2)] at hcr
    set a := dot n (cross (P.normal 1) (P.normal 2))
    set b := -dot n (cross (P.normal 0) (P.normal 2))
    set c := dot n (cross (P.normal 0) (P.normal 1))
    have ha : 0 ≤ a := by
      simp only [a]; rw [c12, dot_smul_right]; exact mul_nonneg (by positivity) (hv 2)
    have hb : 0 ≤ b := by simp only [b]; linarith
    refine ⟨det3 (P.normal 0) (P.normal 1) (P.normal 2), ?_, ![a, b, c, 0, 0], ?_, ?_⟩
    · rw [d012]; positivity
    · intro k; induction k using fin5_cases <;> simp [ha, hb, g1]
    · rw [hcr, Fin.sum_univ_five]; simp
  rcases le_total (dot n (cross (P.normal 0) (P.normal 3))) 0 with g3 | g3
  · -- cone (n₀, n₂, n₃)
    have hcr := cramer (P.normal 0) (P.normal 2) (P.normal 3) n
    rw [dot_cross_swap n (P.normal 0) (P.normal 3)] at hcr
    set a := dot n (cross (P.normal 2) (P.normal 3))
    set b := -dot n (cross (P.normal 0) (P.normal 3))
    set c := dot n (cross (P.normal 0) (P.normal 2))
    have ha : 0 ≤ a := by
      simp only [a]; rw [c23, dot_smul_right]; exact mul_nonneg (by positivity) (hv 3)
    have hb : 0 ≤ b := by simp only [b]; linarith
    refine ⟨det3 (P.normal 0) (P.normal 2) (P.normal 3), ?_, ![a, 0, b, c, 0], ?_, ?_⟩
    · rw [d023]; positivity
    · intro k; induction k using fin5_cases <;> simp [ha, hb, g2]
    · rw [hcr, Fin.sum_univ_five]; simp
  · -- cone (n₀, n₃, n₄)
    have hcr := cramer (P.normal 0) (P.normal 3) (P.normal 4) n
    set a := dot n (cross (P.normal 3) (P.normal 4))
    set b := dot n (cross (P.normal 4) (P.normal 0))
    set c := dot n (cross (P.normal 0) (P.normal 3))
    have ha : 0 ≤ a := by
      simp only [a]; rw [c34, dot_smul_right]; exact mul_nonneg (by positivity) (hv 4)
    refine ⟨det3 (P.normal 0) (P.normal 3) (P.normal 4), ?_, ![a, 0, 0, b, c], ?_, ?_⟩
    · rw [d034]; positivity
    · intro k; induction k using fin5_cases <;> simp [ha, g3, g4]
    · rw [hcr, Fin.sum_univ_five]; simp

/-- **Dual-cone inequality (Gram form).** For unit `n₁, n₂ ∈ P*`, if `gram2 ≥ 0`
(e.g. `tan R ≥ 2`), then `gram2 ≤ gram0 · ⟨n₁, n₂⟩`. -/
theorem dual_cone_inequality {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (P : RegularPentagon R) (h2 : 0 ≤ gram2 R) (n₁ n₂ : Vec3)
    (hn₁ : n₁ ∈ P.dualCone) (hn₂ : n₂ ∈ P.dualCone)
    (hu₁ : dot n₁ n₁ = 1) (hu₂ : dot n₂ n₂ = 1) :
    gram2 R ≤ gram0 R * dot n₁ n₂ := by
  obtain ⟨D₁, hD₁, α, hα, h₁⟩ := dualCone_subset_normalCone hR0 hR1 P n₁ hn₁
  obtain ⟨D₂, hD₂, β, hβ, h₂⟩ := dualCone_subset_normalCone hR0 hR1 P n₂ hn₂
  exact gram_cone_inequality P.normal (gram2 R) (gram0 R) h2
    (fun k l => (normal_dot_normal_bounds hR0 hR1 P k l).1)
    (fun k l => (normal_dot_normal_bounds hR0 hR1 P k l).2)
    n₁ n₂ hu₁ hu₂ D₁ D₂ hD₁ hD₂ α β hα hβ h₁ h₂

/-- **Dual-cone inequality.** For a regular pentagon with `tan R ≥ 2` and unit `n₁, n₂ ∈ P*`,
`⟨n₁, n₂⟩ ≥ f(tan R)`. (Sharp: equality for the skip-two pair of unit edge normals.) -/
theorem dual_cone_inequality_fTan {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (P : RegularPentagon R) (htan : 2 ≤ Real.tan R) (n₁ n₂ : Vec3)
    (hn₁ : n₁ ∈ P.dualCone) (hn₂ : n₂ ∈ P.dualCone)
    (hu₁ : dot n₁ n₁ = 1) (hu₂ : dot n₂ n₂ = 1) :
    fTan (Real.tan R) ≤ dot n₁ n₂ := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have h4 : 4 * Real.cos R ^ 2 ≤ Real.sin R ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at htan
    nlinarith
  have h := dual_cone_inequality hR0 hR1 P (gram2_nonneg h4) n₁ n₂ hn₁ hn₂ hu₁ hu₂
  rw [← gram2_div_gram0 hR0 hR1, div_le_iff₀ (gram0_pos hR0 hR1)]
  linarith

end

end PentagonN3
