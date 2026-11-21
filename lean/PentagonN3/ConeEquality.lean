/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The equality case of the dual-cone inequality at `R = arctan 2`.

At `R = arctan 2` the raw inward normals `n_k = v_k × v_{k+1}` have Gram matrix
`⟨n_k, n_l⟩ = gv (l - k)` with `gv = (4/5, (1+√5)/5, 2/5, 2/5, (1+√5)/5)`, so the unit inward normals
are `ê_k = (√5/2) n_k` and the skip-two value is `f(2) = 1/2`.

**Equality case.** If `n₁, n₂ ∈ P*` are unit vectors with `⟨n₁, n₂⟩ = 1/2`, then
`{n₁, n₂} = {ê_k, ê_{k+2}}` for some `k`. Proof: write `D₁ n₁ = Σ α_k n_k`, `D₂ n₂ = Σ β_k n_k`
(`dualCone_subset_normalCone`). With `A = Σα`, `B = Σβ`,
  `D₁² ≤ (4/5) A²`,  `D₂² ≤ (4/5) B²`,  `D₁ D₂ / 2 ≥ (2/5) A B`
(Gram entries lie in `[2/5, 4/5]`), so all three are equalities. Equality in the first forces
`α_k α_l (4/5 - ⟨n_k, n_l⟩) = 0` for all `k, l`; off the diagonal the Gram entry is `< 4/5`, so `α`
is supported at a single index `k`, i.e. `n₁ = ê_k`; likewise `n₂ = ê_m`. Then
`⟨n_k, n_m⟩ = 2/5` forces `m - k ∈ {2, 3}`.
-/
module

public import PentagonN3.Rotation
public meta import PentagonN3.Rotation

@[expose] public section

namespace PentagonN3

open Fin.CommRing

noncomputable section

open RegularPentagon

/-- Gram entries `⟨n_k, n_{k+d}⟩` of the raw inward normals at `R = arctan 2`. -/
def gv : Fin 5 → ℝ := ![4 / 5, (1 + sqrt5) / 5, 2 / 5, 2 / 5, (1 + sqrt5) / 5]

@[simp] lemma gv0 : gv 0 = 4 / 5 := rfl
@[simp] lemma gv1 : gv 1 = (1 + sqrt5) / 5 := rfl
@[simp] lemma gv2 : gv 2 = 2 / 5 := rfl
@[simp] lemma gv3 : gv 3 = 2 / 5 := rfl
@[simp] lemma gv4 : gv 4 = (1 + sqrt5) / 5 := rfl

lemma normal_dot_normal_atan2 (P : RegularPentagon (Real.arctan 2)) (k l : Fin 5) :
    dot (P.normal k) (P.normal l) = gv (l - k) := by
  rw [normal_dot_normal]
  generalize l - k = d
  simp only [hval, cos_atan2, sin_atan2]
  induction d using fin5_cases <;>
    simp only [cx0, cx1, cx2, cx3, cx4, gv0, gv1, gv2, gv3, gv4, Fin.isValue, Fin.reduceAdd,
      Fin.reduceSub, c1, c2]
  · linear_combination (-sqrt5^4/625 + 4*sqrt5^2/125 + 4/25) * sqrt5_sq
  · linear_combination (sqrt5^4/625 + sqrt5^3/125 + sqrt5^2/125 + sqrt5/25 + 1/25) * sqrt5_sq
  · linear_combination (2*sqrt5^4/625 + 2*sqrt5^2/125 + 2/25) * sqrt5_sq
  · linear_combination (2*sqrt5^4/625 + 2*sqrt5^2/125 + 2/25) * sqrt5_sq
  · linear_combination (sqrt5^4/625 + sqrt5^3/125 + sqrt5^2/125 + sqrt5/25 + 1/25) * sqrt5_sq

lemma gv_le (d : Fin 5) : gv d ≤ 4 / 5 := by
  induction d using fin5_cases <;> simp only [gv0, gv1, gv2, gv3, gv4] <;>
    linarith [sqrt5_lt_three]

lemma gv_ge (d : Fin 5) : 2 / 5 ≤ gv d := by
  induction d using fin5_cases <;> simp only [gv0, gv1, gv2, gv3, gv4] <;>
    linarith [sqrt5_gt_two]

lemma gv_lt (d : Fin 5) (hd : d ≠ 0) : gv d < 4 / 5 := by
  induction d using fin5_cases
  · exact absurd rfl hd
  all_goals simp only [gv1, gv2, gv3, gv4]; linarith [sqrt5_lt_three]

lemma eq_two_or_three_of_gv (d : Fin 5) (h : gv d = 2 / 5) : d = 2 ∨ d = 3 := by
  induction d using fin5_cases
  · simp only [gv0] at h; norm_num at h
  · simp only [gv1] at h; linarith [sqrt5_gt_two]
  · left; rfl
  · right; rfl
  · simp only [gv4] at h; linarith [sqrt5_gt_two]

lemma fin5_sub_three (m : Fin 5) : m - 3 = m + 2 := by fin_cases m <;> rfl

lemma double_sum_const (α β : Fin 5 → ℝ) (c : ℝ) :
    ∑ k, ∑ l, α k * β l * c = c * ((∑ k, α k) * (∑ l, β l)) := by
  simp only [Fin.sum_univ_five]; ring

/-- A nonnegative coefficient vector whose off-diagonal products vanish and whose sum is positive
is supported at a single index. -/
lemma single_support (α : Fin 5 → ℝ) (hpos : 0 < ∑ k, α k)
    (hoff : ∀ k l, k ≠ l → α k * α l = 0) :
    ∃ k, 0 < α k ∧ (∀ l, l ≠ k → α l = 0) ∧ (∑ l, α l) = α k := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < α k := by
    by_contra hneg
    push Not at hneg
    have : ∑ k, α k ≤ 0 := Finset.sum_nonpos (fun k _ => hneg k)
    linarith
  have hz : ∀ l, l ≠ k → α l = 0 := by
    intro l hl
    rcases mul_eq_zero.mp (hoff k l (Ne.symm hl)) with h | h
    · linarith
    · exact h
  refine ⟨k, hk, hz, ?_⟩
  exact Finset.sum_eq_single k (fun l _ hl => hz l hl) (fun h => absurd (Finset.mem_univ k) h)

/-- From the sum of a double sum of nonnegative terms being zero, every term vanishes. -/
lemma double_sum_eq_zero {f : Fin 5 → Fin 5 → ℝ} (hf : ∀ k l, 0 ≤ f k l)
    (h : ∑ k, ∑ l, f k l = 0) (k l : Fin 5) : f k l = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun l _ => hf k l))).1 h k (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hf k l)).1 h1 l (Finset.mem_univ _)

/-- If `0 < x ≤ a`, `0 < y ≤ b` and `a b ≤ x y`, then `x = a` and `y = b`. -/
lemma eq_of_mul_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hxa : x ≤ a) (hyb : y ≤ b)
    (hp : a * b ≤ x * y) : x = a ∧ y = b := by
  have h1 : a * y ≤ a * b := mul_le_mul_of_nonneg_left hyb (by linarith)
  have h1' : b * x ≤ b * a := mul_le_mul_of_nonneg_left hxa (by linarith)
  have h2 : (a - x) * y ≤ 0 := by
    have : (a - x) * y = a * y - x * y := by ring
    linarith
  have h2' : (b - y) * x ≤ 0 := by
    have : (b - y) * x = b * x - x * y := by ring
    linarith
  have h3 : a - x ≤ 0 := by
    by_contra hc; push Not at hc; have := mul_pos hc hy; linarith
  have h3' : b - y ≤ 0 := by
    by_contra hc; push Not at hc; have := mul_pos hc hx; linarith
  constructor <;> linarith

/-- The positive scaling in a single-support representation is `√5/2`. -/
lemma unit_of_single {P : RegularPentagon (Real.arctan 2)} {n : Vec3} {D a : ℝ} {k : Fin 5}
    (hD : 0 < D) (ha : 0 < a) (hDa : D ^ 2 = 4 / 5 * a ^ 2) (h : D • n = a • P.normal k) :
    n = (sqrt5 / 2) • P.normal k := by
  have hs : 0 < sqrt5 := by linarith [sqrt5_gt_two]
  have h2 : 2 * a = sqrt5 * D := by
    have hprod : (2 * a - sqrt5 * D) * (2 * a + sqrt5 * D) = 0 := by
      linear_combination (-5) * hDa - D ^ 2 * sqrt5_sq
    rcases mul_eq_zero.mp hprod with h' | h'
    · linarith
    · nlinarith [mul_pos hs hD]
  have : D • n = D • ((sqrt5 / 2) • P.normal k) := by
    rw [h, smul_smul]; congr 1; linarith
  exact smul_right_injective Vec3 hD.ne' this

set_option maxHeartbeats 1000000 in
/-- **Equality case of the dual-cone inequality at `R = arctan 2`.** Two unit vectors of the dual
cone at angle exactly `60°` are a skip-two pair of unit inward edge normals `ê_k = (√5/2) n_k`. -/
theorem cone_equality (P : RegularPentagon (Real.arctan 2)) (n₁ n₂ : Vec3)
    (hn₁ : n₁ ∈ P.dualCone) (hn₂ : n₂ ∈ P.dualCone)
    (hu₁ : dot n₁ n₁ = 1) (hu₂ : dot n₂ n₂ = 1) (h : dot n₁ n₂ = 1 / 2) :
    ∃ k : Fin 5, (n₁ = (sqrt5 / 2) • P.normal k ∧ n₂ = (sqrt5 / 2) • P.normal (k + 2)) ∨
      (n₂ = (sqrt5 / 2) • P.normal k ∧ n₁ = (sqrt5 / 2) • P.normal (k + 2)) := by
  obtain ⟨D₁, hD₁, α, hα, h₁⟩ :=
    dualCone_subset_normalCone arctan_two_pos arctan_two_lt P n₁ hn₁
  obtain ⟨D₂, hD₂, β, hβ, h₂⟩ :=
    dualCone_subset_normalCone arctan_two_pos arctan_two_lt P n₂ hn₂
  have hG : ∀ k l, dot (P.normal k) (P.normal l) = gv (l - k) :=
    fun k l => normal_dot_normal_atan2 P k l
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ k, α k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ k, β k := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact Finset.sum_nonneg (fun k _ => hα k)
  have hB0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg (fun k _ => hβ k)
  -- expansions
  have e11 : D₁ ^ 2 = ∑ k, ∑ l, α k * α l * dot (P.normal k) (P.normal l) := by
    rw [← dot_sum_sum, ← h₁, dot_smul_left, dot_smul_right, hu₁]; ring
  have e22 : D₂ ^ 2 = ∑ k, ∑ l, β k * β l * dot (P.normal k) (P.normal l) := by
    rw [← dot_sum_sum, ← h₂, dot_smul_left, dot_smul_right, hu₂]; ring
  have e12 : D₁ * D₂ / 2 = ∑ k, ∑ l, α k * β l * dot (P.normal k) (P.normal l) := by
    rw [← dot_sum_sum, ← h₁, ← h₂, dot_smul_left, dot_smul_right, h]; ring
  -- defect sums
  have z11 : ∑ k, ∑ l, α k * α l * (4 / 5 - dot (P.normal k) (P.normal l)) =
      4 / 5 * A ^ 2 - D₁ ^ 2 := by
    rw [e11]; simp only [mul_sub, Finset.sum_sub_distrib]; rw [double_sum_const, ← hA]; ring
  have z22 : ∑ k, ∑ l, β k * β l * (4 / 5 - dot (P.normal k) (P.normal l)) =
      4 / 5 * B ^ 2 - D₂ ^ 2 := by
    rw [e22]; simp only [mul_sub, Finset.sum_sub_distrib]; rw [double_sum_const, ← hB]; ring
  have z12 : ∑ k, ∑ l, α k * β l * (dot (P.normal k) (P.normal l) - 2 / 5) =
      D₁ * D₂ / 2 - 2 / 5 * (A * B) := by
    rw [e12]; simp only [mul_sub, Finset.sum_sub_distrib]; rw [double_sum_const, ← hA, ← hB]
  have t11 : ∀ k l, 0 ≤ α k * α l * (4 / 5 - dot (P.normal k) (P.normal l)) := fun k l =>
    mul_nonneg (mul_nonneg (hα k) (hα l)) (by rw [hG]; linarith [gv_le (l - k)])
  have t22 : ∀ k l, 0 ≤ β k * β l * (4 / 5 - dot (P.normal k) (P.normal l)) := fun k l =>
    mul_nonneg (mul_nonneg (hβ k) (hβ l)) (by rw [hG]; linarith [gv_le (l - k)])
  have t12 : ∀ k l, 0 ≤ α k * β l * (dot (P.normal k) (P.normal l) - 2 / 5) := fun k l =>
    mul_nonneg (mul_nonneg (hα k) (hβ l)) (by rw [hG]; linarith [gv_ge (l - k)])
  have i11 : D₁ ^ 2 ≤ 4 / 5 * A ^ 2 := by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => t11 k l))
    linarith
  have i22 : D₂ ^ 2 ≤ 4 / 5 * B ^ 2 := by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => t22 k l))
    linarith
  have i12 : 4 / 5 * (A * B) ≤ D₁ * D₂ := by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => t12 k l))
    linarith
  -- all three inequalities are equalities
  have hsq : (4 / 5 * (A * B)) ^ 2 ≤ (D₁ * D₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) i12 2
  obtain ⟨q11, q22⟩ := eq_of_mul_le (by positivity : 0 < D₁ ^ 2) (by positivity : 0 < D₂ ^ 2)
    i11 i22 (by nlinarith)
  have hD₁s : 0 < D₁ ^ 2 := by positivity
  have hD₂s : 0 < D₂ ^ 2 := by positivity
  -- single support
  have hApos : 0 < A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · rw [← h] at q11; linarith
  have hBpos : 0 < B := by
    rcases hB0.lt_or_eq with h | h
    · exact h
    · rw [← h] at q22; linarith
  have offα : ∀ k l, k ≠ l → α k * α l = 0 := by
    intro k l hkl
    have hz := double_sum_eq_zero t11 (by rw [z11]; linarith) k l
    have hlt : 0 < 4 / 5 - dot (P.normal k) (P.normal l) := by
      rw [hG]; linarith [gv_lt (l - k) (sub_ne_zero.mpr (Ne.symm hkl))]
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · linarith
  have offβ : ∀ k l, k ≠ l → β k * β l = 0 := by
    intro k l hkl
    have hz := double_sum_eq_zero t22 (by rw [z22]; linarith) k l
    have hlt : 0 < 4 / 5 - dot (P.normal k) (P.normal l) := by
      rw [hG]; linarith [gv_lt (l - k) (sub_ne_zero.mpr (Ne.symm hkl))]
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · linarith
  obtain ⟨k, hk, hzk, hsk⟩ := single_support α (by rw [← hA]; exact hApos) offα
  obtain ⟨m, hm, hzm, hsm⟩ := single_support β (by rw [← hB]; exact hBpos) offβ
  have hn1 : D₁ • n₁ = α k • P.normal k := by
    rw [h₁]
    exact Finset.sum_eq_single k (fun l _ hl => by rw [hzk l hl, zero_smul])
      (fun h => absurd (Finset.mem_univ k) h)
  have hn2 : D₂ • n₂ = β m • P.normal m := by
    rw [h₂]
    exact Finset.sum_eq_single m (fun l _ hl => by rw [hzm l hl, zero_smul])
      (fun h => absurd (Finset.mem_univ m) h)
  have ek : n₁ = (sqrt5 / 2) • P.normal k :=
    unit_of_single hD₁ hk (by rw [q11, hA, hsk]) hn1
  have em : n₂ = (sqrt5 / 2) • P.normal m :=
    unit_of_single hD₂ hm (by rw [q22, hB, hsm]) hn2
  -- the Gram entry is the skip-two value
  have hgv : gv (m - k) = 2 / 5 := by
    have := h
    rw [ek, em, dot_smul_left, dot_smul_right, hG] at this
    linear_combination (4 / 5) * this - (gv (m - k) / 5) * sqrt5_sq
  rcases eq_two_or_three_of_gv _ hgv with h2 | h3
  · refine ⟨k, Or.inl ⟨ek, ?_⟩⟩
    rw [em, show m = k + 2 by rw [← h2]; ring]
  · refine ⟨m, Or.inr ⟨em, ?_⟩⟩
    have : k = m + 2 := by
      have e : k = m - (m - k) := by ring
      rw [e, h3, fin5_sub_three]
    rw [ek, this]

end

end PentagonN3
