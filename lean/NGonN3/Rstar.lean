/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The optimal circumradius `R*(n)` and the edge-normal inner products.

With `m = ⌊n/2⌋`, `μ = cos(2πm/n)` (the smallest value of `cos(2πk/n)`), `γ = cos(π/n)`:
  `tan R*(n) = √(1 - 2μ) / γ`,
i.e. `tan R* = √3 / cos(π/n)` for even `n` (`μ = -1`) and `tan R* = √(1 + 2cos(π/n)) / cos(π/n)`
for odd `n` (`μ = -cos(π/n)`).

With `τ = tan R`, the unit inward edge normals satisfy (`edge_normal_inner`)
  `⟨e₀, e_k⟩ = (cos(2πk/n) + τ² γ²) / (1 + τ² γ²)`,
whose minimum over `k` is `f(τ) = (μ + τ²γ²)/(1 + τ²γ²)` (at `k = m`), and (`fTan_sub_half`)
  `f(τ) - 1/2 = (τ²γ² - (1 - 2μ)) / (2 (1 + τ²γ²))`.
So `f(τ) = 1/2` exactly at `τ = tan R*`, and `f(τ) > 1/2` for `τ > tan R*`.
The inradius `r` (`tan r = tan R · cos(π/n)`) of the optimum is `r* = arctan √(1 - 2μ)`:
`r* = 60°` for even `n`, `r* < 60°` for odd `n`.
-/
module

public import NGonN3.NGon
public meta import NGonN3.NGon

@[expose] public section

namespace NGonN3

noncomputable section

open Real

/-- `μ(n) = cos(2π⌊n/2⌋/n)`, the minimum of `cos(2πk/n)` over `k ∈ ℤ`. -/
def mu (n : ℕ) : ℝ := cos (2 * π * (n / 2 : ℕ) / n)

/-- `tan R*(n) = √(1 - 2μ) / cos(π/n)`. -/
def tauStar (n : ℕ) : ℝ := sqrt (1 - 2 * mu n) / cn n

/-- The optimal circumradius `R*(n) = arctan(√(1 - 2 cos(2π⌊n/2⌋/n)) / cos(π/n))`. -/
def Rstar (n : ℕ) : ℝ := arctan (tauStar n)

/-- The inradius of a regular `n`-gon of circumradius `R`: `tan r = tan R · cos(π/n)`. -/
def inradius (n : ℕ) (R : ℝ) : ℝ := arctan (tan R * cn n)

/-- `f(τ) = (μ + τ²γ²)/(1 + τ²γ²)`. -/
def fTan (n : ℕ) (τ : ℝ) : ℝ := (mu n + τ ^ 2 * cn n ^ 2) / (1 + τ ^ 2 * cn n ^ 2)

/-- Smallest Gram entry `cos² R · μ + sin² R · γ²` (scaled by `λ⁻²`). -/
def gmin (n : ℕ) (R : ℝ) : ℝ := cos R ^ 2 * mu n + sin R ^ 2 * cn n ^ 2

/-- Diagonal Gram entry `cos² R + sin² R · γ²` (scaled by `λ⁻²`). -/
def g0 (n : ℕ) (R : ℝ) : ℝ := cos R ^ 2 + sin R ^ 2 * cn n ^ 2

lemma mu_even {n : ℕ} (hn : 0 < n) (he : Even n) : mu n = -1 := by
  obtain ⟨m, rfl⟩ := he
  have hm : (m + m) / 2 = m := by omega
  unfold mu; rw [hm]
  have : 2 * π * (m : ℝ) / ((m + m : ℕ) : ℝ) = π := by
    have : (m : ℝ) ≠ 0 := by have : 0 < m := by omega
                             positivity
    push_cast; field_simp; ring
  rw [this, cos_pi]

lemma mu_odd {n : ℕ} (ho : Odd n) : mu n = -cn n := by
  obtain ⟨m, rfl⟩ := ho
  have hm : (2 * m + 1) / 2 = m := by omega
  unfold mu cn; rw [hm]
  have : 2 * π * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ) = π - π / ((2 * m + 1 : ℕ) : ℝ) := by
    have : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  rw [this, cos_pi_sub]

lemma mu_le {n : ℕ} (hn : 3 ≤ n) : mu n ≤ -1 / 2 := by
  rcases Nat.even_or_odd n with he | ho
  · rw [mu_even (by omega) he]; norm_num
  · rw [mu_odd ho]; linarith [half_le_cn hn]

lemma mu_ge (n : ℕ) : -1 ≤ mu n := neg_one_le_cos _

lemma one_sub_two_mu_pos {n : ℕ} (hn : 3 ≤ n) : 0 < 1 - 2 * mu n := by
  linarith [mu_le hn]

lemma tauStar_pos {n : ℕ} (hn : 3 ≤ n) : 0 < tauStar n := by
  unfold tauStar
  have := cn_pos hn
  have := Real.sqrt_pos.mpr (one_sub_two_mu_pos hn)
  positivity

/-- `(tan R*)² γ² = 1 - 2μ`. -/
lemma tauStar_sq_mul {n : ℕ} (hn : 3 ≤ n) : tauStar n ^ 2 * cn n ^ 2 = 1 - 2 * mu n := by
  unfold tauStar
  have hc := (cn_pos hn).ne'
  rw [div_pow, Real.sq_sqrt (one_sub_two_mu_pos hn).le]
  field_simp

/-- Even `n`: `tan R* = √3 / cos(π/n)`. -/
lemma tauStar_even {n : ℕ} (hn : 3 ≤ n) (he : Even n) : tauStar n = sqrt 3 / cn n := by
  unfold tauStar; rw [mu_even (by omega) he]; norm_num

/-- Odd `n`: `tan R* = √(1 + 2 cos(π/n)) / cos(π/n)`. -/
lemma tauStar_odd {n : ℕ} (ho : Odd n) : tauStar n = sqrt (1 + 2 * cn n) / cn n := by
  unfold tauStar; rw [mu_odd ho]; ring_nf

/-- The defining formula: `tan R*(n) = √(1 - 2 cos(2π⌊n/2⌋/n)) / cos(π/n)`. -/
theorem tan_Rstar (n : ℕ) :
    tan (Rstar n) = sqrt (1 - 2 * cos (2 * π * (n / 2 : ℕ) / n)) / cos (π / n) := by
  unfold Rstar; rw [tan_arctan]; rfl

lemma Rstar_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Rstar n := by
  unfold Rstar; rw [← arctan_zero]; exact arctan_strictMono (tauStar_pos hn)

lemma Rstar_lt {n : ℕ} : Rstar n < π / 2 := arctan_lt_pi_div_two _

/-- `f(τ) - 1/2 = (τ²γ² - (1 - 2μ)) / (2(1 + τ²γ²))`. -/
theorem fTan_sub_half (n : ℕ) (τ : ℝ) :
    fTan n τ - 1 / 2 = (τ ^ 2 * cn n ^ 2 - (1 - 2 * mu n)) / (2 * (1 + τ ^ 2 * cn n ^ 2)) := by
  unfold fTan
  have : 0 < 1 + τ ^ 2 * cn n ^ 2 := by positivity
  field_simp; ring

/-- `f(tan R*) = 1/2`. -/
theorem fTan_tauStar {n : ℕ} (hn : 3 ≤ n) : fTan n (tauStar n) = 1 / 2 := by
  have h := fTan_sub_half n (tauStar n)
  rw [tauStar_sq_mul hn, sub_self, zero_div] at h
  linarith

/-- For `τ > 0`: `f(τ) > 1/2 ↔ τ > tan R*`. -/
theorem half_lt_fTan_iff {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    1 / 2 < fTan n τ ↔ tauStar n < τ := by
  have h := fTan_sub_half n τ
  have hd : 0 < 2 * (1 + τ ^ 2 * cn n ^ 2) := by positivity
  have hc := cn_pos hn
  have hs := tauStar_sq_mul hn
  have ht := tauStar_pos hn
  constructor
  · intro hf
    have : 0 < (τ ^ 2 * cn n ^ 2 - (1 - 2 * mu n)) / (2 * (1 + τ ^ 2 * cn n ^ 2)) := by linarith
    have h2 : 0 < τ ^ 2 * cn n ^ 2 - (1 - 2 * mu n) := by
      by_contra hneg; push Not at hneg
      have := div_nonpos_of_nonpos_of_nonneg hneg hd.le; linarith
    by_contra hle; push Not at hle
    have : τ ^ 2 ≤ tauStar n ^ 2 := pow_le_pow_left₀ hτ.le hle 2
    nlinarith [sq_nonneg (cn n)]
  · intro hlt
    have : tauStar n ^ 2 < τ ^ 2 := pow_lt_pow_left₀ hlt ht.le (by norm_num)
    have h2 : 0 < τ ^ 2 * cn n ^ 2 - (1 - 2 * mu n) := by nlinarith [sq_pos_of_pos hc]
    have := div_pos h2 hd
    linarith

lemma g0_pos {n : ℕ} {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) : 0 < g0 n R := by
  unfold g0; have := (trig_pos hR0 hR1).2; positivity

/-- `2 gmin - g0 = cos² R (2μ - 1) + sin² R γ²`. -/
lemma two_gmin_sub_g0 (n : ℕ) (R : ℝ) :
    2 * gmin n R - g0 n R = sin R ^ 2 * cn n ^ 2 - cos R ^ 2 * (1 - 2 * mu n) := by
  unfold gmin g0; ring

lemma sin_eq_tan_mul_cos {R : ℝ} (hc : 0 < cos R) : sin R = tan R * cos R := by
  rw [tan_eq_sin_div_cos]; field_simp

/-- `2 gmin - g0 = cos² R · (tan² R γ² - (1 - 2μ))`. -/
lemma two_gmin_sub_g0_tan {n : ℕ} {R : ℝ} (hc : 0 < cos R) :
    2 * gmin n R - g0 n R = cos R ^ 2 * (tan R ^ 2 * cn n ^ 2 - (1 - 2 * mu n)) := by
  rw [two_gmin_sub_g0, sin_eq_tan_mul_cos hc]; ring

/-- `gmin / g0 = f(tan R)`. -/
lemma gmin_div_g0 {n : ℕ} {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) :
    gmin n R / g0 n R = fTan n (tan R) := by
  have hc := (trig_pos hR0 hR1).2
  have hg := (g0_pos (n := n) hR0 hR1).ne'
  have hd : (1 + tan R ^ 2 * cn n ^ 2) ≠ 0 := by positivity
  unfold fTan gmin
  rw [div_eq_div_iff hg hd]
  unfold g0; rw [sin_eq_tan_mul_cos hc]; ring

/-- At `R > R*`: `2 gmin > g0`. -/
lemma two_gmin_gt {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (h : tauStar n < tan R) : g0 n R < 2 * gmin n R := by
  have hc := (trig_pos hR0 hR1).2
  have ht := tauStar_pos hn
  have hs := tauStar_sq_mul hn
  have := two_gmin_sub_g0_tan (n := n) hc
  have h2 : tauStar n ^ 2 < tan R ^ 2 := pow_lt_pow_left₀ h ht.le (by norm_num)
  have h3 : 0 < tan R ^ 2 * cn n ^ 2 - (1 - 2 * mu n) := by
    nlinarith [sq_pos_of_pos (cn_pos hn)]
  have : 0 < cos R ^ 2 * (tan R ^ 2 * cn n ^ 2 - (1 - 2 * mu n)) := by positivity
  linarith

lemma tan_Rstar' (n : ℕ) : tan (Rstar n) = tauStar n := tan_arctan _

/-- At `R = R*`: `2 gmin = g0`. -/
lemma two_gmin_Rstar {n : ℕ} (hn : 3 ≤ n) : 2 * gmin n (Rstar n) = g0 n (Rstar n) := by
  have hc := (trig_pos (Rstar_pos hn) Rstar_lt).2
  have := two_gmin_sub_g0_tan (n := n) hc
  rw [tan_Rstar', tauStar_sq_mul hn, sub_self, mul_zero] at this
  linarith

/-! ### Inner products of the unit edge normals -/

/-- **Edge-normal inner products.** For a regular `n`-gon of circumradius `R ∈ (0, π/2)` and
`τ = tan R`, `⟨N₀, N_k⟩ / ⟨N₀, N₀⟩ = (cos(2πk/n) + τ² cos²(π/n)) / (1 + τ² cos²(π/n))`. -/
theorem edge_normal_ratio {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (P : RegularNGon n R) (k : ℤ) :
    dot (P.normal 0) (P.normal k) / dot (P.normal 0) (P.normal 0) =
      (cos (2 * π * k / n) + tan R ^ 2 * cn n ^ 2) / (1 + tan R ^ 2 * cn n ^ 2) := by
  have hc := (trig_pos hR0 hR1).2
  have hl := lam_pos hn hR0 hR1
  rw [P.normal_dot_normal, P.normal_dot_normal]
  simp only [sub_zero, sub_self, Int.cast_zero, mul_zero, zero_div, cos_zero]
  have hd : (1 + tan R ^ 2 * cn n ^ 2) ≠ 0 := by positivity
  have hg : lam n R ^ 2 * (cos R ^ 2 * 1 + sin R ^ 2 * cn n ^ 2) ≠ 0 := by positivity
  rw [div_eq_div_iff hg hd, sin_eq_tan_mul_cos hc]
  ring

/-- The unit inward edge normal `e_k = N_k / |N_k|`. -/
def RegularNGon.unitNormal {n : ℕ} {R : ℝ} (P : RegularNGon n R) (k : ℤ) : Vec3 :=
  (sqrt (dot (P.normal k) (P.normal k)))⁻¹ • P.normal k

/-- **Edge-normal inner products (unit form).**
`⟨e₀, e_k⟩ = (cos(2πk/n) + τ² cos²(π/n)) / (1 + τ² cos²(π/n))`, `τ = tan R`. -/
theorem edge_normal_inner {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (P : RegularNGon n R) (k : ℤ) :
    dot (P.unitNormal 0) (P.unitNormal k) =
      (cos (2 * π * k / n) + tan R ^ 2 * cn n ^ 2) / (1 + tan R ^ 2 * cn n ^ 2) := by
  rw [← edge_normal_ratio hn hR0 hR1 P k]
  unfold RegularNGon.unitNormal
  have e : dot (P.normal k) (P.normal k) = dot (P.normal 0) (P.normal 0) := by
    rw [P.normal_dot_normal, P.normal_dot_normal]; simp
  rw [e, dot_smul_left, dot_smul_right]
  have hpos : 0 < dot (P.normal 0) (P.normal 0) := by
    rw [P.normal_dot_normal]
    have := lam_pos hn hR0 hR1; have := (trig_pos hR0 hR1).2
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, cos_zero]; positivity
  have hs := Real.mul_self_sqrt hpos.le
  have hs0 : sqrt (dot (P.normal 0) (P.normal 0)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  rw [Real.sq_sqrt hpos.le]; ring


/-- The minimum of `⟨e₀, e_k⟩` over `k` is attained at the most opposite pair `k = ⌊n/2⌋` and
equals `f(tan R)`. -/
theorem edge_normal_inner_min {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (P : RegularNGon n R) (k : ℤ) :
    dot (P.unitNormal 0) (P.unitNormal (n / 2 : ℕ)) = fTan n (tan R) ∧
      fTan n (tan R) ≤ dot (P.unitNormal 0) (P.unitNormal k) := by
  rw [edge_normal_inner hn hR0 hR1, edge_normal_inner hn hR0 hR1]
  have hd : 0 < 1 + tan R ^ 2 * cn n ^ 2 := by positivity
  refine ⟨by unfold fTan mu; push_cast; rfl, ?_⟩
  unfold fTan
  apply div_le_div_of_nonneg_right _ hd.le
  have := cos_two_mul_ge n (by omega) k
  unfold mu; linarith

/-! ### The optimal inradius -/

/-- The inradius at the optimum: `r* = arctan √(1 - 2μ)`. -/
theorem inradius_Rstar {n : ℕ} (hn : 3 ≤ n) : inradius n (Rstar n) = arctan (sqrt (1 - 2 * mu n)) := by
  unfold inradius; rw [tan_Rstar']; unfold tauStar
  rw [div_mul_cancel₀ _ (cn_pos hn).ne']

/-- Even `n`: the optimal inradius is `60°`. -/
theorem inradius_Rstar_even {n : ℕ} (hn : 3 ≤ n) (he : Even n) : inradius n (Rstar n) = π / 3 := by
  rw [inradius_Rstar hn, mu_even (by omega) he]
  have : sqrt (1 - 2 * -1 : ℝ) = sqrt 3 := by norm_num
  rw [this]
  have h := arctan_tan (x := π / 3) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [tan_pi_div_three] at h; exact h

/-- Odd `n`: the optimal inradius is strictly less than `60°`. -/
theorem inradius_Rstar_odd_lt {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) : inradius n (Rstar n) < π / 3 := by
  rw [inradius_Rstar hn, mu_odd ho]
  have h := arctan_tan (x := π / 3) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [tan_pi_div_three] at h
  rw [← h]
  apply arctan_strictMono
  apply Real.sqrt_lt_sqrt (by linarith [cn_pos hn])
  linarith [cn_lt_one hn]

end

end NGonN3
