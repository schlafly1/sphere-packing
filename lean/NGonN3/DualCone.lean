/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The sharp dual-cone inequality for a regular spherical `n`-gon, and its equality case.

For unit vectors `u₁, u₂` in the dual cone `P* = {u : ⟨u, v_k⟩ ≥ 0 ∀ k}`, if `gmin ≥ 0`
(in particular whenever `tan R ≥ tan R*`), then
  `gmin ≤ g0 · ⟨u₁, u₂⟩`,   i.e.   `⟨u₁, u₂⟩ ≥ f(tan R)`.

Proof (elementary, division free):
1. **Spanning** (`dualCone_subset_normalCone`). `P*` lies in the nonnegative cone of the inward
   normals `N_k = v_k × v_{k+1}`. We triangulate the polar `n`-gon from `N₀` into the cones
   `(N₀, N_j, N_{j+1})`, `1 ≤ j ≤ n - 2`. With `t_j = ⟨u, N₀ × N_j⟩` we have `t₁ ≥ 0 ≥ t_{n-1}`,
   so some `j` has `t_j ≥ 0 ≥ t_{j+1}`; the vector Cramer identity then writes `u` as a
   nonnegative combination of `N₀, N_j, N_{j+1}`, because
   `N_j × N_{j+1} = det(v_j, v_{j+1}, v_{j+2}) v_{j+1}` and `det(N₀, N_j, N_{j+1}) > 0`
   (`= λ³ cos² R sin R cos(π/n) · 4 sin(πj/n) sin(π/n) sin(π(j+1)/n)`).
2. **Gram inequality.** All Gram entries `⟨N_i, N_j⟩` lie in `[λ² gmin, λ² g0]`; expanding the
   combinations gives `⟨x, y⟩ ≥ λ² gmin (Σα)(Σβ)` and `|x|² ≤ λ² g0 (Σα)²`.

Equality (`cone_equality`, at `R = R*` where `2 gmin = g0`): both combinations are supported at a
single normal, so `u₁ = e_a`, `u₂ = e_b` are unit edge normals with `cos(2π(b-a)/n) = μ`, i.e.
`b ≡ a ± ⌊n/2⌋ (mod n)`.
-/
module

public import NGonN3.Separation
public meta import NGonN3.Separation

@[expose] public section

namespace NGonN3

noncomputable section

open Real RegularNGon

/-! ### The determinant of three normal directions -/

lemma nvec_det (n : ℕ) (R : ℝ) (a b c : ℤ) :
    det3 (nvec n R a) (nvec n R b) (nvec n R c) =
      cos R ^ 2 * (sin R * cn n) *
        (sin (phi n b - phi n a) + sin (phi n c - phi n b) - sin (phi n c - phi n a)) := by
  simp only [det3, dot, cross, nvec, sin_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma nvec_det_pos {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) (j : ℤ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 2) :
    0 < det3 (nvec n R 0) (nvec n R j) (nvec n R (j + 1)) := by
  rw [nvec_det]
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have hcn := cn_pos hn
  have hnr : (0 : ℝ) < n := by positivity
  have e1 : phi n j - phi n 0 = 2 * (π * j / n) := by unfold phi theta; push_cast; ring
  have e2 : phi n (j + 1) - phi n j = 2 * (π / n) := by unfold phi theta; push_cast; ring
  have e3 : phi n (j + 1) - phi n 0 = 2 * (π * j / n) + 2 * (π / n) := by
    unfold phi theta; push_cast; ring
  rw [e1, e2, e3, sin_add_sin_sub_sin]
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjr2 : (j : ℝ) + 2 ≤ n := by
    have : j + 2 ≤ (n : ℤ) := by omega
    exact_mod_cast this
  have s1 : 0 < sin (π * j / n) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hnr]; nlinarith [pi_pos]
  have s2 : 0 < sin (π / n) := sn_pos hn
  have s3 : 0 < sin (π * j / n + π / n) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← add_div, div_lt_iff₀ hnr]; nlinarith [pi_pos]
  positivity

lemma det3_smul3 (a : ℝ) (x y z : Vec3) : det3 (a • x) (a • y) (a • z) = a ^ 3 * det3 x y z := by
  simp only [det3, dot, cross, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-! ### Spanning lemma -/

/-- **Spanning lemma.** Every `u` in the dual cone is a nonnegative combination of three inward
normals `N₀, N_j, N_{j+1}` (`1 ≤ j ≤ n - 2`), with positive scaling `D`. -/
theorem dualCone_subset_normalCone {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (P : RegularNGon n R) (u : Vec3) (hu : u ∈ P.dualCone) :
    ∃ D : ℝ, 0 < D ∧ ∃ (idx : Fin 3 → ℤ) (α : Fin 3 → ℝ), (∀ t, 0 ≤ α t) ∧
      (∀ t t', t ≠ t' → ¬ (n : ℤ) ∣ (idx t' - idx t)) ∧
      D • u = ∑ t, α t • P.normal (idx t) := by
  have hv : ∀ k, 0 ≤ dot u (P.vertex k) := hu
  -- consecutive normals
  have CC : ∀ j : ℤ, cross (P.normal j) (P.normal (j + 1)) =
      det3 (P.vertex j) (P.vertex (j + 1)) (P.vertex (j + 1 + 1)) • P.vertex (j + 1) := by
    intro j; unfold normal; exact cross_cross_shared _ _ _
  have DV : ∀ j : ℤ, 0 ≤ det3 (P.vertex j) (P.vertex (j + 1)) (P.vertex (j + 1 + 1)) := by
    intro j; exact P.normal_dot_vertex_nonneg hn hR0 hR1 j _
  have CCu : ∀ j : ℤ, 0 ≤ dot u (cross (P.normal j) (P.normal (j + 1))) := by
    intro j; rw [CC, dot_smul_right]; exact mul_nonneg (DV j) (hv _)
  set t : ℤ → ℝ := fun j => dot u (cross (P.normal 0) (P.normal j)) with ht
  have t1 : 0 ≤ t 1 := by have := CCu 0; simpa [ht] using this
  have tlast : t (n - 1) ≤ 0 := by
    have h := CCu (n - 1)
    have e : P.normal ((n : ℤ) - 1 + 1) = P.normal 0 := by
      have := P.normal_add_mul (by omega) 0 1
      rw [show (0 : ℤ) + n * 1 = n - 1 + 1 by ring] at this; exact this
    rw [e, dot_cross_swap] at h
    simp only [ht]; linarith
  -- discrete intermediate value theorem
  have hex : ∃ i : ℕ, 1 ≤ i ∧ t ((i : ℤ) + 1) ≤ 0 := ⟨n - 2, by omega, by
    have : ((n - 2 : ℕ) : ℤ) + 1 = n - 1 := by omega
    rw [this]; exact tlast⟩
  classical
  set j := Nat.find hex with hjdef
  have hjspec := Nat.find_spec hex
  rw [← hjdef] at hjspec
  obtain ⟨hj1, htj1⟩ := hjspec
  have hjle : j ≤ n - 2 := by
    rw [hjdef]; exact Nat.find_min' hex ⟨by omega, by
      have : ((n - 2 : ℕ) : ℤ) + 1 = n - 1 := by omega
      rw [this]; exact tlast⟩
  have htj : 0 ≤ t j := by
    rcases Nat.eq_or_lt_of_le hj1 with h | h
    · rw [← h]; exact_mod_cast t1
    · have hmin := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
      push Not at hmin
      have := hmin (by omega)
      have e : ((j - 1 : ℕ) : ℤ) + 1 = j := by omega
      rw [e] at this; exact this.le
  -- Cramer
  have hdet : 0 < det3 (P.normal 0) (P.normal j) (P.normal (j + 1)) := by
    rw [P.normal_eq, P.normal_eq, P.normal_eq, det3_smul3, Frame.act_det3]
    have hl := lam_pos hn hR0 hR1
    have := nvec_det_pos hn hR0 hR1 j (by exact_mod_cast hj1)
      (by have : (j : ℤ) ≤ ((n - 2 : ℕ) : ℤ) := by exact_mod_cast hjle
          omega)
    positivity
  have hcr := cramer (P.normal 0) (P.normal j) (P.normal (j + 1)) u
  rw [dot_cross_swap u (P.normal 0) (P.normal (j + 1))] at hcr
  refine ⟨_, hdet, ![0, j, j + 1],
    ![dot u (cross (P.normal j) (P.normal (j + 1))), -t (j + 1), t j], ?_, ?_, ?_⟩
  · intro s; induction s using fin3_cases'
    · exact CCu j
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    · simpa using htj
  · have hjn : (j : ℤ) + 1 < n := by omega
    intro s s' hss'
    have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    induction s using fin3_cases' <;> induction s' using fin3_cases' <;>
      simp only [ne_eq, not_true_eq_false] at hss' <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] <;>
      rintro ⟨q, hq⟩ <;>
      rcases lt_trichotomy q 0 with hq0 | hq0 | hq0 <;>
      first
        | (subst hq0; omega)
        | nlinarith
  · rw [hcr, Fin.sum_univ_three]
    simp [ht]

/-! ### The Gram inequality -/

lemma dot_sum_sum3 (r s : Fin 3 → Vec3) (α β : Fin 3 → ℝ) :
    dot (∑ k, α k • r k) (∑ l, β l • s l) = ∑ k, ∑ l, α k * β l * dot (r k) (s l) := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

lemma double_sum_const3 (α β : Fin 3 → ℝ) (c : ℝ) :
    ∑ k, ∑ l, α k * β l * c = c * ((∑ k, α k) * (∑ l, β l)) := by
  simp only [Fin.sum_univ_three]; ring

/-- **Abstract Gram inequality.** If all `⟨r_k, r'_l⟩ ≥ lo ≥ 0` and all `⟨r_k, r_l⟩`,
`⟨r'_k, r'_l⟩ ≤ hi`, then unit vectors `n₁ ∈ cone(r)`, `n₂ ∈ cone(r')` satisfy
`lo ≤ hi · ⟨n₁, n₂⟩`. -/
theorem gram_cone_inequality (r r' : Fin 3 → Vec3) (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hlow : ∀ k l, lo ≤ dot (r k) (r' l)) (hhigh : ∀ k l, dot (r k) (r l) ≤ hi)
    (hhigh' : ∀ k l, dot (r' k) (r' l) ≤ hi)
    (n₁ n₂ : Vec3) (h₁ : dot n₁ n₁ = 1) (h₂ : dot n₂ n₂ = 1)
    (D₁ D₂ : ℝ) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (α β : Fin 3 → ℝ)
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hn₁ : D₁ • n₁ = ∑ k, α k • r k) (hn₂ : D₂ • n₂ = ∑ k, β k • r' k) :
    lo ≤ hi * dot n₁ n₂ := by
  set A := ∑ k, α k with hA
  set B := ∑ k, β k with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun k _ => hα k)
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun k _ => hβ k)
  have e12 : D₁ * D₂ * dot n₁ n₂ = ∑ k, ∑ l, α k * β l * dot (r k) (r' l) := by
    rw [← dot_sum_sum3, ← hn₁, ← hn₂, dot_smul_left, dot_smul_right]; ring
  have l12 : lo * (A * B) ≤ D₁ * D₂ * dot n₁ n₂ := by
    rw [e12, ← double_sum_const3]
    exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ =>
      mul_le_mul_of_nonneg_left (hlow k l) (mul_nonneg (hα k) (hβ l))))
  have uself : ∀ (D : ℝ) (n : Vec3) (ρ : Fin 3 → Vec3) (γ : Fin 3 → ℝ), dot n n = 1 →
      (∀ k l, dot (ρ k) (ρ l) ≤ hi) → (∀ k, 0 ≤ γ k) →
      D • n = ∑ k, γ k • ρ k → D ^ 2 ≤ hi * (∑ k, γ k) ^ 2 := by
    intro D n ρ γ hn hρ hγ hDn
    have e : D ^ 2 = ∑ k, ∑ l, γ k * γ l * dot (ρ k) (ρ l) := by
      rw [← dot_sum_sum3, ← hDn, dot_smul_left, dot_smul_right, hn]; ring
    rw [e, sq, ← double_sum_const3]
    exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ =>
      mul_le_mul_of_nonneg_left (hρ k l) (mul_nonneg (hγ k) (hγ l))))
  have u1 := uself D₁ n₁ r α h₁ hhigh hα hn₁
  have u2 := uself D₂ n₂ r' β h₂ hhigh' hβ hn₂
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
  have key : D₁ * D₂ * lo ≤ D₁ * D₂ * (hi * dot n₁ n₂) := by
    have : lo * (D₁ * D₂) ≤ lo * (hi * (A * B)) := mul_le_mul_of_nonneg_left hprod hlo
    nlinarith
  exact le_of_mul_le_mul_left key (mul_pos hD₁ hD₂)

/-! ### Gram bounds for the normals -/

lemma normal_dot_normal_ge {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (P : RegularNGon n R) (i j : ℤ) :
    lam n R ^ 2 * gmin n R ≤ dot (P.normal i) (P.normal j) := by
  rw [P.normal_dot_normal]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold gmin mu
  have := cos_two_mul_ge n (by omega) (j - i)
  have := sq_nonneg (cos R)
  nlinarith

lemma normal_dot_normal_le {n : ℕ} {R : ℝ} (P : RegularNGon n R) (i j : ℤ) :
    dot (P.normal i) (P.normal j) ≤ lam n R ^ 2 * g0 n R := by
  rw [P.normal_dot_normal]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold g0
  have := cos_le_one (2 * π * ((j - i : ℤ) : ℝ) / n)
  have := sq_nonneg (cos R)
  nlinarith

lemma normal_dot_normal_lt {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (P : RegularNGon n R) (i j : ℤ) (hij : ¬ (n : ℤ) ∣ (j - i)) :
    dot (P.normal i) (P.normal j) < lam n R ^ 2 * g0 n R := by
  rw [P.normal_dot_normal]
  have hl := lam_pos hn hR0 hR1
  apply mul_lt_mul_of_pos_left _ (by positivity)
  unfold g0
  have := cos_two_mul_lt_one n (by omega) (j - i) hij
  have := (trig_pos hR0 hR1).2
  have : 0 < cos R ^ 2 := by positivity
  nlinarith

lemma normal_self {n : ℕ} {R : ℝ} (P : RegularNGon n R) (i : ℤ) :
    dot (P.normal i) (P.normal i) = lam n R ^ 2 * g0 n R := by
  rw [P.normal_dot_normal]; simp [g0]

/-! ### The dual-cone inequality -/

/-- **Dual-cone inequality (Gram form).** For unit `u₁, u₂ ∈ P*`, if `gmin ≥ 0`, then
`gmin ≤ g0 · ⟨u₁, u₂⟩`. -/
theorem dual_cone_inequality {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (P : RegularNGon n R) (hg : 0 ≤ gmin n R) (u₁ u₂ : Vec3)
    (hu₁ : u₁ ∈ P.dualCone) (hu₂ : u₂ ∈ P.dualCone)
    (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) :
    gmin n R ≤ g0 n R * dot u₁ u₂ := by
  obtain ⟨D₁, hD₁, i₁, α, hα, -, e₁⟩ := dualCone_subset_normalCone hn hR0 hR1 P u₁ hu₁
  obtain ⟨D₂, hD₂, i₂, β, hβ, -, e₂⟩ := dualCone_subset_normalCone hn hR0 hR1 P u₂ hu₂
  have hl := lam_pos hn hR0 hR1
  have hg0 := g0_pos (n := n) hR0 hR1
  have h := gram_cone_inequality (fun t => P.normal (i₁ t)) (fun t => P.normal (i₂ t))
    (lam n R ^ 2 * gmin n R) (lam n R ^ 2 * g0 n R) (by positivity) (by positivity)
    (fun k l => normal_dot_normal_ge hn P _ _) (fun k l => normal_dot_normal_le P _ _)
    (fun k l => normal_dot_normal_le P _ _) u₁ u₂ h₁ h₂ D₁ D₂ hD₁ hD₂ α β hα hβ e₁ e₂
  have hl2 : 0 < lam n R ^ 2 := by positivity
  nlinarith

/-- **Dual-cone inequality.** If `tan R ≥ tan R*(n)` then unit vectors of the dual cone satisfy
`⟨u₁, u₂⟩ ≥ f(tan R)`, the inner product of the most opposite pair of unit edge normals. -/
theorem dual_cone_inequality_fTan {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (P : RegularNGon n R) (htan : tauStar n ≤ tan R) (u₁ u₂ : Vec3)
    (hu₁ : u₁ ∈ P.dualCone) (hu₂ : u₂ ∈ P.dualCone)
    (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) :
    fTan n (tan R) ≤ dot u₁ u₂ := by
  have hc := (trig_pos hR0 hR1).2
  have hg0 := g0_pos (n := n) hR0 hR1
  have hgmin : 0 ≤ gmin n R := by
    have e := two_gmin_sub_g0_tan (n := n) hc
    have ht := tauStar_pos hn
    have h2 : tauStar n ^ 2 ≤ tan R ^ 2 := pow_le_pow_left₀ ht.le htan 2
    have hs := tauStar_sq_mul hn
    have : 0 ≤ tan R ^ 2 * cn n ^ 2 - (1 - 2 * mu n) := by nlinarith [sq_nonneg (cn n)]
    have : 0 ≤ cos R ^ 2 * (tan R ^ 2 * cn n ^ 2 - (1 - 2 * mu n)) := by positivity
    have : 0 < g0 n R := hg0
    linarith
  have h := dual_cone_inequality hn hR0 hR1 P hgmin u₁ u₂ hu₁ hu₂ h₁ h₂
  rw [← gmin_div_g0 hR0 hR1, div_le_iff₀ hg0]
  linarith

/-! ### The equality case -/

lemma single_support3 (α : Fin 3 → ℝ) (hpos : 0 < ∑ k, α k)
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

lemma double_sum_eq_zero3 {f : Fin 3 → Fin 3 → ℝ} (hf : ∀ k l, 0 ≤ f k l)
    (h : ∑ k, ∑ l, f k l = 0) (k l : Fin 3) : f k l = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun l _ => hf k l))).1 h k (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hf k l)).1 h1 l (Finset.mem_univ _)

lemma eq_of_mul_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hxa : x ≤ a) (hyb : y ≤ b)
    (hp : a * b ≤ x * y) : x = a ∧ y = b := by
  have h1 : a * y ≤ a * b := mul_le_mul_of_nonneg_left hyb (by linarith)
  have h1' : b * x ≤ b * a := mul_le_mul_of_nonneg_left hxa (by linarith)
  have h3 : a - x ≤ 0 := by
    by_contra hc; push Not at hc; have := mul_pos hc hy; nlinarith
  have h3' : b - y ≤ 0 := by
    by_contra hc; push Not at hc; have := mul_pos hc hx; nlinarith
  constructor <;> linarith

/-- The length `|N_k| = λ √g0` of the raw normals. -/
def nrm (n : ℕ) (R : ℝ) : ℝ := lam n R * sqrt (g0 n R)

lemma nrm_pos {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) : 0 < nrm n R := by
  unfold nrm; have := lam_pos hn hR0 hR1; have := Real.sqrt_pos.mpr (g0_pos (n := n) hR0 hR1)
  positivity

lemma nrm_sq {n : ℕ} {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) :
    nrm n R ^ 2 = lam n R ^ 2 * g0 n R := by
  unfold nrm; rw [mul_pow, Real.sq_sqrt (g0_pos hR0 hR1).le]

lemma unit_of_single {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    {N u : Vec3} {D a : ℝ}
    (hD : 0 < D) (ha : 0 < a) (hDa : D ^ 2 = lam n R ^ 2 * g0 n R * a ^ 2) (h : D • u = a • N) :
    nrm n R • u = N := by
  have hp := nrm_pos hn hR0 hR1
  have hsq := nrm_sq (n := n) hR0 hR1
  have h2 : D = nrm n R * a := by
    have hprod : (D - nrm n R * a) * (D + nrm n R * a) = 0 := by
      linear_combination hDa - a ^ 2 * hsq
    rcases mul_eq_zero.mp hprod with h' | h'
    · linarith
    · nlinarith [mul_pos hp ha]
  have : a • (nrm n R • u) = a • N := by
    rw [smul_smul, mul_comm, ← h2, h]
  exact smul_right_injective Vec3 ha.ne' this

set_option maxHeartbeats 1000000 in
/-- **Equality case of the dual-cone inequality at `R = R*`.** Two unit vectors of the dual cone
at angle exactly `60°` are unit edge normals `e_a = N_a / |N_a|`, `e_b`, with
`cos(2π(b - a)/n) = μ`. -/
theorem cone_equality_raw {n : ℕ} (hn : 3 ≤ n) (P : RegularNGon n (Rstar n)) (u₁ u₂ : Vec3)
    (hu₁ : u₁ ∈ P.dualCone) (hu₂ : u₂ ∈ P.dualCone)
    (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) (h : dot u₁ u₂ = 1 / 2) :
    ∃ a b : ℤ, nrm n (Rstar n) • u₁ = P.normal a ∧ nrm n (Rstar n) • u₂ = P.normal b ∧
      cos (2 * π * ((b - a : ℤ) : ℝ) / n) = mu n := by
  have hR0 := Rstar_pos hn
  have hR1 : Rstar n < π / 2 := Rstar_lt
  obtain ⟨D₁, hD₁, i₁, α, hα, hi₁, e₁⟩ := dualCone_subset_normalCone hn hR0 hR1 P u₁ hu₁
  obtain ⟨D₂, hD₂, i₂, β, hβ, hi₂, e₂⟩ := dualCone_subset_normalCone hn hR0 hR1 P u₂ hu₂
  set hi := lam n (Rstar n) ^ 2 * g0 n (Rstar n) with hhi
  set lo := lam n (Rstar n) ^ 2 * gmin n (Rstar n) with hlo
  have hl := lam_pos hn hR0 hR1
  have hg0 := g0_pos (n := n) hR0 hR1
  have hlohi : 2 * lo = hi := by rw [hlo, hhi, ← two_gmin_Rstar hn]; ring
  have hhipos : 0 < hi := by positivity
  set G : ℤ → ℤ → ℝ := fun a b => dot (P.normal a) (P.normal b) with hG
  have Gle : ∀ a b, G a b ≤ hi := fun a b => normal_dot_normal_le P a b
  have Gge : ∀ a b, lo ≤ G a b := fun a b => normal_dot_normal_ge hn P a b
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ k, α k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ k, β k := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact Finset.sum_nonneg (fun k _ => hα k)
  have hB0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg (fun k _ => hβ k)
  have e11 : D₁ ^ 2 = ∑ k, ∑ l, α k * α l * G (i₁ k) (i₁ l) := by
    rw [← dot_sum_sum3, ← e₁, dot_smul_left, dot_smul_right, h₁]; ring
  have e22 : D₂ ^ 2 = ∑ k, ∑ l, β k * β l * G (i₂ k) (i₂ l) := by
    rw [← dot_sum_sum3, ← e₂, dot_smul_left, dot_smul_right, h₂]; ring
  have e12 : D₁ * D₂ / 2 = ∑ k, ∑ l, α k * β l * G (i₁ k) (i₂ l) := by
    rw [← dot_sum_sum3, ← e₁, ← e₂, dot_smul_left, dot_smul_right, h]; ring
  have z11 : ∑ k, ∑ l, α k * α l * (hi - G (i₁ k) (i₁ l)) = hi * A ^ 2 - D₁ ^ 2 := by
    rw [e11]; simp only [mul_sub, Finset.sum_sub_distrib]; rw [double_sum_const3, ← hA]; ring
  have z22 : ∑ k, ∑ l, β k * β l * (hi - G (i₂ k) (i₂ l)) = hi * B ^ 2 - D₂ ^ 2 := by
    rw [e22]; simp only [mul_sub, Finset.sum_sub_distrib]; rw [double_sum_const3, ← hB]; ring
  have z12 : ∑ k, ∑ l, α k * β l * (G (i₁ k) (i₂ l) - lo) = D₁ * D₂ / 2 - lo * (A * B) := by
    rw [e12]; simp only [mul_sub, Finset.sum_sub_distrib]; rw [double_sum_const3, ← hA, ← hB]
  have t11 : ∀ k l, 0 ≤ α k * α l * (hi - G (i₁ k) (i₁ l)) := fun k l =>
    mul_nonneg (mul_nonneg (hα k) (hα l)) (by linarith [Gle (i₁ k) (i₁ l)])
  have t22 : ∀ k l, 0 ≤ β k * β l * (hi - G (i₂ k) (i₂ l)) := fun k l =>
    mul_nonneg (mul_nonneg (hβ k) (hβ l)) (by linarith [Gle (i₂ k) (i₂ l)])
  have t12 : ∀ k l, 0 ≤ α k * β l * (G (i₁ k) (i₂ l) - lo) := fun k l =>
    mul_nonneg (mul_nonneg (hα k) (hβ l)) (by linarith [Gge (i₁ k) (i₂ l)])
  have i11 : D₁ ^ 2 ≤ hi * A ^ 2 := by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => t11 k l))
    linarith
  have i22 : D₂ ^ 2 ≤ hi * B ^ 2 := by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => t22 k l))
    linarith
  have i12 : hi * (A * B) ≤ D₁ * D₂ := by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => t12 k l))
    have e : hi * (A * B) = 2 * (lo * (A * B)) := by rw [← hlohi]; ring
    linarith
  have hsq : (hi * (A * B)) ^ 2 ≤ (D₁ * D₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) i12 2
  obtain ⟨q11, q22⟩ := eq_of_mul_le (by positivity : 0 < D₁ ^ 2) (by positivity : 0 < D₂ ^ 2)
    i11 i22 (by
      have e1 : hi * A ^ 2 * (hi * B ^ 2) = (hi * (A * B)) ^ 2 := by ring
      have e2 : D₁ ^ 2 * D₂ ^ 2 = (D₁ * D₂) ^ 2 := by ring
      rw [e1, e2]; exact hsq)
  have hApos : 0 < A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at q11; have := pow_pos hD₁ 2; rw [q11] at this; norm_num at this
  have hBpos : 0 < B := by
    rcases hB0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at q22; have := pow_pos hD₂ 2; rw [q22] at this; norm_num at this
  have offα : ∀ k l, k ≠ l → α k * α l = 0 := by
    intro k l hkl
    have hz := double_sum_eq_zero3 t11 (by rw [z11]; linarith) k l
    have hlt : 0 < hi - G (i₁ k) (i₁ l) := by
      have := normal_dot_normal_lt hn hR0 hR1 P (i₁ k) (i₁ l) (hi₁ k l hkl)
      simp only [hG]; linarith
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · linarith
  have offβ : ∀ k l, k ≠ l → β k * β l = 0 := by
    intro k l hkl
    have hz := double_sum_eq_zero3 t22 (by rw [z22]; linarith) k l
    have hlt : 0 < hi - G (i₂ k) (i₂ l) := by
      have := normal_dot_normal_lt hn hR0 hR1 P (i₂ k) (i₂ l) (hi₂ k l hkl)
      simp only [hG]; linarith
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · linarith
  obtain ⟨k, hk, hzk, hsk⟩ := single_support3 α (by rw [← hA]; exact hApos) offα
  obtain ⟨m, hm, hzm, hsm⟩ := single_support3 β (by rw [← hB]; exact hBpos) offβ
  have hn1 : D₁ • u₁ = α k • P.normal (i₁ k) := by
    rw [e₁]
    exact Finset.sum_eq_single k (fun l _ hl => by rw [hzk l hl, zero_smul])
      (fun h => absurd (Finset.mem_univ k) h)
  have hn2 : D₂ • u₂ = β m • P.normal (i₂ m) := by
    rw [e₂]
    exact Finset.sum_eq_single m (fun l _ hl => by rw [hzm l hl, zero_smul])
      (fun h => absurd (Finset.mem_univ m) h)
  have ek : nrm n (Rstar n) • u₁ = P.normal (i₁ k) :=
    unit_of_single hn hR0 hR1 hD₁ hk (by rw [q11, hA, hsk]) hn1
  have em : nrm n (Rstar n) • u₂ = P.normal (i₂ m) :=
    unit_of_single hn hR0 hR1 hD₂ hm (by rw [q22, hB, hsm]) hn2
  refine ⟨i₁ k, i₂ m, ek, em, ?_⟩
  have hsq' := nrm_sq (n := n) hR0 hR1
  have hdot : dot (P.normal (i₁ k)) (P.normal (i₂ m)) = lo := by
    have e : dot (P.normal (i₁ k)) (P.normal (i₂ m)) = nrm n (Rstar n) ^ 2 * (1 / 2) := by
      rw [← ek, ← em, dot_smul_left, dot_smul_right, h]; ring
    rw [e, hsq']; linarith
  rw [P.normal_dot_normal, hlo] at hdot
  have hl2 : 0 < lam n (Rstar n) ^ 2 := by positivity
  have h3 := mul_left_cancel₀ hl2.ne' hdot
  unfold gmin at h3
  have hc := (trig_pos hR0 hR1).2
  have hc2 : 0 < cos (Rstar n) ^ 2 := by positivity
  exact mul_left_cancel₀ hc2.ne' (by linarith)

/-- **Equality case of the dual-cone inequality at `R = R*`** (normalized labels). Two unit
vectors of the dual cone at angle `60°` are a most-opposite pair `e_k, e_{k+⌊n/2⌋}` of unit edge
normals, in one of the two orders. -/
theorem cone_equality {n : ℕ} (hn : 3 ≤ n) (P : RegularNGon n (Rstar n)) (u₁ u₂ : Vec3)
    (hu₁ : u₁ ∈ P.dualCone) (hu₂ : u₂ ∈ P.dualCone)
    (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) (h : dot u₁ u₂ = 1 / 2) :
    ∃ k : ℤ, (nrm n (Rstar n) • u₁ = P.normal k ∧
        nrm n (Rstar n) • u₂ = P.normal (k + (n / 2 : ℕ))) ∨
      (nrm n (Rstar n) • u₂ = P.normal k ∧ nrm n (Rstar n) • u₁ = P.normal (k + (n / 2 : ℕ))) := by
  obtain ⟨a, b, ha, hb, hcos⟩ := cone_equality_raw hn P u₁ u₂ hu₁ hu₂ h₁ h₂ h
  obtain ⟨q, hq | hq⟩ := eq_of_cos_two_mul_eq n (by omega) (b - a) hcos
  · refine ⟨a, Or.inl ⟨ha, ?_⟩⟩
    rw [hb, show b = a + (n / 2 : ℕ) + n * q by linarith, P.normal_add_mul (by omega)]
  · refine ⟨b, Or.inr ⟨hb, ?_⟩⟩
    rw [ha, show a = b + (n / 2 : ℕ) + n * (-q) by linarith, P.normal_add_mul (by omega)]

end

end NGonN3
