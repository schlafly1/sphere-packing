/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.LocalModel
import Mathlib.Analysis.Calculus.MeanValue

/-! # Four squares, exact optimality: Rodrigues Taylor bounds and quadratic/cubic forms

Elementary 4th-order Taylor bounds for the Rodrigues map `rodMat w` and contact function
`-(rodMat wj * n) · (rodMat wi * P)`, plus general rounded-`LDLᵀ` quadratic-form and slice-norm
cubic-form lemmas used by `FourSqExact.Center`.

All proofs use standard axioms only (`[propext, Classical.choice, Quot.sound]`). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Matrix

/-! ### Elementary `sin` / `cos` Taylor inequalities on `[0, ∞)` -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact hpos x (le_of_lt hx))
  intro x hx
  have := hm (Set.mem_Ici.2 le_rfl) hx hx
  linarith

lemma sin_le_self_nonneg {t : ℝ} (ht : 0 ≤ t) : sin t ≤ t := by
  have h := nonneg_of_deriv_nonneg (f := fun x => x - sin x) (f' := fun x => 1 - cos x)
    (by simp) (fun x => (hasDerivAt_id' x).sub (hasDerivAt_sin x))
    (fun x _ => by linarith [cos_le_one x]) t ht
  linarith

lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ cos t := by
  have h := nonneg_of_deriv_nonneg (f := fun x => cos x - (1 - x ^ 2 / 2)) (f' := fun x => x - sin x)
    (by simp)
    (fun x => by
      have h1 := (hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [sin_le_self_nonneg hx]) t ht
  linarith

lemma taylor3_le_sin {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ sin t := by
  have h := nonneg_of_deriv_nonneg (f := fun x => sin x - (x - x ^ 3 / 6))
    (f' := fun x => cos x - (1 - x ^ 2 / 2))
    (by simp)
    (fun x => by
      have h1 := (hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6))
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [one_sub_sq_div_two_le_cos hx]) t ht
  linarith

lemma cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) : cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x)
    (f' := fun x => sin x - (x - x ^ 3 / 6))
    (by simp)
    (fun x => by
      have h1 := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (hasDerivAt_cos x)
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [taylor3_le_sin hx]) t ht
  linarith

lemma sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) : sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - sin x)
    (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x)
    (by simp)
    (fun x => by
      have h1 := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (hasDerivAt_sin x)
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [cos_le_taylor4 hx]) t ht
  linarith

/-! ### Euclidean norm on `Vec3` and `hat` norm bounds -/

/-- Euclidean 2-norm `‖v‖₂ = √(v · v)` on `Vec3`. -/
noncomputable def vnorm (v : Vec3) : ℝ := √(dot v v)

lemma vnorm_nonneg (v : Vec3) : 0 ≤ vnorm v := sqrt_nonneg _

lemma vnorm_sq (v : Vec3) : vnorm v ^ 2 = dot v v := sq_sqrt (dot_nonneg v)

lemma abs_dot_le_vnorm (u v : Vec3) : |dot u v| ≤ vnorm u * vnorm v := by
  have hsq : dot u v ^ 2 ≤ dot u u * dot v v := by
    have h := gram_cross u v
    have hnn := dot_nonneg (cross u v)
    nlinarith
  unfold vnorm
  rw [← sqrt_sq_eq_abs, ← sqrt_mul (dot_nonneg u)]
  exact sqrt_le_sqrt hsq

lemma vnorm_add_le (u v : Vec3) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  have hdot : dot (u + v) (u + v) = dot u u + 2 * dot u v + dot v v := by
    simp [dot, Pi.add_apply]; ring
  have hcs : dot u v ≤ vnorm u * vnorm v := (le_abs_self _).trans (abs_dot_le_vnorm u v)
  have hsq : dot (u + v) (u + v) ≤ (vnorm u + vnorm v) ^ 2 := by
    rw [hdot]; nlinarith [vnorm_sq u, vnorm_sq v]
  rw [vnorm, ← sqrt_sq (add_nonneg (vnorm_nonneg u) (vnorm_nonneg v))]
  exact sqrt_le_sqrt hsq

lemma vnorm_smul (c : ℝ) (v : Vec3) : vnorm (c • v) = |c| * vnorm v := by
  unfold vnorm
  have : dot (c • v) (c • v) = c ^ 2 * dot v v := by simp [dot, Pi.smul_apply]; ring
  rw [this, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

lemma vnorm_orth_mulVec {M : M3} (hM : Orth M) (v : Vec3) : vnorm (M.mulVec v) = vnorm v := by
  unfold vnorm; rw [dot_mulVec hM]

lemma vnorm_hat_mulVec_le (w v : Vec3) : vnorm ((hat w).mulVec v) ≤ vnorm w * vnorm v := by
  rw [hat_mulVec]
  unfold vnorm
  rw [← sqrt_mul (dot_nonneg w)]
  apply sqrt_le_sqrt
  have h := gram_cross w v
  nlinarith [sq_nonneg (dot w v)]

lemma vnorm_hat_sq_mulVec_le (w v : Vec3) :
    vnorm ((hat w * hat w).mulVec v) ≤ vnorm w ^ 2 * vnorm v := by
  rw [← Matrix.mulVec_mulVec]
  calc vnorm ((hat w).mulVec ((hat w).mulVec v))
      ≤ vnorm w * vnorm ((hat w).mulVec v) := vnorm_hat_mulVec_le w _
    _ ≤ vnorm w * (vnorm w * vnorm v) := mul_le_mul_of_nonneg_left (vnorm_hat_mulVec_le w v) (vnorm_nonneg w)
    _ = vnorm w ^ 2 * vnorm v := by ring

lemma vnorm_hat_cube_mulVec_le (w v : Vec3) :
    vnorm ((hat w * hat w * hat w).mulVec v) ≤ vnorm w ^ 3 * vnorm v := by
  rw [hat_cube, Matrix.smul_mulVec, vnorm_smul, abs_neg, abs_of_nonneg (dot_nonneg w), ← vnorm_sq]
  calc vnorm w ^ 2 * vnorm ((hat w).mulVec v)
      ≤ vnorm w ^ 2 * (vnorm w * vnorm v) := mul_le_mul_of_nonneg_left (vnorm_hat_mulVec_le w v) (sq_nonneg _)
    _ = vnorm w ^ 3 * vnorm v := by ring

/-! ### Rodrigues polynomial approximations and remainders -/

/-- Degree-2 Taylor polynomial `I + [w]× + (1/2)[w]×²` of `rodMat w`. -/
noncomputable def rodP2 (w : Vec3) : M3 := 1 + hat w + (1 / 2 : ℝ) • (hat w * hat w)

/-- Degree-3 Taylor polynomial `I + [w]× + (1/2)[w]×² + (1/6)[w]×³` of `rodMat w`. -/
noncomputable def rodP3 (w : Vec3) : M3 :=
  1 + hat w + (1 / 2 : ℝ) • (hat w * hat w) + (1 / 6 : ℝ) • (hat w * hat w * hat w)

/-- First-order remainder `‖(rodMat w − I) v‖ ≤ (‖w‖ + ‖w‖²/2) ‖v‖`. -/
lemma vnorm_rodMat_sub_one_le (w v : Vec3) :
    vnorm ((rodMat w - 1).mulVec v) ≤ (vnorm w + vnorm w ^ 2 / 2) * vnorm v := by
  set θ := vnorm w
  have hθ0 : 0 ≤ θ := vnorm_nonneg w
  have hvv : 0 ≤ vnorm v := vnorm_nonneg v
  by_cases h0 : θ = 0
  · have hrm : rodMat w = 1 := by unfold rodMat; simp [show √(dot w w) = 0 from h0]
    rw [hrm, sub_self, Matrix.zero_mulVec]
    have : vnorm (0 : Vec3) = 0 := by simp [vnorm, dot]
    rw [this]; exact mul_nonneg (by positivity) hvv
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
    have hrm : rodMat w - 1 = (sin θ / θ) • hat w + ((1 - cos θ) / θ ^ 2) • (hat w * hat w) := by
      unfold rodMat; simp only [show √(dot w w) = θ from rfl, h0, ↓reduceIte]; abel
    rw [hrm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    have hs1 : |sin θ / θ| ≤ 1 := by
      rw [abs_div, abs_of_pos hθpos, div_le_one hθpos]
      exact abs_sin_le_abs.trans_eq (abs_of_pos hθpos)
    have hc1 : |(1 - cos θ) / θ ^ 2| ≤ 1 / 2 := by
      have hnn : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
      rw [abs_of_nonneg (div_nonneg hnn (sq_nonneg θ)), div_le_iff₀ (sq_pos_of_pos hθpos)]
      linarith [one_sub_sq_div_two_le_cos hθ0]
    have ht1 : |sin θ / θ| * vnorm ((hat w).mulVec v) ≤ 1 * (θ * vnorm v) :=
      mul_le_mul hs1 (vnorm_hat_mulVec_le w v) (vnorm_nonneg _) (by norm_num)
    have ht2 : |(1 - cos θ) / θ ^ 2| * vnorm ((hat w * hat w).mulVec v) ≤ (1 / 2) * (θ ^ 2 * vnorm v) :=
      mul_le_mul hc1 (vnorm_hat_sq_mulVec_le w v) (vnorm_nonneg _) (by norm_num)
    have hadd := vnorm_add_le ((sin θ / θ) • (hat w).mulVec v)
      (((1 - cos θ) / θ ^ 2) • (hat w * hat w).mulVec v)
    rw [vnorm_smul, vnorm_smul] at hadd
    linarith

/-- Degree-2 remainder `‖(rodMat w − rodP2 w) v‖ ≤ (‖w‖³/6 + ‖w‖⁴/24) ‖v‖`. -/
lemma vnorm_rodMat_sub_rodP2_le (w v : Vec3) :
    vnorm ((rodMat w - rodP2 w).mulVec v) ≤ (vnorm w ^ 3 / 6 + vnorm w ^ 4 / 24) * vnorm v := by
  set θ := vnorm w
  have hθ0 : 0 ≤ θ := vnorm_nonneg w
  have hvv : 0 ≤ vnorm v := vnorm_nonneg v
  by_cases h0 : θ = 0
  · have hw0 : w = 0 := by
      have : dot w w = 0 := by have := vnorm_sq w; rw [show vnorm w = 0 from h0] at this; linarith
      exact (dot_eq_zero_iff w).1 this
    subst hw0
    have hrm : rodMat 0 = 1 := rodMat_zero
    have hp2 : rodP2 0 = 1 := by
      have hh : hat 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hat]
      simp [rodP2, hh]
    rw [hrm, hp2, sub_self, Matrix.zero_mulVec]
    have : vnorm (0 : Vec3) = 0 := by simp [vnorm, dot]
    rw [this]; exact mul_nonneg (by positivity) hvv
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
    have hdiff : rodMat w - rodP2 w =
        (sin θ / θ - 1) • hat w + ((1 - cos θ) / θ ^ 2 - 1 / 2) • (hat w * hat w) := by
      unfold rodMat rodP2
      simp only [show √(dot w w) = θ from rfl, h0, ↓reduceIte, sub_smul, one_smul]
      abel
    rw [hdiff, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    have hs : |sin θ / θ - 1| ≤ θ ^ 2 / 6 := by
      have h1 : sin θ / θ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hθpos]; exact sin_le_self_nonneg hθ0
      have h2 : -(θ ^ 2 / 6) ≤ sin θ / θ - 1 := by
        have h3 := taylor3_le_sin hθ0
        have : 1 - θ ^ 2 / 6 ≤ sin θ / θ := (le_div_iff₀ hθpos).2 (by nlinarith)
        linarith
      rw [abs_of_nonpos h1]; linarith
    have hc : |(1 - cos θ) / θ ^ 2 - 1 / 2| ≤ θ ^ 2 / 24 := by
      have h1 : (1 - cos θ) / θ ^ 2 - 1 / 2 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ (sq_pos_of_pos hθpos)]
        linarith [one_sub_sq_div_two_le_cos hθ0]
      have h2 : -(θ ^ 2 / 24) ≤ (1 - cos θ) / θ ^ 2 - 1 / 2 := by
        have h3 := cos_le_taylor4 hθ0
        have : 1 / 2 - θ ^ 2 / 24 ≤ (1 - cos θ) / θ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hθpos)]; nlinarith
        linarith
      rw [abs_of_nonpos h1]; linarith
    have ht1 : |sin θ / θ - 1| * vnorm ((hat w).mulVec v) ≤ (θ ^ 2 / 6) * (θ * vnorm v) :=
      mul_le_mul hs (vnorm_hat_mulVec_le w v) (vnorm_nonneg _) (by positivity)
    have ht2 : |(1 - cos θ) / θ ^ 2 - 1 / 2| * vnorm ((hat w * hat w).mulVec v) ≤
        (θ ^ 2 / 24) * (θ ^ 2 * vnorm v) :=
      mul_le_mul hc (vnorm_hat_sq_mulVec_le w v) (vnorm_nonneg _) (by positivity)
    have hadd := vnorm_add_le ((sin θ / θ - 1) • (hat w).mulVec v)
      (((1 - cos θ) / θ ^ 2 - 1 / 2) • (hat w * hat w).mulVec v)
    rw [vnorm_smul, vnorm_smul] at hadd
    linarith

/-- Degree-3 remainder `‖(rodMat w − rodP3 w) v‖ ≤ (‖w‖⁴/24 + ‖w‖⁵/120) ‖v‖`. -/
lemma vnorm_rodMat_sub_rodP3_le (w v : Vec3) :
    vnorm ((rodMat w - rodP3 w).mulVec v) ≤ (vnorm w ^ 4 / 24 + vnorm w ^ 5 / 120) * vnorm v := by
  set θ := vnorm w
  have hθ0 : 0 ≤ θ := vnorm_nonneg w
  have hvv : 0 ≤ vnorm v := vnorm_nonneg v
  by_cases h0 : θ = 0
  · have hw0 : w = 0 := by
      have : dot w w = 0 := by have := vnorm_sq w; rw [show vnorm w = 0 from h0] at this; linarith
      exact (dot_eq_zero_iff w).1 this
    subst hw0
    have hrm : rodMat 0 = 1 := rodMat_zero
    have hp3 : rodP3 0 = 1 := by
      have hh : hat 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hat]
      simp [rodP3, hh]
    rw [hrm, hp3, sub_self, Matrix.zero_mulVec]
    have : vnorm (0 : Vec3) = 0 := by simp [vnorm, dot]
    rw [this]; exact mul_nonneg (by positivity) hvv
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
    have hcube : (1 / 6 : ℝ) • (hat w * hat w * hat w) = (-(θ ^ 2 / 6)) • hat w := by
      rw [hat_cube, smul_smul, ← vnorm_sq, show vnorm w = θ from rfl]; ring_nf
    have hdiff : rodMat w - rodP3 w =
        (sin θ / θ - 1 + θ ^ 2 / 6) • hat w + ((1 - cos θ) / θ ^ 2 - 1 / 2) • (hat w * hat w) := by
      unfold rodMat rodP3
      rw [hcube]
      simp only [show √(dot w w) = θ from rfl, h0, ↓reduceIte, add_smul, sub_smul, one_smul, neg_smul]
      abel
    rw [hdiff, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    have hs : |sin θ / θ - 1 + θ ^ 2 / 6| ≤ θ ^ 4 / 120 := by
      have h1 : 0 ≤ sin θ / θ - 1 + θ ^ 2 / 6 := by
        have h3 := taylor3_le_sin hθ0
        have : 1 - θ ^ 2 / 6 ≤ sin θ / θ := (le_div_iff₀ hθpos).2 (by nlinarith)
        linarith
      have h2 : sin θ / θ - 1 + θ ^ 2 / 6 ≤ θ ^ 4 / 120 := by
        have h5 := sin_le_taylor5 hθ0
        have : sin θ / θ ≤ 1 - θ ^ 2 / 6 + θ ^ 4 / 120 := (div_le_iff₀ hθpos).2 (by nlinarith)
        linarith
      rw [abs_of_nonneg h1]; exact h2
    have hc : |(1 - cos θ) / θ ^ 2 - 1 / 2| ≤ θ ^ 2 / 24 := by
      have h1 : (1 - cos θ) / θ ^ 2 - 1 / 2 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ (sq_pos_of_pos hθpos)]
        linarith [one_sub_sq_div_two_le_cos hθ0]
      have h2 : -(θ ^ 2 / 24) ≤ (1 - cos θ) / θ ^ 2 - 1 / 2 := by
        have h3 := cos_le_taylor4 hθ0
        have : 1 / 2 - θ ^ 2 / 24 ≤ (1 - cos θ) / θ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hθpos)]; nlinarith
        linarith
      rw [abs_of_nonpos h1]; linarith
    have ht1 : |sin θ / θ - 1 + θ ^ 2 / 6| * vnorm ((hat w).mulVec v) ≤ (θ ^ 4 / 120) * (θ * vnorm v) :=
      mul_le_mul hs (vnorm_hat_mulVec_le w v) (vnorm_nonneg _) (by positivity)
    have ht2 : |(1 - cos θ) / θ ^ 2 - 1 / 2| * vnorm ((hat w * hat w).mulVec v) ≤
        (θ ^ 2 / 24) * (θ ^ 2 * vnorm v) :=
      mul_le_mul hc (vnorm_hat_sq_mulVec_le w v) (vnorm_nonneg _) (by positivity)
    have hadd := vnorm_add_le ((sin θ / θ - 1 + θ ^ 2 / 6) • (hat w).mulVec v)
      (((1 - cos θ) / θ ^ 2 - 1 / 2) • (hat w * hat w).mulVec v)
    rw [vnorm_smul, vnorm_smul] at hadd
    linarith

lemma vnorm_rodP2_le (w v : Vec3) :
    vnorm ((rodP2 w).mulVec v) ≤ (1 + vnorm w + vnorm w ^ 2 / 2) * vnorm v := by
  unfold rodP2
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have h1 := vnorm_add_le (v + (hat w).mulVec v) ((1 / 2 : ℝ) • (hat w * hat w).mulVec v)
  have h2 := vnorm_add_le v ((hat w).mulVec v)
  rw [vnorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  have h3 := vnorm_hat_mulVec_le w v
  have h4 := vnorm_hat_sq_mulVec_le w v
  linarith

lemma vnorm_rodP3_le (w v : Vec3) :
    vnorm ((rodP3 w).mulVec v) ≤ (1 + vnorm w + vnorm w ^ 2 / 2 + vnorm w ^ 3 / 6) * vnorm v := by
  have hp : rodP3 w = rodP2 w + (1 / 6 : ℝ) • (hat w * hat w * hat w) := rfl
  rw [hp, Matrix.add_mulVec, Matrix.smul_mulVec]
  have h1 := vnorm_add_le ((rodP2 w).mulVec v) ((1 / 6 : ℝ) • (hat w * hat w * hat w).mulVec v)
  rw [vnorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at h1
  have h2 := vnorm_rodP2_le w v
  have h3 := vnorm_hat_cube_mulVec_le w v
  linarith

/-! ### Contact Taylor expansion and remainder bounds -/

/-- Exact degree-1, degree-2, and degree-3 Taylor terms of `−(rodMat wj * n) · (rodMat wi * P)`. -/
noncomputable def tay1 (wj wi n P : Vec3) : ℝ :=
  -(dot ((hat wj).mulVec n) P + dot n ((hat wi).mulVec P))

noncomputable def tay2 (wj wi n P : Vec3) : ℝ :=
  -((1 / 2) * dot ((hat wj * hat wj).mulVec n) P +
    dot ((hat wj).mulVec n) ((hat wi).mulVec P) +
    (1 / 2) * dot n ((hat wi * hat wi).mulVec P))

noncomputable def tay3 (wj wi n P : Vec3) : ℝ :=
  -((1 / 6) * dot ((hat wj * hat wj * hat wj).mulVec n) P +
    (1 / 2) * dot ((hat wj * hat wj).mulVec n) ((hat wi).mulVec P) +
    (1 / 2) * dot ((hat wj).mulVec n) ((hat wi * hat wi).mulVec P) +
    (1 / 6) * dot n ((hat wi * hat wi * hat wi).mulVec P))

private lemma dot_add_left (a b c : Vec3) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, Pi.add_apply]; ring
private lemma dot_add_right (a b c : Vec3) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, Pi.add_apply]; ring
private lemma dot_sub_left (a b c : Vec3) : dot (a - b) c = dot a c - dot b c := by
  simp [dot, Pi.sub_apply]; ring
private lemma dot_sub_right (a b c : Vec3) : dot a (b - c) = dot a b - dot a c := by
  simp [dot, Pi.sub_apply]; ring
private lemma dot_smul_l (s : ℝ) (a b : Vec3) : dot (s • a) b = s * dot a b := by
  simp [dot, Pi.smul_apply]; ring
private lemma dot_smul_r (s : ℝ) (a b : Vec3) : dot a (s • b) = s * dot a b := by
  simp [dot, Pi.smul_apply]; ring

/-- Wedge perturbation bound: `|(rodMat wj * n)·(rodMat wi * P) − n·P| ≤ (θj + θi + (θj² + θi²)/2) ‖n‖ ‖P‖`. -/
lemma abs_rot_dot_sub_le (wj wi n P : Vec3) :
    |dot ((rodMat wj).mulVec n) ((rodMat wi).mulVec P) - dot n P| ≤
      (vnorm wj + vnorm wi + (vnorm wj ^ 2 + vnorm wi ^ 2) / 2) * (vnorm n * vnorm P) := by
  have hsplit : dot ((rodMat wj).mulVec n) ((rodMat wi).mulVec P) - dot n P =
      dot ((rodMat wj - 1).mulVec n) ((rodMat wi).mulVec P) + dot n ((rodMat wi - 1).mulVec P) := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
      dot_sub_left, dot_sub_right]; ring
  rw [hsplit]
  have h1 : |dot ((rodMat wj - 1).mulVec n) ((rodMat wi).mulVec P)| ≤
      (vnorm wj + vnorm wj ^ 2 / 2) * (vnorm n * vnorm P) := by
    calc _ ≤ vnorm ((rodMat wj - 1).mulVec n) * vnorm ((rodMat wi).mulVec P) := abs_dot_le_vnorm _ _
      _ = vnorm ((rodMat wj - 1).mulVec n) * vnorm P := by rw [vnorm_orth_mulVec (rodMat_so3 wi).1]
      _ ≤ ((vnorm wj + vnorm wj ^ 2 / 2) * vnorm n) * vnorm P :=
          mul_le_mul_of_nonneg_right (vnorm_rodMat_sub_one_le wj n) (vnorm_nonneg P)
      _ = _ := by ring
  have h2 : |dot n ((rodMat wi - 1).mulVec P)| ≤
      (vnorm wi + vnorm wi ^ 2 / 2) * (vnorm n * vnorm P) := by
    calc _ ≤ vnorm n * vnorm ((rodMat wi - 1).mulVec P) := abs_dot_le_vnorm _ _
      _ ≤ vnorm n * ((vnorm wi + vnorm wi ^ 2 / 2) * vnorm P) :=
          mul_le_mul_of_nonneg_left (vnorm_rodMat_sub_one_le wi P) (vnorm_nonneg n)
      _ = _ := by ring
  calc _ ≤ |dot ((rodMat wj - 1).mulVec n) ((rodMat wi).mulVec P)| +
            |dot n ((rodMat wi - 1).mulVec P)| := abs_add_le _ _
    _ ≤ _ := by linarith

private lemma poly2_bound {tj ti : ℝ} (htj : 0 ≤ tj) (hti : 0 ≤ ti) (hsum : tj + ti ≤ 1 / 2) :
    (tj ^ 3 / 6 + tj ^ 4 / 24) + (1 + tj + tj ^ 2 / 2) * (ti ^ 3 / 6 + ti ^ 4 / 24) +
      tj ^ 2 * ti / 2 + tj * ti ^ 2 / 2 + tj ^ 2 * ti ^ 2 / 4 ≤
      ((tj + ti) ^ 3 / 6) * (1 + (3 / 5 : ℝ) * (tj + ti)) := by
  have hti_half : ti ≤ 1 / 2 := by linarith
  have hdiff : ((tj + ti) ^ 3 / 6) * (1 + (3 / 5 : ℝ) * (tj + ti)) -
      ((tj ^ 3 / 6 + tj ^ 4 / 24) + (1 + tj + tj ^ 2 / 2) * (ti ^ 3 / 6 + ti ^ 4 / 24) +
        tj ^ 2 * ti / 2 + tj * ti ^ 2 / 2 + tj ^ 2 * ti ^ 2 / 4) =
      (7 / 120) * tj ^ 4 + (7 / 120) * ti ^ 4 + (7 / 30) * tj * ti ^ 3 + (2 / 5) * tj ^ 3 * ti +
      (7 / 20) * tj ^ 2 * ti ^ 2 - (1 / 24) * tj * ti ^ 4 - (1 / 12) * tj ^ 2 * ti ^ 3 -
      (1 / 48) * tj ^ 2 * ti ^ 4 := by ring
  have h1 : (1 / 24 : ℝ) * tj * ti ^ 4 ≤ (1 / 48) * tj * ti ^ 3 := by
    have := mul_le_mul_of_nonneg_left hti_half (mul_nonneg htj (pow_nonneg hti 3)); linarith
  have h2 : (1 / 12 : ℝ) * tj ^ 2 * ti ^ 3 ≤ (1 / 24) * tj ^ 2 * ti ^ 2 := by
    have := mul_le_mul_of_nonneg_left hti_half (mul_nonneg (sq_nonneg tj) (sq_nonneg ti)); linarith
  have h3 : (1 / 48 : ℝ) * tj ^ 2 * ti ^ 4 ≤ (1 / 96) * tj ^ 2 * ti ^ 3 := by
    have := mul_le_mul_of_nonneg_left hti_half (mul_nonneg (sq_nonneg tj) (pow_nonneg hti 3)); linarith
  have h4 : (1 / 96 : ℝ) * tj ^ 2 * ti ^ 3 ≤ (1 / 192) * tj ^ 2 * ti ^ 2 := by
    have := mul_le_mul_of_nonneg_left hti_half (mul_nonneg (sq_nonneg tj) (sq_nonneg ti)); linarith
  have p1 : 0 ≤ tj ^ 4 := pow_nonneg htj 4
  have p2 : 0 ≤ ti ^ 4 := pow_nonneg hti 4
  have p3 : 0 ≤ tj * ti ^ 3 := mul_nonneg htj (pow_nonneg hti 3)
  have p4 : 0 ≤ tj ^ 3 * ti := mul_nonneg (pow_nonneg htj 3) hti
  have p5 : 0 ≤ tj ^ 2 * ti ^ 2 := mul_nonneg (sq_nonneg tj) (sq_nonneg ti)
  linarith

private lemma poly3_bound {tj ti : ℝ} (htj : 0 ≤ tj) (hti : 0 ≤ ti) (hsum : tj + ti ≤ 1 / 2) :
    (tj ^ 4 / 24 + tj ^ 5 / 120) +
      (1 + tj + tj ^ 2 / 2 + tj ^ 3 / 6) * (ti ^ 4 / 24 + ti ^ 5 / 120) +
      tj ^ 2 * ti ^ 2 / 4 + tj ^ 3 * ti / 6 + tj * ti ^ 3 / 6 +
      tj ^ 3 * ti ^ 2 / 12 + tj ^ 2 * ti ^ 3 / 12 + tj ^ 3 * ti ^ 3 / 36 ≤
      ((tj + ti) ^ 4 / 24) * (1 + (11 / 10 : ℝ) * (tj + ti)) := by
  set s := tj + ti
  have hs0 : 0 ≤ s := add_nonneg htj hti
  have hti_le : ti ≤ s := by linarith
  have hdeg4 : tj ^ 4 / 24 + ti ^ 4 / 24 + tj ^ 2 * ti ^ 2 / 4 + tj ^ 3 * ti / 6 + tj * ti ^ 3 / 6 = s ^ 4 / 24 := by
    simp only [s]; ring
  have hdeg5_a : tj ^ 5 / 120 + ti ^ 5 / 120 + tj * ti ^ 4 / 24 + tj ^ 3 * ti ^ 2 / 12 + tj ^ 2 * ti ^ 3 / 12 ≤
      (1 / 30 : ℝ) * s ^ 5 := by
    have hdiff : (1 / 30 : ℝ) * s ^ 5 -
        (tj ^ 5 / 120 + ti ^ 5 / 120 + tj * ti ^ 4 / 24 + tj ^ 3 * ti ^ 2 / 12 + tj ^ 2 * ti ^ 3 / 12) =
        (1 / 40) * tj ^ 5 + (1 / 40) * ti ^ 5 + (1 / 6) * tj ^ 4 * ti + (1 / 8) * tj * ti ^ 4 +
        (1 / 4) * tj ^ 3 * ti ^ 2 + (1 / 4) * tj ^ 2 * ti ^ 3 := by
      simp only [s]; ring
    have q1 : 0 ≤ tj ^ 5 := pow_nonneg htj 5
    have q2 : 0 ≤ ti ^ 5 := pow_nonneg hti 5
    have q3 : 0 ≤ tj ^ 4 * ti := mul_nonneg (pow_nonneg htj 4) hti
    have q4 : 0 ≤ tj * ti ^ 4 := mul_nonneg htj (pow_nonneg hti 4)
    have q5 : 0 ≤ tj ^ 3 * ti ^ 2 := mul_nonneg (pow_nonneg htj 3) (sq_nonneg ti)
    have q6 : 0 ≤ tj ^ 2 * ti ^ 3 := mul_nonneg (sq_nonneg tj) (pow_nonneg hti 3)
    linarith
  have hdeg6 : (tj * ti ^ 5 / 120 + tj ^ 2 * ti ^ 4 / 48 + tj ^ 2 * ti ^ 5 / 240 +
      tj ^ 3 * ti ^ 4 / 144 + tj ^ 3 * ti ^ 5 / 720 + tj ^ 3 * ti ^ 3 / 36) ≤ (1 / 96 : ℝ) * s ^ 5 := by
    have hs6 : s ^ 6 ≤ (1 / 2) * s ^ 5 := by
      have := mul_le_mul_of_nonneg_left hsum (pow_nonneg hs0 5); linarith
    have hti1 : ti ≤ 1 := by linarith
    have hti2 : ti ^ 2 ≤ 1 := by nlinarith
    have hp4 : tj ^ 2 * ti ^ 5 ≤ tj ^ 2 * ti ^ 4 := by
      have := mul_le_mul_of_nonneg_left hti1 (mul_nonneg (sq_nonneg tj) (pow_nonneg hti 4)); linarith
    have hp5 : tj ^ 3 * ti ^ 4 ≤ tj ^ 3 * ti ^ 3 := by
      have := mul_le_mul_of_nonneg_left hti1 (mul_nonneg (pow_nonneg htj 3) (pow_nonneg hti 3)); linarith
    have hp6 : tj ^ 3 * ti ^ 5 ≤ tj ^ 3 * ti ^ 3 := by
      have := mul_le_mul_of_nonneg_left hti2 (mul_nonneg (pow_nonneg htj 3) (pow_nonneg hti 3)); linarith
    have hamgm : 4 * (tj * ti) ≤ s ^ 2 := by simp only [s]; nlinarith [sq_nonneg (tj - ti)]
    have h33 : tj ^ 3 * ti ^ 3 ≤ s ^ 6 / 64 := by
      have h1 : (4 * (tj * ti)) ^ 3 ≤ (s ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hamgm 3
      have h2 : (4 * (tj * ti)) ^ 3 = 64 * (tj ^ 3 * ti ^ 3) := by ring
      have h3 : (s ^ 2) ^ 3 = s ^ 6 := by ring
      linarith
    have h24 : tj ^ 2 * ti ^ 4 ≤ s ^ 6 / 16 := by
      have h1 : (4 * (tj * ti)) ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hamgm 2
      have h2 : ti ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hti hti_le 2
      have h3 := mul_le_mul h1 h2 (sq_nonneg ti) (by positivity)
      have h4 : (4 * (tj * ti)) ^ 2 * ti ^ 2 = 16 * (tj ^ 2 * ti ^ 4) := by ring
      have h5 : (s ^ 2) ^ 2 * s ^ 2 = s ^ 6 := by ring
      linarith
    have h15 : tj * ti ^ 5 ≤ s ^ 6 / 4 := by
      have h2 : ti ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hti hti_le 4
      have h3 := mul_le_mul hamgm h2 (pow_nonneg hti 4) (by positivity)
      have h4 : 4 * (tj * ti) * ti ^ 4 = 4 * (tj * ti ^ 5) := by ring
      have h5 : s ^ 2 * s ^ 4 = s ^ 6 := by ring
      linarith
    have hs5 : 0 ≤ s ^ 5 := pow_nonneg hs0 5
    linarith
  have hsplit_all : (tj ^ 4 / 24 + tj ^ 5 / 120) +
      (1 + tj + tj ^ 2 / 2 + tj ^ 3 / 6) * (ti ^ 4 / 24 + ti ^ 5 / 120) +
      tj ^ 2 * ti ^ 2 / 4 + tj ^ 3 * ti / 6 + tj * ti ^ 3 / 6 +
      tj ^ 3 * ti ^ 2 / 12 + tj ^ 2 * ti ^ 3 / 12 + tj ^ 3 * ti ^ 3 / 36 =
      (tj ^ 4 / 24 + ti ^ 4 / 24 + tj ^ 2 * ti ^ 2 / 4 + tj ^ 3 * ti / 6 + tj * ti ^ 3 / 6) +
      (tj ^ 5 / 120 + ti ^ 5 / 120 + tj * ti ^ 4 / 24 + tj ^ 3 * ti ^ 2 / 12 + tj ^ 2 * ti ^ 3 / 12) +
      (tj * ti ^ 5 / 120 + tj ^ 2 * ti ^ 4 / 48 + tj ^ 2 * ti ^ 5 / 240 +
        tj ^ 3 * ti ^ 4 / 144 + tj ^ 3 * ti ^ 5 / 720 + tj ^ 3 * ti ^ 3 / 36) := by ring
  have hrhs : (s ^ 4 / 24) * (1 + (11 / 10 : ℝ) * s) = s ^ 4 / 24 + (11 / 240 : ℝ) * s ^ 5 := by ring
  have hs5 : 0 ≤ s ^ 5 := pow_nonneg hs0 5
  rw [hsplit_all, hdeg4, hrhs]
  linarith

/-- Degree-2 Taylor remainder of `−(rodMat wj * n)·(rodMat wi * P)` when `n · P = 0`,
    assuming `‖wj‖ + ‖wi‖ ≤ 1/2`. -/
lemma abs_contact_sub_tay2_le {wj wi n P : Vec3} (h0 : dot n P = 0)
    (hsum : vnorm wj + vnorm wi ≤ 1 / 2) :
    |-dot ((rodMat wj).mulVec n) ((rodMat wi).mulVec P) - (tay1 wj wi n P + tay2 wj wi n P)| ≤
      ((vnorm wj + vnorm wi) ^ 3 / 6) * (1 + (3 / 5 : ℝ) * (vnorm wj + vnorm wi)) * (vnorm n * vnorm P) := by
  set tj := vnorm wj; set ti := vnorm wi; set s := tj + ti
  have htj : 0 ≤ tj := vnorm_nonneg wj; have hti : 0 ≤ ti := vnorm_nonneg wi
  have hvn : 0 ≤ vnorm n := vnorm_nonneg n; have hvP : 0 ≤ vnorm P := vnorm_nonneg P
  have hexp : -dot ((rodMat wj).mulVec n) ((rodMat wi).mulVec P) - (tay1 wj wi n P + tay2 wj wi n P) =
      -(dot ((rodMat wj - rodP2 wj).mulVec n) ((rodMat wi).mulVec P) +
        dot ((rodP2 wj).mulVec n) ((rodMat wi - rodP2 wi).mulVec P) +
        (1 / 2) * dot ((hat wj * hat wj).mulVec n) ((hat wi).mulVec P) +
        (1 / 2) * dot ((hat wj).mulVec n) ((hat wi * hat wi).mulVec P) +
        (1 / 4) * dot ((hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P)) := by
    have hsplit : dot ((rodMat wj).mulVec n) ((rodMat wi).mulVec P) =
        dot ((rodMat wj - rodP2 wj).mulVec n) ((rodMat wi).mulVec P) +
        dot ((rodP2 wj).mulVec n) ((rodMat wi - rodP2 wi).mulVec P) +
        dot ((rodP2 wj).mulVec n) ((rodP2 wi).mulVec P) := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dot_sub_left, dot_sub_right]; ring
    have hp2 : dot ((rodP2 wj).mulVec n) ((rodP2 wi).mulVec P) =
        dot n P - tay1 wj wi n P - tay2 wj wi n P +
        (1 / 2) * dot ((hat wj * hat wj).mulVec n) ((hat wi).mulVec P) +
        (1 / 2) * dot ((hat wj).mulVec n) ((hat wi * hat wi).mulVec P) +
        (1 / 4) * dot ((hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P) := by
      unfold rodP2 tay1 tay2
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dot_add_left, dot_add_right, dot_smul_l, dot_smul_r]
      ring
    rw [hsplit, hp2, h0]; ring
  rw [hexp, abs_neg]
  have b1 : |dot ((rodMat wj - rodP2 wj).mulVec n) ((rodMat wi).mulVec P)| ≤
      (tj ^ 3 / 6 + tj ^ 4 / 24) * (vnorm n * vnorm P) := by
    calc _ ≤ vnorm ((rodMat wj - rodP2 wj).mulVec n) * vnorm ((rodMat wi).mulVec P) := abs_dot_le_vnorm _ _
      _ = vnorm ((rodMat wj - rodP2 wj).mulVec n) * vnorm P := by rw [vnorm_orth_mulVec (rodMat_so3 wi).1]
      _ ≤ ((tj ^ 3 / 6 + tj ^ 4 / 24) * vnorm n) * vnorm P :=
          mul_le_mul_of_nonneg_right (vnorm_rodMat_sub_rodP2_le wj n) hvP
      _ = _ := by ring
  have b2 : |dot ((rodP2 wj).mulVec n) ((rodMat wi - rodP2 wi).mulVec P)| ≤
      (1 + tj + tj ^ 2 / 2) * (ti ^ 3 / 6 + ti ^ 4 / 24) * (vnorm n * vnorm P) := by
    calc _ ≤ vnorm ((rodP2 wj).mulVec n) * vnorm ((rodMat wi - rodP2 wi).mulVec P) := abs_dot_le_vnorm _ _
      _ ≤ ((1 + tj + tj ^ 2 / 2) * vnorm n) * ((ti ^ 3 / 6 + ti ^ 4 / 24) * vnorm P) :=
          mul_le_mul (vnorm_rodP2_le wj n) (vnorm_rodMat_sub_rodP2_le wi P) (vnorm_nonneg _) (by positivity)
      _ = _ := by ring
  have b3 : |(1 / 2) * dot ((hat wj * hat wj).mulVec n) ((hat wi).mulVec P)| ≤
      (tj ^ 2 * ti / 2) * (vnorm n * vnorm P) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := abs_dot_le_vnorm ((hat wj * hat wj).mulVec n) ((hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_sq_mulVec_le wj n) (vnorm_hat_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have b4 : |(1 / 2) * dot ((hat wj).mulVec n) ((hat wi * hat wi).mulVec P)| ≤
      (tj * ti ^ 2 / 2) * (vnorm n * vnorm P) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := abs_dot_le_vnorm ((hat wj).mulVec n) ((hat wi * hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_mulVec_le wj n) (vnorm_hat_sq_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have b5 : |(1 / 4) * dot ((hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P)| ≤
      (tj ^ 2 * ti ^ 2 / 4) * (vnorm n * vnorm P) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := abs_dot_le_vnorm ((hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_sq_mulVec_le wj n) (vnorm_hat_sq_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have hpoly := poly2_bound htj hti hsum
  have t1 := abs_add_le (dot ((rodMat wj - rodP2 wj).mulVec n) ((rodMat wi).mulVec P) +
    dot ((rodP2 wj).mulVec n) ((rodMat wi - rodP2 wi).mulVec P) +
    (1 / 2) * dot ((hat wj * hat wj).mulVec n) ((hat wi).mulVec P) +
    (1 / 2) * dot ((hat wj).mulVec n) ((hat wi * hat wi).mulVec P))
    ((1 / 4) * dot ((hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P))
  have t2 := abs_add_le (dot ((rodMat wj - rodP2 wj).mulVec n) ((rodMat wi).mulVec P) +
    dot ((rodP2 wj).mulVec n) ((rodMat wi - rodP2 wi).mulVec P) +
    (1 / 2) * dot ((hat wj * hat wj).mulVec n) ((hat wi).mulVec P))
    ((1 / 2) * dot ((hat wj).mulVec n) ((hat wi * hat wi).mulVec P))
  have t3 := abs_add_le (dot ((rodMat wj - rodP2 wj).mulVec n) ((rodMat wi).mulVec P) +
    dot ((rodP2 wj).mulVec n) ((rodMat wi - rodP2 wi).mulVec P))
    ((1 / 2) * dot ((hat wj * hat wj).mulVec n) ((hat wi).mulVec P))
  have t4 := abs_add_le (dot ((rodMat wj - rodP2 wj).mulVec n) ((rodMat wi).mulVec P))
    (dot ((rodP2 wj).mulVec n) ((rodMat wi - rodP2 wi).mulVec P))
  have hmul := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hvn hvP)
  linarith

/-- Degree-3 Taylor remainder of `−(rodMat wj * n)·(rodMat wi * P)` when `n · P = 0`,
    assuming `‖wj‖ + ‖wi‖ ≤ 1/2`. -/
lemma abs_contact_sub_tay3_le {wj wi n P : Vec3} (h0 : dot n P = 0)
    (hsum : vnorm wj + vnorm wi ≤ 1 / 2) :
    |-dot ((rodMat wj).mulVec n) ((rodMat wi).mulVec P) -
        (tay1 wj wi n P + tay2 wj wi n P + tay3 wj wi n P)| ≤
      ((vnorm wj + vnorm wi) ^ 4 / 24) * (1 + (11 / 10 : ℝ) * (vnorm wj + vnorm wi)) * (vnorm n * vnorm P) := by
  set tj := vnorm wj; set ti := vnorm wi; set s := tj + ti
  have htj : 0 ≤ tj := vnorm_nonneg wj; have hti : 0 ≤ ti := vnorm_nonneg wi
  have hvn : 0 ≤ vnorm n := vnorm_nonneg n; have hvP : 0 ≤ vnorm P := vnorm_nonneg P
  set u1 := dot ((rodMat wj - rodP3 wj).mulVec n) ((rodMat wi).mulVec P)
  set u2 := dot ((rodP3 wj).mulVec n) ((rodMat wi - rodP3 wi).mulVec P)
  set u3 := (1 / 4) * dot ((hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P)
  set u4 := (1 / 6) * dot ((hat wj * hat wj * hat wj).mulVec n) ((hat wi).mulVec P)
  set u5 := (1 / 6) * dot ((hat wj).mulVec n) ((hat wi * hat wi * hat wi).mulVec P)
  set u6 := (1 / 12) * dot ((hat wj * hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P)
  set u7 := (1 / 12) * dot ((hat wj * hat wj).mulVec n) ((hat wi * hat wi * hat wi).mulVec P)
  set u8 := (1 / 36) * dot ((hat wj * hat wj * hat wj).mulVec n) ((hat wi * hat wi * hat wi).mulVec P)
  have hexp : -dot ((rodMat wj).mulVec n) ((rodMat wi).mulVec P) -
      (tay1 wj wi n P + tay2 wj wi n P + tay3 wj wi n P) =
      -(u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8) := by
    have hsplit : dot ((rodMat wj).mulVec n) ((rodMat wi).mulVec P) =
        u1 + u2 + dot ((rodP3 wj).mulVec n) ((rodP3 wi).mulVec P) := by
      simp only [u1, u2]; rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dot_sub_left, dot_sub_right]; ring
    have hp3 : dot ((rodP3 wj).mulVec n) ((rodP3 wi).mulVec P) =
        dot n P - tay1 wj wi n P - tay2 wj wi n P - tay3 wj wi n P + u3 + u4 + u5 + u6 + u7 + u8 := by
      simp only [u3, u4, u5, u6, u7, u8]
      unfold rodP3 tay1 tay2 tay3
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dot_add_left, dot_add_right, dot_smul_l, dot_smul_r]
      ring
    rw [hsplit, hp3, h0]; ring
  rw [hexp, abs_neg]
  have b1 : |u1| ≤ (tj ^ 4 / 24 + tj ^ 5 / 120) * (vnorm n * vnorm P) := by
    calc |u1| ≤ vnorm ((rodMat wj - rodP3 wj).mulVec n) * vnorm ((rodMat wi).mulVec P) := abs_dot_le_vnorm _ _
      _ = vnorm ((rodMat wj - rodP3 wj).mulVec n) * vnorm P := by rw [vnorm_orth_mulVec (rodMat_so3 wi).1]
      _ ≤ ((tj ^ 4 / 24 + tj ^ 5 / 120) * vnorm n) * vnorm P :=
          mul_le_mul_of_nonneg_right (vnorm_rodMat_sub_rodP3_le wj n) hvP
      _ = _ := by ring
  have b2 : |u2| ≤ (1 + tj + tj ^ 2 / 2 + tj ^ 3 / 6) * (ti ^ 4 / 24 + ti ^ 5 / 120) * (vnorm n * vnorm P) := by
    calc |u2| ≤ vnorm ((rodP3 wj).mulVec n) * vnorm ((rodMat wi - rodP3 wi).mulVec P) := abs_dot_le_vnorm _ _
      _ ≤ ((1 + tj + tj ^ 2 / 2 + tj ^ 3 / 6) * vnorm n) * ((ti ^ 4 / 24 + ti ^ 5 / 120) * vnorm P) :=
          mul_le_mul (vnorm_rodP3_le wj n) (vnorm_rodMat_sub_rodP3_le wi P) (vnorm_nonneg _) (by positivity)
      _ = _ := by ring
  have b3 : |u3| ≤ (tj ^ 2 * ti ^ 2 / 4) * (vnorm n * vnorm P) := by
    simp only [u3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := abs_dot_le_vnorm ((hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_sq_mulVec_le wj n) (vnorm_hat_sq_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have b4 : |u4| ≤ (tj ^ 3 * ti / 6) * (vnorm n * vnorm P) := by
    simp only [u4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have h1 := abs_dot_le_vnorm ((hat wj * hat wj * hat wj).mulVec n) ((hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_cube_mulVec_le wj n) (vnorm_hat_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have b5 : |u5| ≤ (tj * ti ^ 3 / 6) * (vnorm n * vnorm P) := by
    simp only [u5, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have h1 := abs_dot_le_vnorm ((hat wj).mulVec n) ((hat wi * hat wi * hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_mulVec_le wj n) (vnorm_hat_cube_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have b6 : |u6| ≤ (tj ^ 3 * ti ^ 2 / 12) * (vnorm n * vnorm P) := by
    simp only [u6, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    have h1 := abs_dot_le_vnorm ((hat wj * hat wj * hat wj).mulVec n) ((hat wi * hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_cube_mulVec_le wj n) (vnorm_hat_sq_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have b7 : |u7| ≤ (tj ^ 2 * ti ^ 3 / 12) * (vnorm n * vnorm P) := by
    simp only [u7, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    have h1 := abs_dot_le_vnorm ((hat wj * hat wj).mulVec n) ((hat wi * hat wi * hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_sq_mulVec_le wj n) (vnorm_hat_cube_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have b8 : |u8| ≤ (tj ^ 3 * ti ^ 3 / 36) * (vnorm n * vnorm P) := by
    simp only [u8, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 36)]
    have h1 := abs_dot_le_vnorm ((hat wj * hat wj * hat wj).mulVec n) ((hat wi * hat wi * hat wi).mulVec P)
    have h2 := mul_le_mul (vnorm_hat_cube_mulVec_le wj n) (vnorm_hat_cube_mulVec_le wi P) (vnorm_nonneg _) (by positivity)
    linarith
  have hpoly := poly3_bound htj hti hsum
  have a7 := abs_add_le (u1 + u2 + u3 + u4 + u5 + u6 + u7) u8
  have a6 := abs_add_le (u1 + u2 + u3 + u4 + u5 + u6) u7
  have a5 := abs_add_le (u1 + u2 + u3 + u4 + u5) u6
  have a4 := abs_add_le (u1 + u2 + u3 + u4) u5
  have a3 := abs_add_le (u1 + u2 + u3) u4
  have a2 := abs_add_le (u1 + u2) u3
  have a1 := abs_add_le u1 u2
  have hmul := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hvn hvP)
  linarith

/-! ### General rounded-`LDLᵀ` quadratic-form and slice-norm cubic-form bounds -/

/-- Cauchy–Schwarz on `Fin 9`: `(∑ a, u a * v a)² ≤ (∑ a, u a²) * (∑ a, v a²)`. -/
lemma fin9_cauchy_schwarz (u v : Fin 9 → ℝ) :
    (∑ a : Fin 9, u a * v a) ^ 2 ≤ (∑ a : Fin 9, u a ^ 2) * (∑ a : Fin 9, v a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 9)) u v
  simpa only [sq] using h

lemma fin9_abs_dot_le (u v : Fin 9 → ℝ) :
    |∑ a : Fin 9, u a * v a| ≤ √(∑ a : Fin 9, u a ^ 2) * √(∑ a : Fin 9, v a ^ 2) := by
  rw [← sqrt_sq_eq_abs, ← sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact sqrt_le_sqrt (fin9_cauchy_schwarz u v)

/-- Frobenius bound for any 9×9 quadratic form:
    `|∑ i j, E i j * ω i * ω j| ≤ √(∑ i j, E i j ^ 2) * nsq ω`. -/
lemma abs_quadForm_le_frob (E : Fin 9 → Fin 9 → ℝ) (ω : Fin 9 → ℝ) :
    |∑ i : Fin 9, ∑ j : Fin 9, E i j * ω i * ω j| ≤
      √(∑ i : Fin 9, ∑ j : Fin 9, E i j ^ 2) * nsq ω := by
  have h1 : |∑ i : Fin 9, ∑ j : Fin 9, E i j * ω i * ω j| ≤
      ∑ i : Fin 9, |ω i| * |∑ j : Fin 9, E i j * ω j| := by
    calc |∑ i : Fin 9, ∑ j : Fin 9, E i j * ω i * ω j|
        = |∑ i : Fin 9, ω i * (∑ j : Fin 9, E i j * ω j)| := by
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ ∑ i : Fin 9, |ω i * (∑ j : Fin 9, E i j * ω j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 9, |ω i| * |∑ j : Fin 9, E i j * ω j| :=
          Finset.sum_congr rfl fun _ _ => abs_mul _ _
  have h2 : ∑ i : Fin 9, |ω i| * |∑ j : Fin 9, E i j * ω j| ≤
      (∑ i : Fin 9, |ω i| * √(∑ j : Fin 9, E i j ^ 2)) * √(nsq ω) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    have hcs := fin9_abs_dot_le (E i) ω
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
  have h3 : (∑ i : Fin 9, |ω i| * √(∑ j : Fin 9, E i j ^ 2)) ^ 2 ≤
      nsq ω * (∑ i : Fin 9, ∑ j : Fin 9, E i j ^ 2) := by
    have hcs := fin9_cauchy_schwarz (fun i => |ω i|) (fun i => √(∑ j : Fin 9, E i j ^ 2))
    have hsq1 : (∑ i : Fin 9, |ω i| ^ 2) = nsq ω := by
      unfold nsq; apply Finset.sum_congr rfl; intro i _; exact sq_abs _
    have hsq2 : (∑ i : Fin 9, √(∑ j : Fin 9, E i j ^ 2) ^ 2) = ∑ i : Fin 9, ∑ j : Fin 9, E i j ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      exact sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsq1, hsq2] at hcs; exact hcs
  have h4 : ∑ i : Fin 9, |ω i| * √(∑ j : Fin 9, E i j ^ 2) ≤
      √(nsq ω) * √(∑ i : Fin 9, ∑ j : Fin 9, E i j ^ 2) := by
    have hnn : 0 ≤ ∑ i : Fin 9, |ω i| * √(∑ j : Fin 9, E i j ^ 2) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sqrt_nonneg _)
    rw [← sqrt_sq hnn, ← sqrt_mul (nsq_nonneg ω)]
    exact sqrt_le_sqrt h3
  calc |∑ i : Fin 9, ∑ j : Fin 9, E i j * ω i * ω j|
      ≤ (∑ i : Fin 9, |ω i| * √(∑ j : Fin 9, E i j ^ 2)) * √(nsq ω) := h1.trans h2
    _ ≤ (√(nsq ω) * √(∑ i : Fin 9, ∑ j : Fin 9, E i j ^ 2)) * √(nsq ω) :=
        mul_le_mul_of_nonneg_right h4 (sqrt_nonneg _)
    _ = √(∑ i : Fin 9, ∑ j : Fin 9, E i j ^ 2) * (√(nsq ω) ^ 2) := by ring
    _ = √(∑ i : Fin 9, ∑ j : Fin 9, E i j ^ 2) * nsq ω := by rw [sq_sqrt (nsq_nonneg ω)]

/-- **Rounded `LDLᵀ` quadratic-form lower bound.**  If `D k ≥ 0` for all `k` and
    `∑ i j, (A i j − (L D Lᵀ) i j)² ≤ ε²` (with `ε ≥ 0`), then `−ε · nsq ω ≤ ∑ i j, A i j ω i ω j`. -/
theorem quadForm_ge_of_ldlt {A L : Fin 9 → Fin 9 → ℝ} {D : Fin 9 → ℝ} {ε : ℝ}
    (hD : ∀ k, 0 ≤ D k) (hε : 0 ≤ ε)
    (hF : ∑ i : Fin 9, ∑ j : Fin 9, (A i j - ∑ k : Fin 9, L i k * D k * L j k) ^ 2 ≤ ε ^ 2)
    (ω : Fin 9 → ℝ) :
    -ε * nsq ω ≤ ∑ i : Fin 9, ∑ j : Fin 9, A i j * ω i * ω j := by
  set E : Fin 9 → Fin 9 → ℝ := fun i j => A i j - ∑ k : Fin 9, L i k * D k * L j k
  have hsplit : ∑ i : Fin 9, ∑ j : Fin 9, A i j * ω i * ω j =
      (∑ k : Fin 9, D k * (∑ i : Fin 9, L i k * ω i) ^ 2) +
      (∑ i : Fin 9, ∑ j : Fin 9, E i j * ω i * ω j) := by
    have hldlt : ∑ k : Fin 9, D k * (∑ i : Fin 9, L i k * ω i) ^ 2 =
        ∑ i : Fin 9, ∑ j : Fin 9, (∑ k : Fin 9, L i k * D k * L j k) * ω i * ω j := by
      have hstep : ∀ k : Fin 9, D k * (∑ i : Fin 9, L i k * ω i) ^ 2 =
          ∑ i : Fin 9, ∑ j : Fin 9, (L i k * D k * L j k) * ω i * ω j := by
        intro k
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hldlt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [E]; ring
  have hpos : 0 ≤ ∑ k : Fin 9, D k * (∑ i : Fin 9, L i k * ω i) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hD k) (sq_nonneg _)
  have hfrob : |∑ i : Fin 9, ∑ j : Fin 9, E i j * ω i * ω j| ≤ ε * nsq ω := by
    calc _ ≤ √(∑ i : Fin 9, ∑ j : Fin 9, E i j ^ 2) * nsq ω := abs_quadForm_le_frob E ω
      _ ≤ √(ε ^ 2) * nsq ω := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hF) (nsq_nonneg ω)
      _ = ε * nsq ω := by rw [sqrt_sq hε]
  have hlo : -(ε * nsq ω) ≤ ∑ i : Fin 9, ∑ j : Fin 9, E i j * ω i * ω j := (abs_le.1 hfrob).1
  linarith

/-- **Slice-norm bound for a 9×9×9 cubic form.**  If for each `a : Fin 9`,
    `|∑ b c, C a b c ω b ω c| ≤ s a · nsq ω`, then
    `|∑ a b c, C a b c ω a ω b ω c| ≤ √(∑ a, s a²) · nsq ω · √(nsq ω)`. -/
theorem cubic_abs_le_of_slices {C : Fin 9 → Fin 9 → Fin 9 → ℝ} {s : Fin 9 → ℝ}
    (hs : ∀ a ω, |∑ b : Fin 9, ∑ c : Fin 9, C a b c * ω b * ω c| ≤ s a * nsq ω) (ω : Fin 9 → ℝ) :
    |∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C a b c * ω a * ω b * ω c| ≤
      √(∑ a : Fin 9, s a ^ 2) * nsq ω * √(nsq ω) := by
  have h1 : |∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C a b c * ω a * ω b * ω c| ≤
      ∑ a : Fin 9, |ω a| * (s a * nsq ω) := by
    calc |∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C a b c * ω a * ω b * ω c|
        = |∑ a : Fin 9, ω a * (∑ b : Fin 9, ∑ c : Fin 9, C a b c * ω b * ω c)| := by
          congr 1; apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      _ ≤ ∑ a : Fin 9, |ω a * (∑ b : Fin 9, ∑ c : Fin 9, C a b c * ω b * ω c)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin 9, |ω a| * |∑ b : Fin 9, ∑ c : Fin 9, C a b c * ω b * ω c| :=
          Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ ∑ a : Fin 9, |ω a| * (s a * nsq ω) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hs a ω) (abs_nonneg _)
  have h2 : ∑ a : Fin 9, |ω a| * (s a * nsq ω) = (∑ a : Fin 9, |ω a| * s a) * nsq ω := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
  have h3 : ∑ a : Fin 9, |ω a| * s a ≤ √(nsq ω) * √(∑ a : Fin 9, s a ^ 2) := by
    have hcs := fin9_abs_dot_le (fun a => |ω a|) s
    have hsq1 : (∑ a : Fin 9, |ω a| ^ 2) = nsq ω := by
      unfold nsq; apply Finset.sum_congr rfl; intro a _; exact sq_abs _
    rw [hsq1] at hcs
    exact (le_abs_self _).trans hcs
  calc |∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C a b c * ω a * ω b * ω c|
      ≤ (∑ a : Fin 9, |ω a| * s a) * nsq ω := h2 ▸ h1
    _ ≤ (√(nsq ω) * √(∑ a : Fin 9, s a ^ 2)) * nsq ω := mul_le_mul_of_nonneg_right h3 (nsq_nonneg ω)
    _ = √(∑ a : Fin 9, s a ^ 2) * nsq ω * √(nsq ω) := by ring

end FourSqExact
