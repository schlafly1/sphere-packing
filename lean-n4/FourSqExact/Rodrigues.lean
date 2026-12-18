/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Collar
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Four squares, exact optimality: SO(3) and the Rodrigues map

The Rodrigues exponential `rodMat w = I + (sin θ / θ) [w]× + ((1 − cos θ) / θ²) [w]×²` (with `θ = ‖w‖₂`, matching
`n4shell_check.c` and `center_iv.py`) and its logarithm on `SO(3)` for `cosAng R > −1` (i.e. `θ ∈ [0, π)`),
specialized to `0 < cosAng R` (`θ = angleOf R ∈ [0, π/2)`):

* `SO3 M := Orth M ∧ M.det = 1`, with closure and proofs for all collar matrices (`so3_mRz`, `so3_mRy`, `so3_mRzq`,
  `so3_searchMat`, `so3_candG`, `so3_QI`, `so3_FST`, `so3_Rp`).
* `rodMat_so3`: `SO3 (rodMat w)` for every `w : Vec3`.
* `so3_rod_formula`: for `SO3 R` with `−1 < cosAng R`, `‖axial R‖₂² = 1 − cosAng R²` and
  `R = 1 + hat (axial R) + (1 / (1 + cosAng R)) • (hat (axial R))²` (via 3×3 Cayley–Hamilton and `adjugate R = Rᵀ`).
* `rodrigues_log`: every `R ∈ SO(3)` with `−1 < cosAng R` has a unique `w : Vec3` with `√(dot w w) < π` and
  `rodMat w = R`; when `0 < cosAng R`, `√(dot w w) = angleOf R`. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Matrix

/-! ### SO(3) -/

/-- Proper orthogonal 3×3 matrices. -/
def SO3 (M : M3) : Prop := Orth M ∧ M.det = 1

lemma so3_one : SO3 1 := ⟨by unfold Orth; simp, det_one⟩

lemma SO3.tr {M : M3} (h : SO3 M) : SO3 Mᵀ := ⟨h.1.tr, by rw [det_transpose, h.2]⟩

lemma SO3.mul {A B : M3} (hA : SO3 A) (hB : SO3 B) : SO3 (A * B) :=
  ⟨hA.1.mul hB.1, by rw [det_mul, hA.2, hB.2, mul_one]⟩

lemma det_mRz (a : ℝ) : (mRz a).det = 1 := by
  rw [det_fin_three]; simp [mRz]; linear_combination sin_sq_add_cos_sq a

lemma det_mRy (a : ℝ) : (mRy a).det = 1 := by
  rw [det_fin_three]; simp [mRy]; linear_combination sin_sq_add_cos_sq a

lemma det_mRzq (k : Fin 4) : (mRzq k).det = 1 := by
  rw [det_fin_three]; fin_cases k <;> simp [mRzq, qcos, qsin]

lemma so3_mRz (a : ℝ) : SO3 (mRz a) := ⟨orth_mRz a, det_mRz a⟩
lemma so3_mRy (a : ℝ) : SO3 (mRy a) := ⟨orth_mRy a, det_mRy a⟩
lemma so3_mRzq (k : Fin 4) : SO3 (mRzq k) := ⟨orth_mRzq k, det_mRzq k⟩

lemma so3_searchMat (x : Fin 9 → ℝ) (q : Fin 4) : SO3 (searchMat x q) := by
  fin_cases q
  · exact so3_mRz _
  · exact (so3_mRy _).mul (so3_mRz _)
  · exact ((so3_mRz _).mul (so3_mRy _)).mul (so3_mRz _)
  · exact ((so3_mRz _).mul (so3_mRy _)).mul (so3_mRz _)

lemma so3_candG (m : Fin 4) : SO3 (candG m) := by
  refine ⟨orth_candG m, ?_⟩
  have h22 : dot (candE2 m) (candE2 m) = 1 := by
    unfold candE2; rw [gram_cross, candC_unit, candE1_unit, candC_E1]; ring
  rw [det_fin_three]
  unfold dot at h22
  simp only [candG, candE2, cross, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h22 ⊢
  linear_combination h22

lemma so3_QI : SO3 QI := ((so3_mRz _).mul (so3_mRy _)).mul (so3_mRz _)
lemma so3_FST (q : Fin 4) : SO3 (FST q) := so3_QI.mul (so3_candG _)
lemma so3_collarA (x : Fin 9 → ℝ) (K : Fin 4 → Fin 4) : SO3 (collarA x K) :=
  ((so3_FST 0).mul (so3_mRzq _)).mul (so3_searchMat x 0).tr
lemma so3_relRot (x : Fin 9 → ℝ) (K : Fin 4 → Fin 4) (q : Fin 4) : SO3 (relRot x K q) :=
  (((so3_collarA x K).mul (so3_searchMat x q)).mul (so3_mRzq _)).mul (so3_FST q).tr
lemma so3_Rp (x : Fin 9 → ℝ) (K : Fin 4 → Fin 4) (q : Fin 4) : SO3 (Rp x K q) :=
  (so3_QI.tr.mul (so3_relRot x K q)).mul so3_QI

/-! ### Hat map and axial vector -/

/-- The skew-symmetric cross-product matrix `[v]×`. -/
def hat (v : Vec3) : M3 := !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]

/-- The axial vector of `(M − Mᵀ)/2`. -/
noncomputable def axial (M : M3) : Vec3 :=
  ![(M 2 1 - M 1 2) / 2, (M 0 2 - M 2 0) / 2, (M 1 0 - M 0 1) / 2]

lemma hat_mulVec (v u : Vec3) : (hat v).mulVec u = cross v u := by
  funext i; fin_cases i <;> simp [hat, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma hat_smul (c : ℝ) (v : Vec3) : hat (fun i => c * v i) = c • hat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat]

lemma hat_transpose (v : Vec3) : (hat v)ᵀ = -hat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat]

lemma hat_sq_transpose (v : Vec3) : (hat v * hat v)ᵀ = hat v * hat v := by
  rw [transpose_mul, hat_transpose, neg_mul_neg]

lemma hat_axial (M : M3) : hat (axial M) = (1 / 2 : ℝ) • (M - Mᵀ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat, axial] <;> ring

lemma axial_hat (v : Vec3) : axial (hat v) = v := by
  funext i; fin_cases i <;> simp [hat, axial]

lemma hat_injective {u v : Vec3} (h : hat u = hat v) : u = v := by
  have := congrArg axial h; rwa [axial_hat, axial_hat] at this

lemma hat_cube (v : Vec3) : hat v * hat v * hat v = -(dot v v) • hat v := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hat, dot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma trace_hat (v : Vec3) : trace (hat v) = 0 := by
  rw [trace_fin_three]; simp [hat]

lemma trace_hat_sq (v : Vec3) : trace (hat v * hat v) = -2 * dot v v := by
  rw [trace_fin_three]; simp [hat, dot, Matrix.mul_apply, Fin.sum_univ_three]; ring

lemma trace_one_m3 : trace (1 : M3) = 3 := by
  rw [trace_fin_three]; simp; norm_num

lemma sinAng_eq_axial (M : M3) : sinAng M = √(dot (axial M) (axial M)) := by
  unfold sinAng axial dot; congr 1; simp; ring

lemma dot_nonneg (v : Vec3) : 0 ≤ dot v v := by
  unfold dot; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

lemma dot_eq_zero_iff (v : Vec3) : dot v v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; unfold dot; simp⟩
  unfold dot at h
  have h0 := mul_self_nonneg (v 0); have h1 := mul_self_nonneg (v 1); have h2 := mul_self_nonneg (v 2)
  funext j; fin_cases j <;> simp <;> nlinarith

/-! ### Rodrigues exponential -/

/-- The Rodrigues rotation matrix `exp([w]×)`. -/
noncomputable def rodMat (w : Vec3) : M3 :=
  let θ := √(dot w w)
  if θ = 0 then 1
  else 1 + (sin θ / θ) • hat w + ((1 - cos θ) / θ ^ 2) • (hat w * hat w)

lemma rodMat_zero : rodMat 0 = 1 := by
  unfold rodMat; simp [dot]

lemma rodMat_eq_unit {w : Vec3} (hθ : √(dot w w) ≠ 0) :
    rodMat w = 1 + sin (√(dot w w)) • hat (fun i => (1 / √(dot w w)) * w i) +
      (1 - cos (√(dot w w))) • (hat (fun i => (1 / √(dot w w)) * w i) *
        hat (fun i => (1 / √(dot w w)) * w i)) := by
  unfold rodMat
  simp only [hθ, ↓reduceIte]
  rw [hat_smul, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 2 <;> congr 1 <;> field_simp

lemma orth_rodMat (w : Vec3) : Orth (rodMat w) := by
  unfold rodMat
  set θ := √(dot w w) with hθdef
  by_cases h0 : θ = 0
  · simp only [h0, ↓reduceIte]; exact so3_one.1
  · simp only [h0, ↓reduceIte]
    set A := sin θ / θ; set B := (1 - cos θ) / θ ^ 2; set W := hat w
    have hθ2 : θ ^ 2 = dot w w := sq_sqrt (dot_nonneg w)
    have hW3 : W * W * W = -(θ ^ 2) • W := by rw [hθ2]; exact hat_cube w
    have hW4 : (W * W) * (W * W) = -(θ ^ 2) • (W * W) := by
      calc (W * W) * (W * W) = (W * W * W) * W := by simp [Matrix.mul_assoc]
        _ = (-(θ ^ 2) • W) * W := by rw [hW3]
        _ = -(θ ^ 2) • (W * W) := by rw [Matrix.smul_mul]
    have hTr : (1 + A • W + B • (W * W))ᵀ = 1 - A • W + B • (W * W) := by
      rw [transpose_add, transpose_add, transpose_one, transpose_smul, transpose_smul,
        hat_transpose, hat_sq_transpose, smul_neg, sub_eq_add_neg]
    unfold Orth
    rw [hTr]
    have hexp : (1 - A • W + B • (W * W)) * (1 + A • W + B • (W * W)) =
        1 + (2 * B - A ^ 2 - θ ^ 2 * B ^ 2) • (W * W) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      rw [show W * (W * W) = W * W * W from (Matrix.mul_assoc W W W).symm, hW3, hW4]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp]
    have hc : 2 * B - A ^ 2 - θ ^ 2 * B ^ 2 = 0 := by
      simp only [A, B]; field_simp [h0]; have := sin_sq_add_cos_sq θ; nlinarith
    rw [hc, zero_smul, add_zero]

lemma det_rodMat (w : Vec3) : (rodMat w).det = 1 := by
  set θ := √(dot w w) with hθdef
  by_cases h0 : θ = 0
  · unfold rodMat; simp only [← hθdef, h0, ↓reduceIte]; exact det_one
  · rw [rodMat_eq_unit h0]
    set u : Vec3 := fun i => (1 / θ) * w i
    have hu : dot u u = 1 := by
      have hθ2 : θ ^ 2 = dot w w := sq_sqrt (dot_nonneg w)
      unfold u dot at *; field_simp [h0]; linear_combination -hθ2
    have hperp : ∃ v : Vec3, dot v v = 1 ∧ dot u v = 0 := by
      have hsum : dot (cross u ex) (cross u ex) + dot (cross u ey) (cross u ey) = 1 + u 2 ^ 2 := by
        unfold cross dot at hu ⊢; simp [ex, ey]; linear_combination hu
      have hpos : 0 < dot (cross u ex) (cross u ex) ∨ 0 < dot (cross u ey) (cross u ey) := by
        by_contra h
        have h1 : dot (cross u ex) (cross u ex) ≤ 0 := not_lt.1 (fun hp => h (Or.inl hp))
        have h2 : dot (cross u ey) (cross u ey) ≤ 0 := not_lt.1 (fun hp => h (Or.inr hp))
        nlinarith [sq_nonneg (u 2)]
      rcases hpos with hp | hp
      · set r := √(dot (cross u ex) (cross u ex))
        have hr : 0 < r := sqrt_pos.2 hp
        refine ⟨fun i => (1 / r) * cross u ex i, ?_, ?_⟩
        · have hr2 : r ^ 2 = dot (cross u ex) (cross u ex) := sq_sqrt hp.le
          unfold dot at hr2 ⊢; field_simp [hr.ne']; linear_combination -hr2
        · have := dot_cross_left u ex; unfold dot at this ⊢; linear_combination (1 / r) * this
      · set r := √(dot (cross u ey) (cross u ey))
        have hr : 0 < r := sqrt_pos.2 hp
        refine ⟨fun i => (1 / r) * cross u ey i, ?_, ?_⟩
        · have hr2 : r ^ 2 = dot (cross u ey) (cross u ey) := sq_sqrt hp.le
          unfold dot at hr2 ⊢; field_simp [hr.ne']; linear_combination -hr2
        · have := dot_cross_left u ey; unfold dot at this ⊢; linear_combination (1 / r) * this
    obtain ⟨v, hv, huv⟩ := hperp
    set v' : Vec3 := cross u v
    have hv' : dot v' v' = 1 := by unfold v'; rw [gram_cross, hu, hv, huv]; ring
    have huv' : dot u v' = 0 := by rw [dot_comm']; exact dot_cross_left u v
    have hvv' : dot v v' = 0 := by rw [dot_comm']; exact dot_cross_right u v
    set Q : M3 := !![v 0, v' 0, u 0; v 1, v' 1, u 1; v 2, v' 2, u 2]
    have hQ : Orth Q := by
      unfold dot at hu hv hv' huv huv' hvv'
      unfold Orth; ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;>
        first | linear_combination hv | linear_combination hv' | linear_combination hu | linear_combination hvv' | linear_combination huv | linear_combination huv'
    set M := (1 : M3) + sin θ • hat u + (1 - cos θ) • (hat u * hat u)
    have hMQ : M * Q = Q * mRz θ := by
      have h1 : ∀ a, (hat u).mulVec u a = 0 := by
        intro a; rw [hat_mulVec]; fin_cases a <;> simp [cross] <;> ring
      have h2 : ∀ a, (hat u).mulVec v a = v' a := fun a => congrFun (hat_mulVec u v) a
      have h3 : ∀ a, (hat u).mulVec v' a = -v a := by
        intro a; rw [hat_mulVec]; unfold dot at hu huv; unfold v' cross
        fin_cases a <;> simp <;> first | linear_combination (-v 0) * hu + u 0 * huv | linear_combination (-v 1) * hu + u 1 * huv | linear_combination (-v 2) * hu + u 2 * huv
      ext a b
      have hm : (M * Q) a b = (M.mulVec (fun k => Q k b)) a := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hm]
      have hcol : ∀ (z : Vec3), (M.mulVec z) a =
          z a + sin θ * ((hat u).mulVec z) a + (1 - cos θ) * ((hat u).mulVec ((hat u).mulVec z)) a := by
        intro z; simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      match b with
      | 0 =>
        have hc : (fun k => Q k 0) = v := by funext k; fin_cases k <;> simp [Q]
        rw [hc, hcol, show (hat u).mulVec v = v' from funext h2, h3 a]
        fin_cases a <;> simp [Q, mRz, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      | 1 =>
        have hc : (fun k => Q k 1) = v' := by funext k; fin_cases k <;> simp [Q]
        rw [hc, hcol, show (hat u).mulVec v' = fun k => -v k from funext h3]
        have h4 : ((hat u).mulVec (fun k => -v k)) a = -v' a := by
          have := congrFun (hat_mulVec u (fun k => -v k)) a
          rw [this]; unfold v' cross; fin_cases a <;> simp <;> ring
        rw [h4]; fin_cases a <;> simp [Q, mRz, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      | 2 =>
        have hc : (fun k => Q k 2) = u := by funext k; fin_cases k <;> simp [Q]
        rw [hc, hcol, show (hat u).mulVec u = 0 from funext h1, Matrix.mulVec_zero]
        fin_cases a <;> simp [Q, mRz, Matrix.mul_apply, Fin.sum_univ_three]
    have hdetQ : Q.det ^ 2 = 1 := by
      have := congrArg Matrix.det hQ; rwa [det_mul, det_transpose, det_one, ← sq] at this
    have hdetMQ := congrArg Matrix.det hMQ
    rw [det_mul, det_mul, det_mRz, mul_one] at hdetMQ
    have hQne : Q.det ≠ 0 := by intro h; rw [h] at hdetQ; norm_num at hdetQ
    exact mul_right_cancel₀ hQne (by linarith)

lemma rodMat_so3 (w : Vec3) : SO3 (rodMat w) := ⟨orth_rodMat w, det_rodMat w⟩

lemma cosAng_rodMat (w : Vec3) : cosAng (rodMat w) = cos (√(dot w w)) := by
  rw [cosAng_eq]
  unfold rodMat
  set θ := √(dot w w)
  by_cases h0 : θ = 0
  · simp only [h0, ↓reduceIte, cos_zero, trace_one_m3]; ring
  · simp only [h0, ↓reduceIte, trace_add, trace_smul, trace_hat, trace_hat_sq, trace_one_m3]
    have hθ2 : θ ^ 2 = dot w w := sq_sqrt (dot_nonneg w)
    rw [← hθ2]; simp only [smul_eq_mul]; field_simp [h0]; ring

lemma axial_rodMat (w : Vec3) :
    axial (rodMat w) = if √(dot w w) = 0 then 0 else fun i => (sin (√(dot w w)) / √(dot w w)) * w i := by
  unfold rodMat
  set θ := √(dot w w)
  by_cases h0 : θ = 0
  · simp only [h0, ↓reduceIte]; funext i; fin_cases i <;> simp [axial]
  · simp only [h0, ↓reduceIte]
    apply hat_injective
    rw [hat_axial, hat_smul]
    set A := sin θ / θ; set B := (1 - cos θ) / θ ^ 2; set W := hat w
    have hTr : (1 + A • W + B • (W * W))ᵀ = 1 - A • W + B • (W * W) := by
      rw [transpose_add, transpose_add, transpose_one, transpose_smul, transpose_smul,
        hat_transpose, hat_sq_transpose, smul_neg, sub_eq_add_neg]
    rw [hTr]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-! ### 3×3 Cayley–Hamilton and the SO(3) logarithm -/

lemma adjugate_eq_transpose {R : M3} (h : SO3 R) : adjugate R = Rᵀ := by
  have h1 := adjugate_mul R
  rw [h.2, one_smul] at h1
  calc adjugate R = adjugate R * (R * Rᵀ) := by rw [h.1.mul_tr, Matrix.mul_one]
    _ = (adjugate R * R) * Rᵀ := by rw [Matrix.mul_assoc]
    _ = Rᵀ := by rw [h1, Matrix.one_mul]

/-- The 3×3 Cayley–Hamilton identity. -/
lemma cayley_hamilton_3 (R : M3) :
    R * R * R - trace R • (R * R) + trace (adjugate R) • R - R.det • 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_three, det_fin_three, adjugate_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma so3_sq_add_tr_sq {R : M3} (h : SO3 R) :
    R * R + Rᵀ * Rᵀ = (trace R + 1) • (R + Rᵀ) - (2 * trace R) • 1 := by
  have hch := cayley_hamilton_3 R
  rw [adjugate_eq_transpose h, trace_transpose, h.2, one_smul] at hch
  have h1 : Rᵀ * (R * R * R - trace R • (R * R) + trace R • R - 1) = 0 := by rw [hch, Matrix.mul_zero]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h1
  have hR1 : Rᵀ * (R * R * R) = R * R := by
    rw [← Matrix.mul_assoc Rᵀ, ← Matrix.mul_assoc Rᵀ, h.1, Matrix.one_mul]
  have hR2 : Rᵀ * (R * R) = R := by rw [← Matrix.mul_assoc, h.1, Matrix.one_mul]
  rw [hR1, hR2, h.1] at h1
  have h2 : (R * R - trace R • R + trace R • 1 - Rᵀ)ᵀ = 0 := by rw [h1, transpose_zero]
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, transpose_one,
    transpose_transpose] at h2
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e1 e2 ⊢
  linarith

lemma so3_hat_sq {R : M3} (h : SO3 R) :
    (2 : ℝ) • (hat (axial R) * hat (axial R)) = (1 + cosAng R) • (R + Rᵀ - (2 : ℝ) • 1) := by
  rw [hat_axial, smul_mul_smul_comm, smul_smul]
  have hsq : (R - Rᵀ) * (R - Rᵀ) = R * R + Rᵀ * Rᵀ - (2 : ℝ) • 1 := by
    have h1 : Rᵀ * R = 1 := h.1
    have h2 : R * Rᵀ = 1 := h.1.mul_tr
    simp only [Matrix.sub_mul, Matrix.mul_sub, h1, h2]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsq, so3_sq_add_tr_sq h, cosAng_eq]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma so3_axial_norm_sq {R : M3} (h : SO3 R) : dot (axial R) (axial R) = 1 - cosAng R ^ 2 := by
  have ht := congrArg trace (so3_hat_sq h)
  rw [trace_smul, trace_hat_sq, trace_smul, trace_sub, trace_add, trace_transpose, trace_smul,
    trace_one_m3] at ht
  simp only [smul_eq_mul] at ht
  have hc := cosAng_eq R
  linear_combination (-1 / 4) * ht + (1 + cosAng R) * hc

lemma so3_rod_formula {R : M3} (h : SO3 R) (hc : -1 < cosAng R) :
    R = 1 + hat (axial R) + (1 / (1 + cosAng R)) • (hat (axial R) * hat (axial R)) := by
  have h1c : 0 < 1 + cosAng R := by linarith
  have hsq := so3_hat_sq h
  have hax := hat_axial R
  ext i j
  have e1 := congrFun (congrFun hsq i) j
  have e2 := congrFun (congrFun hax i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
  field_simp [h1c.ne']; nlinarith

lemma angleOf_eq_arccos {R : M3} (h : SO3 R) (hc : 0 < cosAng R) :
    angleOf R = arccos (cosAng R) := by
  have hn := so3_axial_norm_sq h
  have hc1 : cosAng R ≤ 1 := by nlinarith [dot_nonneg (axial R)]
  have hθ0 : 0 ≤ arccos (cosAng R) := arccos_nonneg _
  have hθ1 : arccos (cosAng R) < π / 2 := arccos_lt_pi_div_two.2 hc
  have hsin : sinAng R = sin (arccos (cosAng R)) := by
    rw [sinAng_eq_axial, hn, sin_arccos]
  have hcos : cos (arccos (cosAng R)) = cosAng R := cos_arccos (by linarith) hc1
  unfold angleOf
  rw [hsin, show sin (arccos (cosAng R)) / cosAng R = tan (arccos (cosAng R)) by rw [tan_eq_sin_div_cos, hcos],
    arctan_tan (by linarith) hθ1]

/-- **Rodrigues logarithm (existence and uniqueness on `θ ∈ [0, π)`).**  Every proper orthogonal matrix `R` with
    `−1 < cosAng R` has a unique rotation vector `w` with `‖w‖₂ < π` and `rodMat w = R`; its norm is
    `arccos (cosAng R)`, which equals `angleOf R` when `0 < cosAng R`. -/
theorem rodrigues_log {R : M3} (h : SO3 R) (hc : -1 < cosAng R) :
    ∃! w : Vec3, √(dot w w) < π ∧ rodMat w = R := by
  have hn := so3_axial_norm_sq h
  have hc1 : cosAng R ≤ 1 := by nlinarith [dot_nonneg (axial R)]
  set c := cosAng R; set a := axial R; set s := √(dot a a); set θ := arccos c
  have hθ0 : 0 ≤ θ := arccos_nonneg c
  have hθpi : θ < π := arccos_lt_pi.2 hc
  have hcos : cos θ = c := cos_arccos hc.le hc1
  have hsin : sin θ = s := by rw [show s = √(1 - c ^ 2) by rw [← hn], sin_arccos]
  have hex : ∃ w : Vec3, √(dot w w) < π ∧ rodMat w = R := by
    by_cases hs : s = 0
    · refine ⟨0, by simp [dot, pi_pos], ?_⟩
      have ha0 : a = 0 := (dot_eq_zero_iff a).1 (by
        have hsq := sq_sqrt (dot_nonneg a)
        rw [show √(dot a a) = s from rfl, hs] at hsq; linarith)
      have hhat0 : hat a = 0 := by rw [ha0]; ext i j; fin_cases i <;> fin_cases j <;> simp [hat]
      rw [rodMat_zero, so3_rod_formula h hc, hhat0]; simp
    · have hspos : 0 < s := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hs)
      have hθpos : 0 < θ := by
        by_contra hle
        have : θ = 0 := le_antisymm (not_lt.1 hle) hθ0
        rw [this, sin_zero] at hsin; exact hs hsin.symm
      set w : Vec3 := fun i => (θ / s) * a i
      have hdw : dot w w = θ ^ 2 := by
        have hs2 : s ^ 2 = dot a a := sq_sqrt (dot_nonneg a)
        rw [show dot w w = (θ / s) ^ 2 * dot a a by unfold w dot; ring, ← hs2]; field_simp [hs]
      have hnw : √(dot w w) = θ := by rw [hdw, sqrt_sq hθ0]
      refine ⟨w, by rw [hnw]; exact hθpi, ?_⟩
      unfold rodMat
      simp only [hnw, hθpos.ne', ↓reduceIte]
      rw [so3_rod_formula h hc]
      have hhw : hat w = (θ / s) • hat a := hat_smul (θ / s) a
      rw [hhw, smul_mul_smul_comm, smul_smul, smul_smul, hsin, hcos]
      have h1 : (s / θ) * (θ / s) = 1 := by field_simp [hs, hθpos.ne']
      have h2 : ((1 - c) / θ ^ 2) * ((θ / s) * (θ / s)) = 1 / (1 + c) := by
        have hs2 : s ^ 2 = 1 - c ^ 2 := by rw [sq_sqrt (dot_nonneg a), hn]
        have h1c : 1 + c ≠ 0 := by linarith
        have h1c2 : 1 - c ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 hs
        rw [div_mul_div_comm, ← sq, ← sq, hs2]; field_simp [hθpos.ne', h1c, h1c2]; ring
      rw [h1, one_smul, h2]
  obtain ⟨w, hw1, hw2⟩ := hex
  refine ⟨w, ⟨hw1, hw2⟩, fun w' ⟨hw'1, hw'2⟩ => ?_⟩
  have hnorm : ∀ u : Vec3, √(dot u u) < π → rodMat u = R → √(dot u u) = θ := by
    intro u hu1 hu2
    have hcu := cosAng_rodMat u
    rw [hu2] at hcu
    have := congrArg arccos hcu.symm
    rwa [arccos_cos (sqrt_nonneg _) hu1.le] at this
  have hn1 := hnorm w hw1 hw2
  have hn2 := hnorm w' hw'1 hw'2
  by_cases hθ0' : θ = 0
  · have h1 : w = 0 := (dot_eq_zero_iff w).1 (by have := sq_sqrt (dot_nonneg w); rw [hn1, hθ0'] at this; linarith)
    have h2 : w' = 0 := (dot_eq_zero_iff w').1 (by have := sq_sqrt (dot_nonneg w'); rw [hn2, hθ0'] at this; linarith)
    rw [h1, h2]
  · have hax1 := axial_rodMat w; have hax2 := axial_rodMat w'
    simp only [hw2, hn1, hθ0', ↓reduceIte] at hax1
    simp only [hw'2, hn2, hθ0', ↓reduceIte] at hax2
    have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ0')
    have hsp : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hθpi
    have hne : sin θ / θ ≠ 0 := (div_pos hsp hθpos).ne'
    funext i
    have hi := congrFun (hax1.symm.trans hax2) i
    exact mul_left_cancel₀ hne hi.symm

/-- Norm of the Rodrigues logarithm when `0 < cosAng R`: `√(dot w w) = angleOf R`. -/
lemma rodrigues_log_norm {R : M3} (h : SO3 R) (hc : 0 < cosAng R) {w : Vec3}
    (hw1 : √(dot w w) < π) (hw2 : rodMat w = R) : √(dot w w) = angleOf R := by
  have hcu := cosAng_rodMat w
  rw [hw2] at hcu
  have := congrArg arccos hcu.symm
  rw [arccos_cos (sqrt_nonneg _) hw1.le, ← angleOf_eq_arccos h hc] at this
  exact this

end FourSqExact
