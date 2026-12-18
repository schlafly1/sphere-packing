/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Euler
import FourSqExact.Candidate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Four squares, exact optimality: the collar

The collar atom `k K₀ K₁ K₂ K₃` of `n4global_check.c` (and `n4glob.c`), transcribed one-to-one:

* `searchMat x q` is the C frame `F_q` of `frames()` / `fr()`: `F₀ = Rz(x₁)`, `F₁ = Ry(x₀) Rz(x₂)`,
  `F_q = Rz(x_{3q−2}) Ry(x_{3q−3}) Rz(x_{3q−1})`; it agrees with `FourSquares.searchFrame` (`searchMat_mulVec`).
* `candG m` is the exact candidate frame of `center/cand_frames.py`: `c = (v₀ + v₂)/(2 cos R*)`,
  `e₁ = (v₀ − cos R* c)/sin R*`, `e₂ = c × e₁`, `G = [e₁ e₂ c]` (`n4_cand.txt` stores outward enclosures of its
  entries); `gaugePerm = (0, 2, 3, 1)` is the gauge-label map written there (`frame q cand gaugePerm q`).
* `QI = Rz(aq) Ry(bq) Rz(cq)` with the exact binary64 angles computed by `load_cand_frames` (recomputed with the same
  code: `aq = −0x1.0468a8ace4df6p+0`, `bq = 0x1.1482851acb622p+1`, `cq = 0x1.ad3371eb4427bp−1`), and
  `FST q = QI · candG (gaugePerm q)` (the C `FST[q] = QI · FST[q]`).
* `relRot x K q = (FST₀ Z_{K₀} F₀ᵀ) F_q Z_{K_q} FST_qᵀ` with quarter turns `Z_k = iRzq(k)`; `cosAng` is
  `(R₀₀ + R₁₁ + R₂₂ − 1)·0.5`, `sinAng` the norm of `((R₂₁ − R₁₂)·0.5, (R₀₂ − R₂₀)·0.5, (R₁₀ − R₀₁)·0.5)`, and
  `angleOf = atan(sinAng / cosAng)`, exactly the real quantities that the C code encloses.
* `CollarK x K`: `cos > 0` for `q = 1, 2, 3` and `Σ_q θ_q² ≤ ρ²` with `ρ = rhoC` the binary64 number `0.15`
  (`RHO=0.15` in `run.sh`); `InCollar x = ∃ K, CollarK x K`.

The angles are invariant under conjugation by an orthogonal matrix (`cosAng_conj`, `sinAng_conj`), so the choice of
`QI` (a numerical-conditioning device in the C code) does not matter.  `collar_handoff` turns `InCollar x` into an
orthogonal `B` and orthogonal `Rp q` (`Rp 0` absent: square 0 is matched exactly) with
`B F₀ = G₀ Z_{K₀}`, `B F_q Z_{K_q} = Rp_q G_{π q}` and `Σ angle(Rp_q)² ≤ ρ²`: the body-frame perturbation of the local
analysis (`Local.lean`). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Matrix

/-- 3 × 3 real matrices. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def mRz (a : ℝ) : M3 := !![cos a, -sin a, 0; sin a, cos a, 0; 0, 0, 1]
noncomputable def mRy (a : ℝ) : M3 := !![cos a, 0, sin a; 0, 1, 0; -sin a, 0, cos a]
/-- Quarter turns `iRzq(k)`. -/
def qcos : Fin 4 → ℝ := ![1, 0, -1, 0]
def qsin : Fin 4 → ℝ := ![0, 1, 0, -1]
noncomputable def mRzq (k : Fin 4) : M3 := !![qcos k, -qsin k, 0; qsin k, qcos k, 0; 0, 0, 1]

/-- The C search frames `F_q`. -/
noncomputable def searchMat (x : Fin 9 → ℝ) : Fin 4 → M3 :=
  ![mRz (x 1), mRy (x 0) * mRz (x 2), mRz (x 4) * mRy (x 3) * mRz (x 5), mRz (x 7) * mRy (x 6) * mRz (x 8)]

lemma searchMat_mulVec (x : Fin 9 → ℝ) (q : Fin 4) (v : Vec3) :
    (searchFrame x q).app v = (searchMat x q).mulVec v := by
  funext i
  fin_cases q <;> fin_cases i <;>
    simp [searchFrame, searchMat, Rot.comp, rotZ, rotY, mRz, mRy, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Orthogonal matrices. -/
def Orth (M : M3) : Prop := Mᵀ * M = 1

lemma Orth.mul_tr {M : M3} (h : Orth M) : M * Mᵀ = 1 := mul_eq_one_comm.1 h
lemma Orth.tr {M : M3} (h : Orth M) : Orth Mᵀ := by
  unfold Orth; rw [transpose_transpose]; exact h.mul_tr
lemma Orth.mul {A B : M3} (hA : Orth A) (hB : Orth B) : Orth (A * B) := by
  unfold Orth at *
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul, hB]

lemma orth_mRz (a : ℝ) : Orth (mRz a) := by
  unfold Orth; ext i j
  fin_cases i <;> fin_cases j <;> simp [mRz, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination sin_sq_add_cos_sq a
lemma orth_mRy (a : ℝ) : Orth (mRy a) := by
  unfold Orth; ext i j
  fin_cases i <;> fin_cases j <;> simp [mRy, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination sin_sq_add_cos_sq a
lemma orth_mRzq (k : Fin 4) : Orth (mRzq k) := by
  unfold Orth; ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mul_apply, Fin.sum_univ_three]
lemma orth_searchMat (x : Fin 9 → ℝ) (q : Fin 4) : Orth (searchMat x q) := by
  fin_cases q
  · exact orth_mRz _
  · exact (orth_mRy _).mul (orth_mRz _)
  · exact ((orth_mRz _).mul (orth_mRy _)).mul (orth_mRz _)
  · exact ((orth_mRz _).mul (orth_mRy _)).mul (orth_mRz _)

/-! ### The exact candidate frames -/

noncomputable def candC (m : Fin 4) : Vec3 := fun j => (candVerts m 0 j + candVerts m 2 j) / (2 * cos Rstar)
noncomputable def candE1 (m : Fin 4) : Vec3 := fun j => (candVerts m 0 j - cos Rstar * candC m j) / sin Rstar
noncomputable def candE2 (m : Fin 4) : Vec3 := cross (candC m) (candE1 m)
/-- `G = [e₁ e₂ c]` (columns). -/
noncomputable def candG (m : Fin 4) : M3 :=
  !![candE1 m 0, candE2 m 0, candC m 0; candE1 m 1, candE2 m 1, candC m 1; candE1 m 2, candE2 m 2, candC m 2]

lemma cosR_pos' : 0 < cos Rstar := cos_pos_of_mem_Ioo ⟨by linarith [Rstar_pos, pi_pos], Rstar_lt_pi_div_two⟩
lemma sinR_pos' : 0 < sin Rstar := sin_pos_of_pos_of_lt_pi Rstar_pos (by linarith [Rstar_lt_pi_div_two, pi_pos])

lemma candC_eq (m : Fin 4) : candC m = fun j => (1 / (2 * cos Rstar)) * candVerts m 0 j +
    (1 / (2 * cos Rstar)) * candVerts m 2 j := by
  funext j; unfold candC; ring
lemma candE1_eq (m : Fin 4) : candE1 m = fun j => (1 / (2 * sin Rstar)) * candVerts m 0 j +
    (-1 / (2 * sin Rstar)) * candVerts m 2 j := by
  funext j; unfold candE1 candC
  have := cosR_pos'.ne'; have := sinR_pos'.ne'
  field_simp; ring

lemma candC_unit (m : Fin 4) : dot (candC m) (candC m) = 1 := by
  rw [candC_eq, dot_lc2, candVerts_unit, candVerts_unit, (candVerts_diag m).1, dot_comm' (candVerts m 2),
    (candVerts_diag m).1]
  have := cosR_pos'.ne'; field_simp; ring
lemma candE1_unit (m : Fin 4) : dot (candE1 m) (candE1 m) = 1 := by
  rw [candE1_eq, dot_lc2, candVerts_unit, candVerts_unit, (candVerts_diag m).1, dot_comm' (candVerts m 2),
    (candVerts_diag m).1]
  have := sinR_pos'.ne'; field_simp; linear_combination (-4) * sin_sq_add_cos_sq Rstar
lemma candC_E1 (m : Fin 4) : dot (candC m) (candE1 m) = 0 := by
  rw [candC_eq, candE1_eq, dot_lc2, candVerts_unit, candVerts_unit, (candVerts_diag m).1,
    dot_comm' (candVerts m 2), (candVerts_diag m).1]
  ring

lemma orth_candG (m : Fin 4) : Orth (candG m) := by
  have h11 := candE1_unit m
  have h33 := candC_unit m
  have h31 := candC_E1 m
  have h22 : dot (candE2 m) (candE2 m) = 1 := by
    unfold candE2; rw [gram_cross, h33, h11, h31]; ring
  have h23 : dot (candE2 m) (candC m) = 0 := by unfold candE2; exact dot_cross_left _ _
  have h21 : dot (candE2 m) (candE1 m) = 0 := by unfold candE2; exact dot_cross_right _ _
  unfold dot at h11 h22 h33 h31 h23 h21
  unfold Orth; ext a b
  fin_cases a <;> fin_cases b <;>
    simp [candG, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | linear_combination h11 | linear_combination h22 | linear_combination h33 | linear_combination h31 | linear_combination h23 | linear_combination h21

/-! ### The C collar quantities -/

/-- Gauge label `q` ↦ candidate square (`n4_cand.txt`). -/
def gaugePerm : Fin 4 → Fin 4 := ![0, 2, 3, 1]

noncomputable def aqC : ℝ := -2290580237788923 / 2 ^ 51
noncomputable def bqC : ℝ := 2432206305123089 / 2 ^ 50
noncomputable def cqC : ℝ := 7550583086269051 / 2 ^ 53
/-- `ρ` of the collar: the binary64 number `0.15`. -/
noncomputable def rhoC : ℝ := 5404319552844595 / 2 ^ 55

noncomputable def QI : M3 := mRz aqC * mRy bqC * mRz cqC
noncomputable def FST (q : Fin 4) : M3 := QI * candG (gaugePerm q)
noncomputable def collarA (x : Fin 9 → ℝ) (K : Fin 4 → Fin 4) : M3 := FST 0 * mRzq (K 0) * (searchMat x 0)ᵀ
noncomputable def relRot (x : Fin 9 → ℝ) (K : Fin 4 → Fin 4) (q : Fin 4) : M3 :=
  collarA x K * searchMat x q * mRzq (K q) * (FST q)ᵀ

noncomputable def cosAng (M : M3) : ℝ := (M 0 0 + M 1 1 + M 2 2 - 1) * (1 / 2)
noncomputable def sinAng (M : M3) : ℝ :=
  √(((M 2 1 - M 1 2) * (1 / 2)) ^ 2 + ((M 0 2 - M 2 0) * (1 / 2)) ^ 2 + ((M 1 0 - M 0 1) * (1 / 2)) ^ 2)
noncomputable def angleOf (M : M3) : ℝ := arctan (sinAng M / cosAng M)

/-- The collar atom `k K` at a point. -/
def CollarK (x : Fin 9 → ℝ) (K : Fin 4 → Fin 4) : Prop :=
  (∀ q : Fin 4, q ≠ 0 → 0 < cosAng (relRot x K q)) ∧
    angleOf (relRot x K 1) ^ 2 + angleOf (relRot x K 2) ^ 2 + angleOf (relRot x K 3) ^ 2 ≤ rhoC ^ 2

/-- **The collar** (concrete; the `InCollar` of `ExactFacts`). -/
def InCollar (x : Fin 9 → ℝ) : Prop := ∃ K, CollarK x K

/-! ### Conjugation invariance -/

lemma cosAng_eq (M : M3) : cosAng M = (trace M - 1) / 2 := by
  unfold cosAng; rw [trace_fin_three]; ring

noncomputable def skw (M : M3) : M3 := M - Mᵀ

lemma sinAng_eq (M : M3) : sinAng M = √(trace ((skw M)ᵀ * skw M) / 8) := by
  unfold sinAng skw; congr 1
  simp [trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; ring

lemma cosAng_conj {Q : M3} (hQ : Orth Q) (M : M3) : cosAng (Qᵀ * M * Q) = cosAng M := by
  rw [cosAng_eq, cosAng_eq, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hQ.mul_tr, Matrix.mul_one]

lemma skw_conj (Q M : M3) : skw (Qᵀ * M * Q) = Qᵀ * skw M * Q := by
  unfold skw
  rw [transpose_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

lemma sinAng_conj {Q : M3} (hQ : Orth Q) (M : M3) : sinAng (Qᵀ * M * Q) = sinAng M := by
  rw [sinAng_eq, sinAng_eq, skw_conj]
  congr 2
  set S := skw M
  have : (Qᵀ * S * Q)ᵀ * (Qᵀ * S * Q) = Qᵀ * (Sᵀ * S) * Q := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQ.mul_tr, Matrix.one_mul]
  rw [this, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hQ.mul_tr, Matrix.mul_one]

lemma angleOf_conj {Q : M3} (hQ : Orth Q) (M : M3) : angleOf (Qᵀ * M * Q) = angleOf M := by
  unfold angleOf; rw [cosAng_conj hQ, sinAng_conj hQ]

/-! ### The handoff to the body frame -/

lemma orth_QI : Orth QI := ((orth_mRz _).mul (orth_mRy _)).mul (orth_mRz _)
lemma orth_FST (q : Fin 4) : Orth (FST q) := orth_QI.mul (orth_candG _)

/-- The body-frame rotations `Rp_q = QIᵀ R_q QI` of a collar point. -/
noncomputable def Rp (x : Fin 9 → ℝ) (K : Fin 4 → Fin 4) (q : Fin 4) : M3 := QIᵀ * relRot x K q * QI

/-- **Collar handoff.**  At a collar point the gauge frames are, after one orthogonal map `B`, the candidate frames
    perturbed by rotations `Rp_q` (`q = 1, 2, 3`; square 0 is matched exactly) with `cos > 0` and
    `Σ angle² ≤ ρ²`. -/
theorem collar_handoff {x : Fin 9 → ℝ} {K : Fin 4 → Fin 4} (h : CollarK x K) :
    ∃ B : M3, Orth B ∧ B * searchMat x 0 = candG 0 * mRzq (K 0) ∧
      (∀ q : Fin 4, B * searchMat x q * mRzq (K q) = Rp x K q * candG (gaugePerm q)) ∧
      (∀ q : Fin 4, Orth (Rp x K q)) ∧
      (∀ q : Fin 4, q ≠ 0 → 0 < cosAng (Rp x K q)) ∧
      angleOf (Rp x K 1) ^ 2 + angleOf (Rp x K 2) ^ 2 + angleOf (Rp x K 3) ^ 2 ≤ rhoC ^ 2 := by
  have hQ := orth_QI
  have hA : Orth (collarA x K) := ((orth_FST 0).mul (orth_mRzq _)).mul (orth_searchMat x 0).tr
  refine ⟨QIᵀ * collarA x K, hQ.tr.mul hA, ?_, fun q => ?_, fun q => ?_, fun q hq => ?_, ?_⟩
  · unfold collarA FST
    have h0 : gaugePerm 0 = 0 := rfl
    rw [h0]
    have h0' : (searchMat x 0)ᵀ * searchMat x 0 = 1 := orth_searchMat x 0
    have hQ' : QIᵀ * QI = 1 := hQ
    simp only [Matrix.mul_assoc]
    rw [h0', Matrix.mul_one, ← Matrix.mul_assoc QIᵀ QI, hQ', Matrix.one_mul]
  · unfold Rp relRot
    have hF : (FST q)ᵀ * (QI * candG (gaugePerm q)) = 1 := orth_FST q
    simp only [Matrix.mul_assoc]
    rw [hF, Matrix.mul_one]
  · unfold Rp relRot
    exact (hQ.tr.mul (((hA.mul (orth_searchMat x q)).mul (orth_mRzq _)).mul (orth_FST q).tr)).mul hQ
  · unfold Rp; rw [cosAng_conj hQ]; exact h.1 q hq
  · unfold Rp; rw [angleOf_conj hQ, angleOf_conj hQ, angleOf_conj hQ]; exact h.2

theorem inCollar_handoff {x : Fin 9 → ℝ} (h : InCollar x) : ∃ K : Fin 4 → Fin 4, CollarK x K ∧
    ∃ B : M3, Orth B ∧ B * searchMat x 0 = candG 0 * mRzq (K 0) ∧
      (∀ q : Fin 4, B * searchMat x q * mRzq (K q) = Rp x K q * candG (gaugePerm q)) ∧
      (∀ q : Fin 4, Orth (Rp x K q)) ∧
      (∀ q : Fin 4, q ≠ 0 → 0 < cosAng (Rp x K q)) ∧
      angleOf (Rp x K 1) ^ 2 + angleOf (Rp x K 2) ^ 2 + angleOf (Rp x K 3) ^ 2 ≤ rhoC ^ 2 := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK, collar_handoff hK⟩

end FourSqExact
