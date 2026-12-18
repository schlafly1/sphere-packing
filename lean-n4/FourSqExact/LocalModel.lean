/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Rodrigues
import FourSqExact.Local
import FourSqExact.CandPacking

/-! # Four squares, exact optimality: concrete local model, wedge soundness, and collar-to-local reduction

Instantiates the abstract `LocalModel` and `LocalReduction` of `Local.lean` concretely, matching
`n4-exact/local/n4shell_check.c`, `n4-exact/center/center_iv.py`, and `n4-exact/n4_cand.txt` one-to-one:

* `candSq q := sqOfVerts (candData q)` is the exact candidate square `q`, with vertices `candVerts q`
  and exact frame `candG q` (`candG_mulVec_canonS`, `sameSquare_of_mat_eq`).
* `candNormal q e := cross (candVerts q e) (candVerts q (e + 1))` is the unnormalized inward edge normal of
  `center_iv.py`; it is a positive scalar multiple `(KR / qR)` of `(candSq q).normal (sOf Rstar) (tOf Rstar) (edgeToNorm e)`
  (`candNormal_eq_normal`).
* `contactSpecs : Fin 24 → ContactSpec` transcribes the 24 contacts of `center_iv.py` / `n4_cand.txt` (including
  interior edge points `t = 3/10, 7/10` on the full-edge pairs `(0, 2), (1, 3)` and `t = 0, 1/5` on the four
  sliding pairs), with `localE ω q = rodMat (ω_q)` (`localE ω 0 = 1`).
* `n4LocalModel : LocalModel` proves `wedge_sound`: at a local packing `Packing4At Rstar (localSq ω)`, if
  contact `m` is wedge-valid on a box containing `ω` then `0 ≤ h_m(ω)` (otherwise the boundary point `E_i P_m`
  of square `i` lies in the open interior of square `j`, contradicting `overlap_of_boundary`).
* `n4LocalReduction : LocalReduction n4LocalModel` uses `inCollar_handoff`, `rodrigues_log`, and the
  gauge-to-candidate relabeling `gaugePerm = (0, 2, 3, 1)`, and proves `ω = 0 ⇒ CongruentToVerts ... candVerts`.
* `local_of_shell_and_center` reduces the `local_` field of `ExactFacts InCollar` solely to the concrete shell
  certificate tree and center-ball uniqueness (no abstract `LocalModel` or `LocalReduction` hypotheses). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Matrix Cand

/-! ### Orthogonal action on vectors and regular squares -/

lemma dot_mulVec {M : M3} (hM : Orth M) (u v : Vec3) : dot (M.mulVec u) (M.mulVec v) = dot u v := by
  have h1 : dotProduct (M.mulVec u) (M.mulVec v) = dotProduct u ((Mᵀ * M).mulVec v) := by
    have hu : M.mulVec u = u ᵥ* Mᵀ := by rw [← Matrix.mulVec_transpose, transpose_transpose]
    rw [hu, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
  rw [hM, Matrix.one_mulVec] at h1
  simpa [dot, dotProduct, Fin.sum_univ_three] using h1

lemma so3_cross_mulVec {M : M3} (hM : SO3 M) (u v : Vec3) :
    cross (M.mulVec u) (M.mulVec v) = M.mulVec (cross u v) := by
  have hadj : ∀ a, dot (M.mulVec (stdE a)) (cross (M.mulVec u) (M.mulVec v)) =
      M.det * dot (stdE a) (cross u v) := by
    intro a; fin_cases a <;>
      simp [stdE, dot, cross, det_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have h1 : Mᵀ.mulVec (cross (M.mulVec u) (M.mulVec v)) = cross u v := by
    funext a
    have ha := hadj a
    rw [hM.2, one_mul] at ha
    have hl : (Mᵀ.mulVec (cross (M.mulVec u) (M.mulVec v))) a =
        dot (M.mulVec (stdE a)) (cross (M.mulVec u) (M.mulVec v)) := by
      fin_cases a <;> simp [stdE, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hr : cross u v a = dot (stdE a) (cross u v) := by
      fin_cases a <;> simp [stdE, dot]
    rw [hl, ha, ← hr]
  calc cross (M.mulVec u) (M.mulVec v)
      = (M * Mᵀ).mulVec (cross (M.mulVec u) (M.mulVec v)) := by rw [hM.1.mul_tr, Matrix.one_mulVec]
    _ = M.mulVec (Mᵀ.mulVec (cross (M.mulVec u) (M.mulVec v))) := by rw [Matrix.mulVec_mulVec]
    _ = M.mulVec (cross u v) := by rw [h1]

/-- Rotate a regular square by an orthogonal matrix. -/
def rotRegSq {M : M3} (hM : Orth M) (Q : RegSquare) : RegSquare where
  c := M.mulVec Q.c
  e₁ := M.mulVec Q.e₁
  e₂ := M.mulVec Q.e₂
  hc := by rw [dot_mulVec hM]; exact Q.hc
  h₁ := by rw [dot_mulVec hM]; exact Q.h₁
  h₂ := by rw [dot_mulVec hM]; exact Q.h₂
  hc₁ := by rw [dot_mulVec hM]; exact Q.hc₁
  hc₂ := by rw [dot_mulVec hM]; exact Q.hc₂
  h₁₂ := by rw [dot_mulVec hM]; exact Q.h₁₂

lemma rotRegSq_normal {M : M3} (hM : Orth M) (Q : RegSquare) (s t : ℝ) (k : Fin 4) :
    (rotRegSq hM Q).normal s t k = M.mulVec (Q.normal s t k) := by
  match k with
  | 0 => funext i; simp [normal_0, rotRegSq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 1 => funext i; simp [normal_1, rotRegSq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 2 => funext i; simp [normal_2, rotRegSq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 3 => funext i; simp [normal_3, rotRegSq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma mRzq_transpose (k : Fin 4) : (mRzq k)ᵀ = mRzq (-k) := by
  ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [mRzq, qcos, qsin]

/-! ### Exact candidate squares, frames, and inward edge normals -/

/-- The candidate regular square `q` (with vertices `candVerts q`). -/
noncomputable def candSq (q : Fin 4) : RegSquare := sqOfVerts (candData q)

lemma candSq_vert (q k : Fin 4) : vert (sOf Rstar) (tOf Rstar) (candSq q) k = candVerts q k :=
  vert_sqOfVerts (candData q) qR_pos tR_eq sR_eq k

/-- `cos R* = τ √τ` in `ℚ(√2, √τ)`. -/
lemma cosRstar_eq_tau : cos Rstar = tau * √tau := by
  have h1 : cos Rstar ^ 2 = (tau * √tau) ^ 2 := by
    rw [cos_Rstar_sq_tau, mul_pow, sqrtTau_sq]; linear_combination (1 - tau) * tau_sq
  have h2 : 0 ≤ tau * √tau := mul_nonneg tau_pos.le (sqrt_nonneg _)
  have := congrArg Real.sqrt h1
  rwa [sqrt_sq cosR_pos'.le, sqrt_sq h2] at this

lemma candE2_eq (q : Fin 4) :
    candE2 q = fun j => (candVerts q 1 j - cos Rstar * candC q j) / sin Rstar := by
  have hcross : cross (candVerts q 2) (candVerts q 0) =
      fun j => cos Rstar * (2 * candVerts q 1 j - candVerts q 0 j - candVerts q 2 j) := by
    have h0 : cross (candVerts 0 2) (candVerts 0 0) =
        fun j => cos Rstar * (2 * candVerts 0 1 j - candVerts 0 0 j - candVerts 0 2 j) := by
      funext j
      rw [cosRstar_eq_tau]
      fin_cases j
      · simp [candVerts, Cand.flip, V0, cross, a_eq, b_eq, c_eq, d_eq, e_eq]
        linear_combination (√2 * √tau * ((-3 * tau - 2) / 2)) * tau_sq
      · simp [candVerts, Cand.flip, V0, cross, a_eq, b_eq, c_eq, d_eq, e_eq]
        linear_combination (-(tau - tau ^ 2)) * sqrt2_sq + (-tau * (3 * tau ^ 2 + tau - 3)) * sqrtTau_sq +
          (-3 * tau ^ 2 + 2 * tau) * tau_sq
      · simp [candVerts, Cand.flip, V0, cross, a_eq, b_eq, c_eq, d_eq, e_eq]
        linear_combination (√2 * √tau * ((-3 * tau + 2) / 2)) * tau_sq
    fin_cases q
    · exact h0
    · funext j; have hj := congrFun h0 j; fin_cases j <;> simp [candVerts, Cand.flip, cross] at hj ⊢ <;> linarith
    · funext j; have hj := congrFun h0 j; fin_cases j <;> simp [candVerts, Cand.flip, cross] at hj ⊢ <;> linarith
    · funext j; have hj := congrFun h0 j; fin_cases j <;> simp [candVerts, Cand.flip, cross] at hj ⊢ <;> linarith
  have hc_ne := cosR_pos'.ne'; have hs_ne := sinR_pos'.ne'
  funext j
  have hce : candE2 q j = (1 / (2 * cos Rstar * sin Rstar)) * cross (candVerts q 2) (candVerts q 0) j := by
    unfold candE2 candE1 candC cross
    fin_cases j <;> simp <;> field_simp [hc_ne, hs_ne] <;> ring
  rw [hce, congrFun hcross j]
  unfold candC
  field_simp [hc_ne, hs_ne]; ring

/-- The four canonical square vertices at radius `R*`. -/
noncomputable def canonS : Fin 4 → Vec3 :=
  ![![sin Rstar, 0, cos Rstar], ![0, sin Rstar, cos Rstar],
    ![-sin Rstar, 0, cos Rstar], ![0, -sin Rstar, cos Rstar]]

lemma candG_mulVec_canonS (q k : Fin 4) : (candG q).mulVec (canonS k) = candVerts q k := by
  have hc_ne := cosR_pos'.ne'; have hs_ne := sinR_pos'.ne'
  funext j
  fin_cases k <;> fin_cases j
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; unfold candE1; field_simp [hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; unfold candE1; field_simp [hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; unfold candE1; field_simp [hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; rw [congrFun (candE2_eq q) 0]; field_simp [hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; rw [congrFun (candE2_eq q) 1]; field_simp [hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; rw [congrFun (candE2_eq q) 2]; field_simp [hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; unfold candE1 candC; field_simp [hc_ne, hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; unfold candE1 candC; field_simp [hc_ne, hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; unfold candE1 candC; field_simp [hc_ne, hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; rw [congrFun (candE2_eq q) 0, congrFun (candVerts_v3 q) 0]; unfold candC; field_simp [hc_ne, hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; rw [congrFun (candE2_eq q) 1, congrFun (candVerts_v3 q) 1]; unfold candC; field_simp [hc_ne, hs_ne]; ring
  · simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; rw [congrFun (candE2_eq q) 2, congrFun (candVerts_v3 q) 2]; unfold candC; field_simp [hc_ne, hs_ne]; ring

lemma candSq_c (q : Fin 4) : (candSq q).c = candC q := by
  funext j; simp [candSq, sqOfVerts, candC, CR]; ring

lemma candSq_e1 (q : Fin 4) : (candSq q).e₁ = fun j => (√2 / 2) * (candE1 q j - candE2 q j) := by
  have h0 := candG_mulVec_canonS q 0; have h1 := candG_mulVec_canonS q 1
  have h2ne : √2 ≠ 0 := sqrt2_ne; have hs_ne := sinR_pos'.ne'
  funext j
  have e0 : candVerts q 0 j = sin Rstar * candE1 q j + cos Rstar * candC q j := by
    rw [← congrFun h0 j]; fin_cases j <;> simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have e1 : candVerts q 1 j = sin Rstar * candE2 q j + cos Rstar * candC q j := by
    rw [← congrFun h1 j]; fin_cases j <;> simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  simp only [candSq, sqOfVerts, KR, e0, e1]
  field_simp [h2ne, hs_ne]; linear_combination (-sin Rstar * (candE1 q j - candE2 q j)) * sqrt2_sq

lemma candSq_e2 (q : Fin 4) : (candSq q).e₂ = fun j => (√2 / 2) * (candE1 q j + candE2 q j) := by
  have h1 := candG_mulVec_canonS q 1; have h2 := candG_mulVec_canonS q 2
  have h2ne : √2 ≠ 0 := sqrt2_ne; have hs_ne := sinR_pos'.ne'
  funext j
  have e1 : candVerts q 1 j = sin Rstar * candE2 q j + cos Rstar * candC q j := by
    rw [← congrFun h1 j]; fin_cases j <;> simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have e2 : candVerts q 2 j = -sin Rstar * candE1 q j + cos Rstar * candC q j := by
    rw [← congrFun h2 j]; fin_cases j <;> simp [candG, canonS, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  simp only [candSq, sqOfVerts, KR, e1, e2]
  field_simp [h2ne, hs_ne]; linear_combination (-sin Rstar * (candE1 q j + candE2 q j)) * sqrt2_sq

/-- If `B * searchMat x q = R * candG m * mRzq k`, then `B` sends `gaugeSquare x q` to `rotRegSq hR (candSq m)`. -/
lemma sameSquare_of_mat_eq {B R : M3} (hR : Orth R) {x : Fin 9 → ℝ} {q m k : Fin 4}
    (heq : B * searchMat x q = R * candG m * mRzq k) :
    SameSquare B.mulVec (gaugeSquare x q) (rotRegSq hR (candSq m)) := by
  have hmv : ∀ v, B.mulVec ((searchFrame x q).app v) = R.mulVec ((candG m).mulVec ((mRzq k).mulVec v)) := by
    intro v
    rw [searchMat_mulVec, Matrix.mulVec_mulVec, heq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hz : (rotZ (π / 4)).app ez = ez := by funext j; fin_cases j <;> simp [rotZ, ez]
  have hx : (rotZ (π / 4)).app ex = ![√2 / 2, √2 / 2, 0] := by
    funext j; fin_cases j <;> simp [rotZ, ex, cos_pi_div_four, sin_pi_div_four]
  have hy : (rotZ (π / 4)).app ey = ![-(√2 / 2), √2 / 2, 0] := by
    funext j; fin_cases j <;> simp [rotZ, ey, cos_pi_div_four, sin_pi_div_four]
  have hGz : (candG m).mulVec ez = (candSq m).c := by
    rw [candSq_c]; funext j; fin_cases j <;> simp [candG, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hGp : (candG m).mulVec ![√2 / 2, √2 / 2, 0] = (candSq m).e₂ := by
    rw [candSq_e2]; funext j; fin_cases j <;> simp [candG, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hGm : (candG m).mulVec ![-(√2 / 2), √2 / 2, 0] = fun j => -(candSq m).e₁ j := by
    rw [candSq_e1]; funext j; fin_cases j <;> simp [candG, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hGpp : (candG m).mulVec ![-(√2 / 2), -(√2 / 2), 0] = fun j => -(candSq m).e₂ j := by
    rw [candSq_e2]; funext j; fin_cases j <;> simp [candG, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hGmm : (candG m).mulVec ![√2 / 2, -(√2 / 2), 0] = (candSq m).e₁ := by
    rw [candSq_e1]; funext j; fin_cases j <;> simp [candG, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hneg : ∀ v : Vec3, R.mulVec (fun j => -v j) = fun j => -R.mulVec v j := by
    intro v; funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hc : B.mulVec (gaugeSquare x q).c = (rotRegSq hR (candSq m)).c := by
    change B.mulVec ((searchFrame x q).app ((rotZ (π / 4)).app ez)) = R.mulVec (candSq m).c
    rw [hz, hmv, show (mRzq k).mulVec ez = ez by
      funext j; fin_cases k <;> fin_cases j <;> simp [mRzq, qcos, qsin, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three], hGz]
  have he1_eq : B.mulVec (gaugeSquare x q).e₁ = R.mulVec ((candG m).mulVec ((mRzq k).mulVec ![√2 / 2, √2 / 2, 0])) := by
    change B.mulVec ((searchFrame x q).app ((rotZ (π / 4)).app ex)) = _; rw [hx, hmv]
  have he2_eq : B.mulVec (gaugeSquare x q).e₂ = R.mulVec ((candG m).mulVec ((mRzq k).mulVec ![-(√2 / 2), √2 / 2, 0])) := by
    change B.mulVec ((searchFrame x q).app ((rotZ (π / 4)).app ey)) = _; rw [hy, hmv]
  match k with
  | 0 =>
    have m1 : (mRzq 0).mulVec ![√2 / 2, √2 / 2, 0] = ![√2 / 2, √2 / 2, 0] := by
      funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have m2 : (mRzq 0).mulVec ![-(√2 / 2), √2 / 2, 0] = ![-(√2 / 2), √2 / 2, 0] := by
      funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨hc.symm, -1, 1, Or.inr rfl, Or.inl rfl, Or.inr ⟨?_, ?_⟩⟩
    · rw [he2_eq, m2, hGm, hneg]; funext j; simp [rotRegSq]
    · rw [he1_eq, m1, hGp]; funext j; simp [rotRegSq]
  | 1 =>
    have m1 : (mRzq 1).mulVec ![√2 / 2, √2 / 2, 0] = ![-(√2 / 2), √2 / 2, 0] := by
      funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have m2 : (mRzq 1).mulVec ![-(√2 / 2), √2 / 2, 0] = ![-(√2 / 2), -(√2 / 2), 0] := by
      funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨hc.symm, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl ⟨?_, ?_⟩⟩
    · rw [he1_eq, m1, hGm, hneg]; funext j; simp [rotRegSq]
    · rw [he2_eq, m2, hGpp, hneg]; funext j; simp [rotRegSq]
  | 2 =>
    have m1 : (mRzq 2).mulVec ![√2 / 2, √2 / 2, 0] = ![-(√2 / 2), -(√2 / 2), 0] := by
      funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have m2 : (mRzq 2).mulVec ![-(√2 / 2), √2 / 2, 0] = ![√2 / 2, -(√2 / 2), 0] := by
      funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨hc.symm, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr ⟨?_, ?_⟩⟩
    · rw [he2_eq, m2, hGmm]; funext j; simp [rotRegSq]
    · rw [he1_eq, m1, hGpp, hneg]; funext j; simp [rotRegSq]
  | 3 =>
    have m1 : (mRzq 3).mulVec ![√2 / 2, √2 / 2, 0] = ![√2 / 2, -(√2 / 2), 0] := by
      funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have m2 : (mRzq 3).mulVec ![-(√2 / 2), √2 / 2, 0] = ![√2 / 2, √2 / 2, 0] := by
      funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨hc.symm, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl ⟨?_, ?_⟩⟩
    · rw [he1_eq, m1, hGmm]; funext j; simp [rotRegSq]
    · rw [he2_eq, m2, hGp]; funext j; simp [rotRegSq]

/-- Unnormalized inward edge normal `v_e × v_{e+1}` of candidate square `q` (`center_iv.py`). -/
noncomputable def candNormal (q e : Fin 4) : Vec3 := cross (candVerts q e) (candVerts q (e + 1))

/-- Bijection from cyclic edge index `e` to `RegSquare.normal` index of `candSq`. -/
def edgeToNorm : Fin 4 → Fin 4 := ![3, 0, 2, 1]

lemma edgeToNorm_bijective : Function.Bijective edgeToNorm := by decide

lemma candNormal_eq_normal (q e : Fin 4) :
    candNormal q e = fun j => (KR / qR) * (candSq q).normal (sOf Rstar) (tOf Rstar) (edgeToNorm e) j := by
  have hS : candNormal q e = (candG q).mulVec (cross (canonS e) (canonS (e + 1))) := by
    unfold candNormal
    rw [← candG_mulVec_canonS q e, ← candG_mulVec_canonS q (e + 1), so3_cross_mulVec (so3_candG q)]
  rw [hS]
  have h2ne : √2 ≠ 0 := sqrt2_ne; have hqne : qR ≠ 0 := qR_pos.ne'
  have hc := candSq_c q; have he1 := candSq_e1 q; have he2 := candSq_e2 q
  funext j
  have h2sq : √2 ^ 2 = 2 := sqrt2_sq
  match e with
  | 0 =>
    rw [show edgeToNorm 0 = 3 by rfl, normal_3, hc, he2, sR_eq, tR_eq, CR, KR]
    fin_cases j <;> (simp [candG, canonS, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [hqne, h2ne]; rw [h2sq]; ring)
  | 1 =>
    rw [show edgeToNorm 1 = 0 by rfl, normal_0, hc, he1, sR_eq, tR_eq, CR, KR]
    fin_cases j <;> (simp [candG, canonS, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [hqne, h2ne]; rw [h2sq]; ring)
  | 2 =>
    rw [show edgeToNorm 2 = 2 by rfl, normal_2, hc, he2, sR_eq, tR_eq, CR, KR]
    fin_cases j <;> (simp [candG, canonS, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [hqne, h2ne]; rw [h2sq]; ring)
  | 3 =>
    rw [show edgeToNorm 3 = 1 by rfl, normal_1, hc, he1, sR_eq, tR_eq, CR, KR]
    fin_cases j <;> (simp [candG, canonS, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [hqne, h2ne]; rw [h2sq]; ring)

/-! ### The 24 contacts of `n4_cand.txt` / `center_iv.py` / `n4shell_check.c` -/

/-- Specification of one contact: point `(1 − t) v_A + t v_B` on square `i` against edge `e` of square `j`. -/
structure ContactSpec where
  i : Fin 4
  j : Fin 4
  e : Fin 4
  A : Fin 4
  B : Fin 4
  t : ℝ
  hij : i ≠ j
  ht0 : 0 ≤ t
  ht1 : t ≤ 1

/-- The exact 24 contacts in the order of `n4_cand.txt` and `center_iv.py`. -/
noncomputable def contactSpecs : Fin 24 → ContactSpec :=
  ![⟨0, 1, 2, 2, 3, 0, by decide, by norm_num, by norm_num⟩,
    ⟨0, 1, 2, 2, 3, 1 / 5, by decide, by norm_num, by norm_num⟩,
    ⟨0, 2, 3, 3, 0, 3 / 10, by decide, by norm_num, by norm_num⟩,
    ⟨0, 2, 3, 3, 0, 7 / 10, by decide, by norm_num, by norm_num⟩,
    ⟨0, 3, 0, 1, 0, 0, by decide, by norm_num, by norm_num⟩,
    ⟨0, 3, 0, 1, 0, 1 / 5, by decide, by norm_num, by norm_num⟩,
    ⟨1, 0, 2, 2, 3, 0, by decide, by norm_num, by norm_num⟩,
    ⟨1, 0, 2, 2, 3, 1 / 5, by decide, by norm_num, by norm_num⟩,
    ⟨1, 2, 0, 1, 0, 0, by decide, by norm_num, by norm_num⟩,
    ⟨1, 2, 0, 1, 0, 1 / 5, by decide, by norm_num, by norm_num⟩,
    ⟨1, 3, 3, 3, 0, 3 / 10, by decide, by norm_num, by norm_num⟩,
    ⟨1, 3, 3, 3, 0, 7 / 10, by decide, by norm_num, by norm_num⟩,
    ⟨2, 0, 3, 3, 0, 3 / 10, by decide, by norm_num, by norm_num⟩,
    ⟨2, 0, 3, 3, 0, 7 / 10, by decide, by norm_num, by norm_num⟩,
    ⟨2, 1, 0, 1, 0, 0, by decide, by norm_num, by norm_num⟩,
    ⟨2, 1, 0, 1, 0, 1 / 5, by decide, by norm_num, by norm_num⟩,
    ⟨2, 3, 2, 2, 3, 0, by decide, by norm_num, by norm_num⟩,
    ⟨2, 3, 2, 2, 3, 1 / 5, by decide, by norm_num, by norm_num⟩,
    ⟨3, 0, 0, 1, 0, 0, by decide, by norm_num, by norm_num⟩,
    ⟨3, 0, 0, 1, 0, 1 / 5, by decide, by norm_num, by norm_num⟩,
    ⟨3, 1, 3, 3, 0, 3 / 10, by decide, by norm_num, by norm_num⟩,
    ⟨3, 1, 3, 3, 0, 7 / 10, by decide, by norm_num, by norm_num⟩,
    ⟨3, 2, 2, 2, 3, 0, by decide, by norm_num, by norm_num⟩,
    ⟨3, 2, 2, 2, 3, 1 / 5, by decide, by norm_num, by norm_num⟩]

/-- The three edges of square `j` other than `e`. -/
def otherEdge (e : Fin 4) (o : Fin 3) : Fin 4 :=
  match e, o with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2

lemma edge_cases (e ee : Fin 4) : ee = e ∨ ∃ o : Fin 3, otherEdge e o = ee := by
  fin_cases e <;> fin_cases ee <;> decide

/-- Contact point `P_m` of contact `m`. -/
noncomputable def contactP (m : Fin 24) : Vec3 :=
  let c := contactSpecs m
  fun k => (1 - c.t) * candVerts c.i c.A k + c.t * candVerts c.i c.B k

/-- Primary inward normal `n_m` of contact `m`. -/
noncomputable def contactN (m : Fin 24) : Vec3 :=
  let c := contactSpecs m
  candNormal c.j c.e

/-- The three other inward normals `O_{m, o}` of contact `m`. -/
noncomputable def contactO (m : Fin 24) (o : Fin 3) : Vec3 :=
  let c := contactSpecs m
  candNormal c.j (otherEdge c.e o)

/-- Every vertex of `candSq q` lies in its closed cone. -/
lemma candVerts_closed (q v k : Fin 4) :
    0 ≤ dot ((candSq q).normal (sOf Rstar) (tOf Rstar) k) (candVerts q v) := by
  rw [← candSq_vert q v]
  have hs := sOf_pos Rstar_pos Rstar_lt_pi_div_two
  have ht := tOf_pos Rstar
  have hq : 0 < √(1 + sOf Rstar ^ 2) := qR_pos
  have hv : vert (sOf Rstar) (tOf Rstar) (candSq q) v =
      fun j => (tOf Rstar / √(1 + sOf Rstar ^ 2)) * (candSq q).c j +
        (sOf Rstar * sgn₁ v / √(1 + sOf Rstar ^ 2)) * (candSq q).e₁ j +
        (sOf Rstar * sgn₂ v / √(1 + sOf Rstar ^ 2)) * (candSq q).e₂ j := by
    funext j; unfold vert; ring
  have hc := (candSq q).hc; have h1 := (candSq q).h₁; have h2 := (candSq q).h₂
  have hc1 := (candSq q).hc₁; have hc2 := (candSq q).hc₂; have h12 := (candSq q).h₁₂
  have h1c : dot (candSq q).e₁ (candSq q).c = 0 := by rw [dot_comm']; exact hc1
  have h2c : dot (candSq q).e₂ (candSq q).c = 0 := by rw [dot_comm']; exact hc2
  have h21 : dot (candSq q).e₂ (candSq q).e₁ = 0 := by rw [dot_comm']; exact h12
  have hlin : ∀ (a b : ℝ) (u : Vec3),
      dot (fun j => a * (candSq q).c j + b * u j) (vert (sOf Rstar) (tOf Rstar) (candSq q) v) =
        (a * tOf Rstar * dot (candSq q).c (candSq q).c +
          a * sOf Rstar * sgn₁ v * dot (candSq q).c (candSq q).e₁ +
          a * sOf Rstar * sgn₂ v * dot (candSq q).c (candSq q).e₂ +
          b * tOf Rstar * dot u (candSq q).c +
          b * sOf Rstar * sgn₁ v * dot u (candSq q).e₁ +
          b * sOf Rstar * sgn₂ v * dot u (candSq q).e₂) / √(1 + sOf Rstar ^ 2) := by
    intro a b u; rw [hv]; unfold dot; ring
  have hst0 : 0 ≤ sOf Rstar * tOf Rstar := mul_nonneg hs.le ht.le
  match k with
  | 0 =>
    rw [normal_0, hlin, hc, hc1, hc2, h1c, h1, h12]
    apply div_nonneg _ hq.le
    fin_cases v <;> simp [sgn₁, sgn₂] <;> linarith
  | 1 =>
    rw [normal_1, hlin, hc, hc1, hc2, h1c, h1, h12]
    apply div_nonneg _ hq.le
    fin_cases v <;> simp [sgn₁, sgn₂] <;> linarith
  | 2 =>
    rw [normal_2, hlin, hc, hc1, hc2, h2c, h21, h2]
    apply div_nonneg _ hq.le
    fin_cases v <;> simp [sgn₁, sgn₂] <;> linarith
  | 3 =>
    rw [normal_3, hlin, hc, hc1, hc2, h2c, h21, h2]
    apply div_nonneg _ hq.le
    fin_cases v <;> simp [sgn₁, sgn₂] <;> linarith

/-- Every contact point `P_m` lies in the closed cone of candidate square `i`. -/
lemma contactP_closed (m : Fin 24) (k : Fin 4) :
    0 ≤ dot ((candSq (contactSpecs m).i).normal (sOf Rstar) (tOf Rstar) k) (contactP m) := by
  set c := contactSpecs m
  have h1 := candVerts_closed c.i c.A k
  have h2 := candVerts_closed c.i c.B k
  have hlin : dot ((candSq c.i).normal (sOf Rstar) (tOf Rstar) k) (contactP m) =
      (1 - c.t) * dot ((candSq c.i).normal (sOf Rstar) (tOf Rstar) k) (candVerts c.i c.A) +
      c.t * dot ((candSq c.i).normal (sOf Rstar) (tOf Rstar) k) (candVerts c.i c.B) := by
    unfold contactP dot; ring
  rw [hlin]
  have := mul_nonneg (sub_nonneg.2 c.ht1) h1
  have := mul_nonneg c.ht0 h2
  linarith

/-! ### Local body-frame perturbations and concrete `LocalModel` -/

/-- The 3-vector slice `ω_q` for square `q ∈ {1, 2, 3}`. -/
def omegaBlock (ω : Fin 9 → ℝ) : Fin 4 → Vec3
  | 0 => 0
  | 1 => ![ω 0, ω 1, ω 2]
  | 2 => ![ω 3, ω 4, ω 5]
  | 3 => ![ω 6, ω 7, ω 8]

lemma nsq_eq_blocks (ω : Fin 9 → ℝ) :
    nsq ω = dot (omegaBlock ω 1) (omegaBlock ω 1) +
      dot (omegaBlock ω 2) (omegaBlock ω 2) + dot (omegaBlock ω 3) (omegaBlock ω 3) := by
  unfold nsq dot omegaBlock
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp; ring

/-- The local perturbation matrix `E_q(ω) = exp([ω_q]×)` (`E_0 = 1`). -/
noncomputable def localE (ω : Fin 9 → ℝ) (q : Fin 4) : M3 := rodMat (omegaBlock ω q)

lemma localE_zero_sq (ω : Fin 9 → ℝ) : localE ω 0 = 1 := rodMat_zero
lemma localE_so3 (ω : Fin 9 → ℝ) (q : Fin 4) : SO3 (localE ω q) := rodMat_so3 _

/-- The locally perturbed candidate squares `E_q(ω) · candSq q`. -/
noncomputable def localSq (ω : Fin 9 → ℝ) (q : Fin 4) : RegSquare :=
  rotRegSq (localE_so3 ω q).1 (candSq q)

/-- The concrete contact function `h_m(ω) = −(E_j n_m) · (E_i P_m)` of `n4shell_check.c` and `center_iv.py`. -/
noncomputable def contactH (m : Fin 24) (ω : Fin 9 → ℝ) : ℝ :=
  -dot ((localE ω (contactSpecs m).j).mulVec (contactN m))
    ((localE ω (contactSpecs m).i).mulVec (contactP m))

/-- Concrete wedge validity on a box `B`: all three other inward normals of square `j` are strictly positive on `E_i P_m`. -/
def contactWedge (B : Box) (m : Fin 24) : Prop :=
  ∀ ω, B.Mem ω → ∀ o : Fin 3,
    0 < dot ((localE ω (contactSpecs m).j).mulVec (contactO m o))
      ((localE ω (contactSpecs m).i).mulVec (contactP m))

/-- **Wedge soundness.**  If contact `m` is wedge-valid on `B` and `ω ∈ B` is a local packing, then `0 ≤ h_m(ω)`. -/
theorem n4_wedge_sound (B : Box) (m : Fin 24) (ω : Fin 9 → ℝ)
    (hw : contactWedge B m) (hω : B.Mem ω) (hP : Packing4At Rstar (localSq ω)) :
    0 ≤ contactH m ω := by
  by_contra hlt
  have hneg : contactH m ω < 0 := lt_of_not_ge hlt
  set c := contactSpecs m
  set p : Vec3 := (localE ω c.i).mulVec (contactP m)
  have hpos_e : 0 < dot ((localE ω c.j).mulVec (candNormal c.j c.e)) p := by
    unfold contactH contactN at hneg; linarith
  have hpos_all : ∀ ee : Fin 4, 0 < dot ((localE ω c.j).mulVec (candNormal c.j ee)) p := by
    intro ee
    rcases edge_cases c.e ee with rfl | ⟨o, rfl⟩
    · exact hpos_e
    · exact hw ω hω o
  have hp_int : p ∈ (localSq ω c.j).interior (sOf Rstar) (tOf Rstar) := by
    show ∀ k, 0 < dot ((localSq ω c.j).normal (sOf Rstar) (tOf Rstar) k) p
    intro k
    obtain ⟨ee, hee⟩ := edgeToNorm_bijective.2 k
    have hpe := hpos_all ee
    have hnm := candNormal_eq_normal c.j ee
    rw [hee] at hnm
    have hmul : (localE ω c.j).mulVec (candNormal c.j ee) =
        fun a => (KR / qR) * ((localE ω c.j).mulVec ((candSq c.j).normal (sOf Rstar) (tOf Rstar) k)) a := by
      rw [hnm]; funext a; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hmul, dot_smul_left, ← rotRegSq_normal (localE_so3 ω c.j).1] at hpe
    have hkq : 0 < KR / qR := div_pos KR_pos qR_pos
    exact pos_of_mul_pos_right hpe hkq.le
  have hp_cl : ∀ k, 0 ≤ dot ((localSq ω c.i).normal (sOf Rstar) (tOf Rstar) k) p := by
    intro k
    rw [localSq, rotRegSq_normal, dot_mulVec (localE_so3 ω c.i).1]
    exact contactP_closed m k
  obtain ⟨y, hy1, hy2⟩ := overlap_of_boundary (sOf_pos Rstar_pos Rstar_lt_pi_div_two) hp_cl hp_int
  exact hP c.i c.j c.hij y hy1 hy2

/-- **The concrete local model** matching `n4shell_check.c` and `center_iv.py`. -/
noncomputable def n4LocalModel : LocalModel where
  Pack ω := Packing4At Rstar (localSq ω)
  h := contactH
  wedge := contactWedge
  wedge_sound := n4_wedge_sound

/-! ### Concrete collar-to-local reduction -/

lemma gaugePerm_bijective : Function.Bijective gaugePerm := by decide

lemma localSq_zero_congr : CongruentToVerts (sOf Rstar) (tOf Rstar) (localSq 0) candVerts := by
  refine ⟨id, fun _ _ => rfl, Equiv.refl _, fun _ => Equiv.refl _, fun q k => ?_⟩
  have hE0 : localE 0 q = 1 := by
    unfold localE
    rw [show omegaBlock 0 q = 0 by fin_cases q <;> funext j <;> fin_cases j <;> simp [omegaBlock]]
    exact rodMat_zero
  have hrot1 : ∀ {M : M3} (hM : Orth M), M = 1 → ∀ Q : RegSquare, rotRegSq hM Q = Q := by
    intro M hM hM1 Q; subst hM1; cases Q; simp [rotRegSq]
  have hsq0 : localSq 0 q = candSq q := hrot1 (localE_so3 0 q).1 hE0 (candSq q)
  simp only [id_eq, Equiv.refl_apply, hsq0]
  exact (candSq_vert q k).symm

/-- Helper for `n4LocalReduction` with opaque rotation matrices `R₁, R₂, R₃`. -/
lemma localReduction_of_handoff {x : Fin 9 → ℝ} {K : Fin 4 → Fin 4} {B R1 R2 R3 : M3}
    (hP : Packing4At Rstar (gaugeSquare x))
    (hB : Orth B) (hR1 : SO3 R1) (hR2 : SO3 R2) (hR3 : SO3 R3)
    (hB0 : B * searchMat x 0 = candG 0 * mRzq (K 0))
    (hB1 : B * searchMat x 1 * mRzq (K 1) = R1 * candG (gaugePerm 1))
    (hB2 : B * searchMat x 2 * mRzq (K 2) = R2 * candG (gaugePerm 2))
    (hB3 : B * searchMat x 3 * mRzq (K 3) = R3 * candG (gaugePerm 3))
    (hc1 : 0 < cosAng R1) (hc2 : 0 < cosAng R2) (hc3 : 0 < cosAng R3)
    (hsum : angleOf R1 ^ 2 + angleOf R2 ^ 2 + angleOf R3 ^ 2 ≤ rhoC ^ 2) :
    ∃ ω, nsq ω ≤ rhoC ^ 2 ∧ n4LocalModel.Pack ω ∧
      (ω = 0 → CongruentToVerts (sOf Rstar) (tOf Rstar) (gaugeSquare x) candVerts) := by
  have hlog : ∀ R : M3, SO3 R → 0 < cosAng R → ∃ w : Vec3, dot w w = angleOf R ^ 2 ∧ rodMat w = R := by
    intro R hR hc
    obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := rodrigues_log hR (lt_trans (by norm_num : (-1 : ℝ) < 0) hc)
    have hnorm := rodrigues_log_norm hR hc hw1 hw2
    refine ⟨w, ?_, hw2⟩
    have := sq_sqrt (dot_nonneg w)
    rw [hnorm] at this
    exact this.symm
  obtain ⟨w1, hw1n, hw1r⟩ := hlog R3 hR3 hc3
  obtain ⟨w2, hw2n, hw2r⟩ := hlog R1 hR1 hc1
  obtain ⟨w3, hw3n, hw3r⟩ := hlog R2 hR2 hc2
  obtain ⟨ω, hωdef⟩ : ∃ ω : Fin 9 → ℝ, ω = ![w1 0, w1 1, w1 2, w2 0, w2 1, w2 2, w3 0, w3 1, w3 2] := ⟨_, rfl⟩
  have hblk1 : omegaBlock ω 1 = w1 := by rw [hωdef]; funext j; fin_cases j <;> simp [omegaBlock]
  have hblk2 : omegaBlock ω 2 = w2 := by rw [hωdef]; funext j; fin_cases j <;> simp [omegaBlock]
  have hblk3 : omegaBlock ω 3 = w3 := by rw [hωdef]; funext j; fin_cases j <;> simp [omegaBlock]
  have hnsq : nsq ω ≤ rhoC ^ 2 := by
    rw [nsq_eq_blocks, hblk1, hblk2, hblk3, hw1n, hw2n, hw3n]
    linarith
  have hE1 : localE ω 1 = R3 := by unfold localE; rw [hblk1, hw1r]
  have hE2 : localE ω 2 = R1 := by unfold localE; rw [hblk2, hw2r]
  have hE3 : localE ω 3 = R2 := by unfold localE; rw [hblk3, hw3r]
  have hq0 : SameSquare B.mulVec (gaugeSquare x 0) (localSq ω 0) := by
    have heq : B * searchMat x 0 = localE ω 0 * candG 0 * mRzq (K 0) := by
      rw [localE_zero_sq, Matrix.one_mul]; exact hB0
    exact sameSquare_of_mat_eq (localE_so3 ω 0).1 heq
  have hq1 : SameSquare B.mulVec (gaugeSquare x 1) (localSq ω 2) := by
    have hm1 : B * searchMat x 1 = localE ω 2 * candG 2 * mRzq (-K 1) := by
      rw [hE2, ← mRzq_transpose]
      calc B * searchMat x 1 = (B * searchMat x 1 * mRzq (K 1)) * (mRzq (K 1))ᵀ := by
            rw [Matrix.mul_assoc, (orth_mRzq _).mul_tr, Matrix.mul_one]
        _ = R1 * candG 2 * (mRzq (K 1))ᵀ := by rw [hB1, show gaugePerm 1 = 2 from rfl]
    exact sameSquare_of_mat_eq (localE_so3 ω 2).1 hm1
  have hq2 : SameSquare B.mulVec (gaugeSquare x 2) (localSq ω 3) := by
    have hm2 : B * searchMat x 2 = localE ω 3 * candG 3 * mRzq (-K 2) := by
      rw [hE3, ← mRzq_transpose]
      calc B * searchMat x 2 = (B * searchMat x 2 * mRzq (K 2)) * (mRzq (K 2))ᵀ := by
            rw [Matrix.mul_assoc, (orth_mRzq _).mul_tr, Matrix.mul_one]
        _ = R2 * candG 3 * (mRzq (K 2))ᵀ := by rw [hB2, show gaugePerm 2 = 3 from rfl]
    exact sameSquare_of_mat_eq (localE_so3 ω 3).1 hm2
  have hq3 : SameSquare B.mulVec (gaugeSquare x 3) (localSq ω 1) := by
    have hm3 : B * searchMat x 3 = localE ω 1 * candG 1 * mRzq (-K 3) := by
      rw [hE1, ← mRzq_transpose]
      calc B * searchMat x 3 = (B * searchMat x 3 * mRzq (K 3)) * (mRzq (K 3))ᵀ := by
            rw [Matrix.mul_assoc, (orth_mRzq _).mul_tr, Matrix.mul_one]
        _ = R3 * candG 1 * (mRzq (K 3))ᵀ := by rw [hB3, show gaugePerm 3 = 1 from rfl]
    exact sameSquare_of_mat_eq (localE_so3 ω 1).1 hm3
  have hFC : FrameCongruent (gaugeSquare x) (localSq ω) := by
    refine ⟨B.mulVec, dot_mulVec hB, permOf gaugePerm gaugePerm_bijective, fun q => ?_⟩
    simp only [permOf, Equiv.ofBijective_apply]
    match q with
    | 0 => rw [show gaugePerm 0 = 0 from rfl]; exact hq0
    | 1 => rw [show gaugePerm 1 = 2 from rfl]; exact hq1
    | 2 => rw [show gaugePerm 2 = 3 from rfl]; exact hq2
    | 3 => rw [show gaugePerm 3 = 1 from rfl]; exact hq3
  exact ⟨ω, hnsq, isPacking4_of_frameCongruent hFC hP, fun hω0 => by
    rw [hω0] at hFC
    exact congruentToVerts_of_frameCongruent hFC localSq_zero_congr⟩

section
attribute [local irreducible] Rp

/-- **Concrete collar-to-local reduction.**  Every collar point that is a packing at `R*` maps to a body-frame
    perturbation `ω` with `|ω|₂ ≤ ρ` that is a local packing, and `ω = 0` forces congruence to `candVerts`. -/
theorem n4LocalReduction : LocalReduction n4LocalModel := by
  constructor
  intro x hx hP
  obtain ⟨K, hK⟩ := hx
  obtain ⟨B, hB, hB0, hBq, _, hcos, hsum⟩ := collar_handoff hK
  exact localReduction_of_handoff hP hB (so3_Rp x K 1) (so3_Rp x K 2) (so3_Rp x K 3)
    hB0 (hBq 1) (hBq 2) (hBq 3)
    (hcos 1 (by decide)) (hcos 2 (by decide)) (hcos 3 (by decide)) hsum
end

/-- **The concrete `local_` field from the shell tree and center-ball uniqueness** (no abstract `LocalModel` or
    `LocalReduction` hypotheses). -/
theorem local_of_shell_and_center {ρin ρout : ℝ} (hout : rhoC ≤ ρout) (t : LTree)
    (ht : t.Valid n4LocalModel ρin ρout (shellBox ρout))
    (hcenter : ∀ ω, n4LocalModel.Pack ω → nsq ω ≤ ρin ^ 2 → ω = 0) :
    ∀ x, InCollar x → Packing4At Rstar (gaugeSquare x) →
      CongruentToVerts (sOf Rstar) (tOf Rstar) (gaugeSquare x) candVerts :=
  local_of_certificates n4LocalReduction hout t ht hcenter

end FourSqExact
