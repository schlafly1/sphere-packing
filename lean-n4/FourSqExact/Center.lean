/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.RodriguesTaylor
import FourSqExact.CenterData

/-! # Four squares, exact optimality: center-ball uniqueness (`hcenter`)

Proves unconditionally (standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `native_decide`)
that every local packing `n4LocalModel.Pack ω` inside the center ball `nsq ω ≤ rhoIn ^ 2` with
`rhoIn = 53 / 2500 = 0.0212` satisfies `ω = 0`. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Matrix Cand CenterData

/-- Center-ball radius `ρ_in = 53 / 2500 = 0.0212`, matching the shell inner radius. -/
noncomputable def rhoIn : ℝ := 53 / 2500

lemma rhoIn_pos : 0 < rhoIn := by unfold rhoIn; norm_num

/-! ### Section 1: Evaluation of `KInt` in `ℝ` and enclosure soundness -/

namespace CenterData

/-- Exact evaluation of `KInt` in `ℝ`, with `u = √2` and `w = √τ`. -/
noncomputable def KInt.eval (a : KInt) : ℝ :=
  let u := √2
  let w := √tau
  (a.c0 : ℝ) + (a.c1 : ℝ) * w + (a.c2 : ℝ) * tau + (a.c3 : ℝ) * (w * tau) +
  (a.c4 : ℝ) * u + (a.c5 : ℝ) * (u * w) + (a.c6 : ℝ) * (u * tau) + (a.c7 : ℝ) * (u * (w * tau))

lemma KInt.eval_zero : KInt.zero.eval = 0 := by simp [KInt.eval, KInt.zero]

lemma KInt.eval_add (a b : KInt) : (a.add b).eval = a.eval + b.eval := by
  simp only [KInt.eval, KInt.add, Int.cast_add]; ring

lemma KInt.eval_sub (a b : KInt) : (a.sub b).eval = a.eval - b.eval := by
  simp only [KInt.eval, KInt.sub, Int.cast_sub]; ring

lemma KInt.eval_neg (a : KInt) : a.neg.eval = -a.eval := by
  simp only [KInt.eval, KInt.neg, Int.cast_neg]; ring

lemma KInt.eval_smul (s : ℤ) (a : KInt) : (a.smul s).eval = (s : ℝ) * a.eval := by
  simp only [KInt.eval, KInt.smul, Int.cast_mul]; ring

lemma KInt.eval_mul (a b : KInt) : (a.mul b).eval = a.eval * b.eval := by
  set u := √2; set w := √tau
  have hu : u ^ 2 - 2 = 0 := by linarith [sqrt2_sq]
  have hw : w ^ 2 - tau = 0 := by linarith [sqrtTau_sq]
  have ht : tau ^ 2 - (1 - tau) = 0 := by linarith [tau_sq]
  have hpol : a.eval * b.eval - (a.mul b).eval = 0 := by
    simp only [KInt.eval, KInt.mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring_nf
    linear_combination
      ((a.c4 : ℝ) * b.c4 + (a.c4 : ℝ) * b.c5 * w + (a.c4 : ℝ) * b.c6 * tau + (a.c4 : ℝ) * b.c7 * w * tau +
       (a.c5 : ℝ) * b.c4 * w + (a.c5 : ℝ) * b.c5 * w ^ 2 + (a.c5 : ℝ) * b.c6 * w * tau + (a.c5 : ℝ) * b.c7 * w ^ 2 * tau +
       (a.c6 : ℝ) * b.c4 * tau + (a.c6 : ℝ) * b.c5 * w * tau + (a.c6 : ℝ) * b.c6 * tau ^ 2 + (a.c6 : ℝ) * b.c7 * w * tau ^ 2 +
       (a.c7 : ℝ) * b.c4 * w * tau + (a.c7 : ℝ) * b.c5 * w ^ 2 * tau + (a.c7 : ℝ) * b.c6 * w * tau ^ 2 + (a.c7 : ℝ) * b.c7 * w ^ 2 * tau ^ 2) * hu +
      (((a.c1 : ℝ) * b.c1 + (a.c1 : ℝ) * b.c3 * tau + (a.c3 : ℝ) * b.c1 * tau + (a.c3 : ℝ) * b.c3 * tau ^ 2 +
        2 * ((a.c5 : ℝ) * b.c5 + (a.c5 : ℝ) * b.c7 * tau + (a.c7 : ℝ) * b.c5 * tau + (a.c7 : ℝ) * b.c7 * tau ^ 2)) +
       u * ((a.c1 : ℝ) * b.c5 + (a.c5 : ℝ) * b.c1 + ((a.c1 : ℝ) * b.c7 + (a.c3 : ℝ) * b.c5 + (a.c5 : ℝ) * b.c3 + (a.c7 : ℝ) * b.c1) * tau +
            ((a.c3 : ℝ) * b.c7 + (a.c7 : ℝ) * b.c3) * tau ^ 2)) * hw +
      (((a.c1 : ℝ) * b.c3 + (a.c2 : ℝ) * b.c2 + (a.c3 : ℝ) * b.c1 + 2 * ((a.c5 : ℝ) * b.c7 + (a.c6 : ℝ) * b.c6 + (a.c7 : ℝ) * b.c5)) +
       w * ((a.c2 : ℝ) * b.c3 + (a.c3 : ℝ) * b.c2 + 2 * ((a.c6 : ℝ) * b.c7 + (a.c7 : ℝ) * b.c6)) +
       (tau - 1) * ((a.c3 : ℝ) * b.c3 + 2 * (a.c7 : ℝ) * b.c7) +
       u * (((a.c1 : ℝ) * b.c7 + (a.c2 : ℝ) * b.c6 + (a.c3 : ℝ) * b.c5 + (a.c5 : ℝ) * b.c3 + (a.c6 : ℝ) * b.c2 + (a.c7 : ℝ) * b.c1) +
            w * ((a.c2 : ℝ) * b.c7 + (a.c3 : ℝ) * b.c6 + (a.c6 : ℝ) * b.c3 + (a.c7 : ℝ) * b.c2) +
            (tau - 1) * ((a.c3 : ℝ) * b.c7 + (a.c7 : ℝ) * b.c3))) * ht
  linarith

lemma KInt.eval_isZero {a : KInt} (h : a.isZero = true) : a.eval = 0 := by
  simp only [KInt.isZero, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  simp [KInt.eval, h0, h1, h2, h3, h4, h5, h6, h7]

lemma KInt.eval_mulF (a b : KInt) : (a.mulF b).eval = a.eval * b.eval := by
  unfold KInt.mulF
  by_cases ha : a.isZero = true
  · simp [ha, KInt.eval_zero, KInt.eval_isZero ha]
  · by_cases hb : b.isZero = true
    · simp [ha, hb, KInt.eval_zero, KInt.eval_isZero hb]
    · simp [ha, hb, KInt.eval_mul]

lemma KInt.eval_mulW2 (a : KInt) : a.mulW2.eval = tau * a.eval := by
  simp only [KInt.eval, KInt.mulW2, Int.cast_sub]
  have ht : tau ^ 2 - (1 - tau) = 0 := by linarith [tau_sq]
  linear_combination
    -(((a.c2 : ℝ) + (a.c3 : ℝ) * √tau + (a.c6 : ℝ) * √2 + (a.c7 : ℝ) * (√2 * √tau)) * ht)

private lemma sqrt2_bounds : (14142135623 : ℝ) / 10 ^ 10 ≤ √2 ∧ √2 ≤ (14142135624 : ℝ) / 10 ^ 10 := by
  constructor
  · rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142135623 / 10 ^ 10)]
    exact sqrt_le_sqrt (by norm_num)
  · rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142135624 / 10 ^ 10)]
    exact sqrt_le_sqrt (by norm_num)

private lemma tau_bounds : (6180339887 : ℝ) / 10 ^ 10 ≤ tau ∧ tau ≤ (6180339888 : ℝ) / 10 ^ 10 := by
  have h5lo : (22360679774 : ℝ) / 10 ^ 10 ≤ √5 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 22360679774 / 10 ^ 10)]
    exact sqrt_le_sqrt (by norm_num)
  have h5hi : √5 ≤ (22360679776 : ℝ) / 10 ^ 10 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 22360679776 / 10 ^ 10)]
    exact sqrt_le_sqrt (by norm_num)
  unfold tau; constructor <;> linarith

private lemma sqrtTau_bounds : (7861513777 : ℝ) / 10 ^ 10 ≤ √tau ∧ √tau ≤ (7861513778 : ℝ) / 10 ^ 10 := by
  obtain ⟨htlo, hthi⟩ := tau_bounds
  constructor
  · rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 7861513777 / 10 ^ 10)]
    exact sqrt_le_sqrt (by linarith)
  · rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 7861513778 / 10 ^ 10)]
    exact sqrt_le_sqrt (by linarith)

private lemma mul_iv_bounds {x y : ℝ} {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) : a * c ≤ x * y ∧ x * y ≤ b * d :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),
   mul_le_mul hx.2 hy.2 (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))⟩

private lemma enclTerm_sound (v lo hi : ℤ) (x : ℝ)
    (hx : (lo : ℝ) / 10 ^ 10 ≤ x ∧ x ≤ (hi : ℝ) / 10 ^ 10) :
    ((enclTerm v lo hi).1 : ℝ) / 10 ^ 10 ≤ (v : ℝ) * x ∧
      (v : ℝ) * x ≤ ((enclTerm v lo hi).2 : ℝ) / 10 ^ 10 := by
  unfold enclTerm
  split_ifs with hv
  · have hv' : (0 : ℝ) ≤ (v : ℝ) := Int.cast_nonneg hv
    simp only [Int.cast_mul]
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.1 hv'
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.2 hv'
  · have hv' : (v : ℝ) ≤ 0 := Int.cast_nonpos.2 (le_of_not_ge hv)
    simp only [Int.cast_mul]
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hx.2 hv'
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hx.1 hv'

lemma KInt.encl_sound (a : KInt) :
    ((a.encl.1 : ℝ) / 10 ^ 10) ≤ a.eval ∧ a.eval ≤ ((a.encl.2 : ℝ) / 10 ^ 10) := by
  have h0 : (10000000000 : ℝ) / 10 ^ 10 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (10000000000 : ℝ) / 10 ^ 10 := by norm_num
  have h1 := sqrtTau_bounds
  have h2 := tau_bounds
  have h3 : (4858682716 : ℝ) / 10 ^ 10 ≤ √tau * tau ∧ √tau * tau ≤ (4858682719 : ℝ) / 10 ^ 10 := by
    have hm := mul_iv_bounds (by norm_num) (by norm_num) h1 h2
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have h4 := sqrt2_bounds
  have h5 : (11117859403 : ℝ) / 10 ^ 10 ≤ √2 * √tau ∧ √2 * √tau ≤ (11117859406 : ℝ) / 10 ^ 10 := by
    have hm := mul_iv_bounds (by norm_num) (by norm_num) h4 h1
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have h6 : (8740320487 : ℝ) / 10 ^ 10 ≤ √2 * tau ∧ √2 * tau ≤ (8740320490 : ℝ) / 10 ^ 10 := by
    have hm := mul_iv_bounds (by norm_num) (by norm_num) h4 h2
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have h7 : (6871214991 : ℝ) / 10 ^ 10 ≤ √2 * (√tau * tau) ∧ √2 * (√tau * tau) ≤ (6871214997 : ℝ) / 10 ^ 10 := by
    have hm := mul_iv_bounds (by norm_num) (by norm_num) h4 h3
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have e0 := enclTerm_sound a.c0 10000000000 10000000000 1 h0
  have e1 := enclTerm_sound a.c1 7861513777 7861513778 (√tau) h1
  have e2 := enclTerm_sound a.c2 6180339887 6180339888 tau h2
  have e3 := enclTerm_sound a.c3 4858682716 4858682719 (√tau * tau) h3
  have e4 := enclTerm_sound a.c4 14142135623 14142135624 (√2) h4
  have e5 := enclTerm_sound a.c5 11117859403 11117859406 (√2 * √tau) h5
  have e6 := enclTerm_sound a.c6 8740320487 8740320490 (√2 * tau) h6
  have e7 := enclTerm_sound a.c7 6871214991 6871214997 (√2 * (√tau * tau)) h7
  simp only [KInt.encl, KInt.eval, Int.cast_add, add_div]
  constructor
  · linarith [e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1]
  · linarith [e0.2, e1.2, e2.2, e3.2, e4.2, e5.2, e6.2, e7.2]

end CenterData

lemma eval_sum24 (f : Fin 24 → KInt) : (sum24 f).eval = ∑ m : Fin 24, (f m).eval := by
  simp [sum24, KInt.eval_add, Fin.sum_univ_succ]; ring

lemma sum9I_cast (f : Fin 9 → ℤ) : ((sum9I f : ℤ) : ℝ) = ∑ i : Fin 9, (f i : ℝ) := by
  simp [sum9I, Fin.sum_univ_succ]; ring

lemma sum24I_cast (f : Fin 24 → ℤ) : ((sum24I f : ℤ) : ℝ) = ∑ m : Fin 24, (f m : ℝ) := by
  simp [sum24I, Fin.sum_univ_succ]; ring

/-! ### Section 2: Exact bridge to `candVerts`, `candNormal`, `contactP`, `contactN`, `J` -/

noncomputable def kVecEval (v : KVec3) : Vec3 := fun i => (kVGet v i).eval

lemma kDot_eval (u v : KVec3) : (kDot u v).eval = dot (kVecEval u) (kVecEval v) := by
  simp [kDot, kVecEval, kVGet, dot, KInt.eval_add, KInt.eval_mul]; ring

lemma kDotF_eval (u v : KVec3) : (kDotF u v).eval = dot (kVecEval u) (kVecEval v) := by
  simp [kDotF, kVecEval, kVGet, dot, KInt.eval_add, KInt.eval_mulF]; ring

lemma kCross_eval (u v : KVec3) : kVecEval (kCross u v) = cross (kVecEval u) (kVecEval v) := by
  funext i; fin_cases i <;>
    simp [kVecEval, kCross, kVGet, cross, KInt.eval_sub, KInt.eval_mul]

lemma kVAdd_eval (u v : KVec3) : kVecEval (kVAdd u v) = kVecEval u + kVecEval v := by
  funext i; fin_cases i <;>
    simp [kVecEval, kVAdd, kVGet, KInt.eval_add, Pi.add_apply]

private lemma two_a_eq : 2 * Cand.a = √2 * tau := by
  unfold Cand.a; field_simp [sqrt2_ne]; linear_combination -tau * sqrt2_sq
private lemma two_b_eq : 2 * Cand.b = 2 * √tau := by unfold Cand.b; ring
private lemma two_c_eq : 2 * Cand.c = 2 * √2 - √2 * tau := by unfold Cand.c; ring
private lemma two_d_eq : 2 * Cand.d = 2 * √2 - 3 * (√2 * tau) := by unfold Cand.d; ring
private lemma two_e_eq : 2 * Cand.e = -2 * √tau + 4 * (√tau * tau) := by
  unfold Cand.e
  have h1 : 2 * (2 - 3 * tau) = (-2 + 4 * tau) * tau := by linear_combination -4 * tau_sq
  have hw := sqrtTau_ne
  have hsq := sqrtTau_sq
  field_simp [hw]
  linear_combination h1 - (-2 + 4 * tau) * hsq

lemma candVertsKI_eval (q k : Fin 4) :
    kVecEval (candVertsKI q k) = fun j => 2 * candVerts q k j := by
  funext j
  fin_cases q <;> fin_cases k <;> fin_cases j <;>
    simp [kVecEval, candVertsKI, kVGet, KInt.eval, KInt.neg, candVerts, Cand.flip, V0] <;>
    linarith [two_a_eq, two_b_eq, two_c_eq, two_d_eq, two_e_eq]

lemma candNormalKI_eval (q e : Fin 4) :
    kVecEval (candNormalKI q e) = fun j => 4 * candNormal q e j := by
  unfold candNormalKI candNormal
  rw [kCross_eval, candVertsKI_eval, candVertsKI_eval]
  funext j; fin_cases j <;> simp [cross] <;> ring

lemma specsI_match (m : Fin 24) :
    (specsI m).i = (contactSpecs m).i ∧
    (specsI m).j = (contactSpecs m).j ∧
    (specsI m).e = (contactSpecs m).e ∧
    (specsI m).A = (contactSpecs m).A ∧
    (specsI m).B = (contactSpecs m).B ∧
    ((specsI m).t10 : ℝ) / 10 = (contactSpecs m).t := by
  fin_cases m <;> simp [specsI, contactSpecs] <;> norm_num

lemma otherEdgeI_eq (e : Fin 4) (o : Fin 3) : otherEdgeI e o = otherEdge e o := by
  fin_cases e <;> fin_cases o <;> decide

lemma contactPKI_eval (m : Fin 24) :
    kVecEval (contactPKI m) = fun j => 20 * contactP m j := by
  obtain ⟨hi, _, _, hA, hB, ht⟩ := specsI_match m
  funext j
  have hvA := congrFun (candVertsKI_eval (specsI m).i (specsI m).A) j
  have hvB := congrFun (candVertsKI_eval (specsI m).i (specsI m).B) j
  simp only [kVecEval, contactPKI] at hvA hvB ⊢
  fin_cases j <;>
    (simp only [kVGet, KInt.eval_add, KInt.eval_smul, Int.cast_sub, Int.cast_ofNat] at hvA hvB ⊢
     rw [hvA, hvB, hi, hA, hB]
     unfold contactP; rw [← ht]; ring)

lemma contactPKI_tbl_eval (m : Fin 24) :
    kVecEval (contactPKI_tbl m) = fun j => 20 * contactP m j := by
  rw [← contactPKI_tbl_eq m]; exact contactPKI_eval m

lemma contactNKI_eval (m : Fin 24) :
    kVecEval (contactNKI m) = fun j => 4 * contactN m j := by
  obtain ⟨_, hj, he, _, _, _⟩ := specsI_match m
  unfold contactNKI contactN
  rw [candNormalKI_eval, hj, he]

lemma contactNKI_tbl_eval (m : Fin 24) :
    kVecEval (contactNKI_tbl m) = fun j => 4 * contactN m j := by
  rw [← contactNKI_tbl_eq m]; exact contactNKI_eval m

lemma contact_dot_zero (m : Fin 24) : dot (contactN m) (contactP m) = 0 := by
  have h := congrArg KInt.eval (contact_dot_zero_ok m)
  rw [kDot_eval, contactNKI_eval, contactPKI_eval, KInt.eval_zero] at h
  have hscale : dot (fun j => 4 * contactN m j) (fun j => 20 * contactP m j) =
      80 * dot (contactN m) (contactP m) := by unfold dot; ring
  rw [hscale] at h; linarith

/-! ### Section 3: Exact multipliers `lamR`, Jacobian `J_R`, and first-order equilibrium -/

noncomputable def lamR (m : Fin 24) : ℝ := (lamKI m).eval / 79000
noncomputable def J_R (m : Fin 24) (a : Fin 9) : ℝ := (J_KI m a).eval / 80

lemma eval_lamMulF (m : Fin 24) (x : KInt) :
    (lamMulF m x).eval = (lamKI m).eval * x.eval := by
  unfold lamMulF lamKI; dsimp only
  split_ifs with h1 h2
  · rw [KInt.eval_smul]; simp [KInt.eval]
  · rw [KInt.eval_smul]; simp [KInt.eval]
  · rw [KInt.eval_add, KInt.eval_smul, KInt.eval_smul, KInt.eval_mulW2]; simp [KInt.eval]; ring

lemma jt_lam_zero (ω : Fin 9 → ℝ) :
    ∑ m : Fin 24, lamR m * (∑ a : Fin 9, J_R m a * ω a) = 0 := by
  have hswap : ∑ m : Fin 24, lamR m * (∑ a : Fin 9, J_R m a * ω a) =
      ∑ a : Fin 9, (∑ m : Fin 24, lamR m * J_R m a) * ω a := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hswap]
  apply Finset.sum_eq_zero; intro a _
  have h0 : ∑ m : Fin 24, lamR m * J_R m a = 0 := by
    have hk := congrArg KInt.eval (jt_lam_zero_ok a)
    rw [eval_sum24, KInt.eval_zero] at hk
    have hsc : ∑ m : Fin 24, lamR m * J_R m a =
        (∑ m : Fin 24, ((lamKI m).mul (J_KI m a)).eval) / (79000 * 80) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro m _
      rw [KInt.eval_mul]; unfold lamR J_R; ring
    rw [hsc, hk, zero_div]
  rw [h0, zero_mul]

/-! ### Section 4: Exact Taylor expansion identities (`tay1`, `tay2`, `tay3`, `M_R`, `C_R`) -/

/-- Basis skew-symmetric matrices `hat e₀, hat e₁, hat e₂`. -/
def basisMat (c : Nat) : M3 :=
  match c with
  | 0 => hat ex
  | 1 => hat ey
  | _ => hat ez

lemma hatBasis_eval (c : Nat) (v : KVec3) :
    kVecEval (hatBasis c v) = (basisMat c).mulVec (kVecEval v) := by
  match c with
  | 0 =>
    funext i; fin_cases i <;>
      simp [kVecEval, hatBasis, basisMat, hat, ex, kVGet, KInt.eval_zero, KInt.eval_neg,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 1 =>
    funext i; fin_cases i <;>
      simp [kVecEval, hatBasis, basisMat, hat, ey, kVGet, KInt.eval_zero, KInt.eval_neg,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | c + 2 =>
    funext i; fin_cases i <;>
      simp [kVecEval, hatBasis, basisMat, hat, ez, kVGet, KInt.eval_zero, KInt.eval_neg,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma hat_omegaBlock_eq (ω : Fin 9 → ℝ) (q : Fin 4) :
    hat (omegaBlock ω q) = ∑ a : Fin 9, if blkOf a = q then ω a • basisMat (a.val % 3) else 0 := by
  fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hat, omegaBlock, basisMat, ex, ey, ez, blkOf, Fin.sum_univ_succ]

lemma hat_omegaBlock_mulVec (ω : Fin 9 → ℝ) (q : Fin 4) (v : Vec3) :
    (hat (omegaBlock ω q)).mulVec v =
      ∑ a : Fin 9, if blkOf a = q then ω a • (basisMat (a.val % 3)).mulVec v else 0 := by
  rw [hat_omegaBlock_eq, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl; intro a _
  split_ifs <;> simp [Matrix.smul_mulVec]

private lemma dot_sum_left {ι : Type*} [Fintype ι] (f : ι → Vec3) (v : Vec3) :
    dot (∑ a, f a) v = ∑ a, dot (f a) v := by
  unfold dot
  simp only [Finset.sum_apply, Finset.sum_mul, Finset.sum_add_distrib]

private lemma dot_sum_right {ι : Type*} [Fintype ι] (u : Vec3) (f : ι → Vec3) :
    dot u (∑ a, f a) = ∑ a, dot u (f a) := by
  unfold dot
  simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]

private lemma dot_smul_left' (s : ℝ) (u v : Vec3) : dot (s • u) v = s * dot u v := by
  simp [dot, Pi.smul_apply]; ring

private lemma dot_smul_right' (s : ℝ) (u v : Vec3) : dot u (s • v) = s * dot u v := by
  simp [dot, Pi.smul_apply]; ring

private lemma dot_zero_left' (v : Vec3) : dot (0 : Vec3) v = 0 := by simp [dot]
private lemma dot_zero_right' (u : Vec3) : dot u (0 : Vec3) = 0 := by simp [dot]

private lemma mulVec_sum' {ι : Type*} [Fintype ι] (M : M3) (f : ι → Vec3) :
    M.mulVec (∑ a, f a) = ∑ a, M.mulVec (f a) := by
  funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum, Fin.sum_univ_three]
  simp only [Finset.sum_add_distrib]

private lemma mulVec_ite_smul (M : M3) (p : Prop) [Decidable p] (s : ℝ) (v : Vec3) :
    M.mulVec (if p then s • v else 0) = if p then s • M.mulVec v else 0 := by
  split_ifs <;> simp [Matrix.mulVec_smul]

lemma tay1_eq_J (m : Fin 24) (ω : Fin 9 → ℝ) :
    tay1 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) =
      ∑ a : Fin 9, J_R m a * ω a := by
  obtain ⟨hi, hj, _, _, _, _⟩ := specsI_match m
  have h1 : ∀ (w n P : Vec3), dot ((hat w).mulVec n) P = -dot w (cross P n) := by
    intro w n P; simp [hat, dot, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have h2 : ∀ (w n P : Vec3), dot n ((hat w).mulVec P) = dot w (cross P n) := by
    intro w n P; simp [hat, dot, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  unfold tay1
  rw [h1, h2]
  have hcr : kVecEval (kCross (contactPKI m) (contactNKI m)) =
      fun k => 80 * cross (contactP m) (contactN m) k := by
    rw [kCross_eval, contactPKI_eval, contactNKI_eval]
    funext k; fin_cases k <;> simp [cross] <;> ring
  have hJ : ∀ a : Fin 9, J_R m a =
      (if blkOf a = (specsI m).j then cross (contactP m) (contactN m) ⟨a.val % 3, by omega⟩ else 0) -
      (if blkOf a = (specsI m).i then cross (contactP m) (contactN m) ⟨a.val % 3, by omega⟩ else 0) := by
    intro a
    unfold J_R J_KI; dsimp only
    have hv := congrFun hcr ⟨a.val % 3, by omega⟩
    simp only [kVecEval] at hv
    by_cases hbi : blkOf a = (specsI m).i <;> by_cases hbj : blkOf a = (specsI m).j <;>
      simp [hbi, hbj, specsI_ne m, (specsI_ne m).symm, KInt.eval_add, KInt.eval_neg, KInt.eval_zero, hv] <;> ring
  have hdot_blk : ∀ (q : Fin 4) (u : Vec3),
      dot (omegaBlock ω q) u = ∑ a : Fin 9, (if blkOf a = q then u ⟨a.val % 3, by omega⟩ else 0) * ω a := by
    intro q u; fin_cases q <;> simp [omegaBlock, dot, blkOf, Fin.sum_univ_succ] <;> ring
  rw [← hi, ← hj]
  have lhs_eq : -(-dot (omegaBlock ω (specsI m).j) (cross (contactP m) (contactN m)) +
      dot (omegaBlock ω (specsI m).i) (cross (contactP m) (contactN m))) =
      dot (omegaBlock ω (specsI m).j) (cross (contactP m) (contactN m)) -
      dot (omegaBlock ω (specsI m).i) (cross (contactP m) (contactN m)) := by ring
  rw [lhs_eq, hdot_blk, hdot_blk, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [hJ a]; ring

private lemma hat2_expand (ω : Fin 9 → ℝ) (q : Fin 4) (v : Vec3) :
    (hat (omegaBlock ω q) * hat (omegaBlock ω q)).mulVec v =
      ∑ a : Fin 9, ∑ b : Fin 9,
        if blkOf a = q ∧ blkOf b = q then
          (ω a * ω b) • (basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec v)
        else 0 := by
  rw [← Matrix.mulVec_mulVec, hat_omegaBlock_mulVec]
  apply Finset.sum_congr rfl; intro a _
  by_cases ha : blkOf a = q
  · simp only [ha, ↓reduceIte, true_and]
    rw [hat_omegaBlock_mulVec, mulVec_sum', Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [mulVec_ite_smul]
    split_ifs <;> simp [smul_smul]
  · simp [ha]

private lemma hat3_expand (ω : Fin 9 → ℝ) (q : Fin 4) (v : Vec3) :
    (hat (omegaBlock ω q) * hat (omegaBlock ω q) * hat (omegaBlock ω q)).mulVec v =
      ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
        if blkOf a = q ∧ blkOf b = q ∧ blkOf c = q then
          (ω a * ω b * ω c) •
            (basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec ((basisMat (c.val % 3)).mulVec v))
        else 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hat_omegaBlock_mulVec]
  apply Finset.sum_congr rfl; intro a _
  by_cases ha : blkOf a = q
  · simp only [ha, ↓reduceIte, true_and]
    rw [hat2_expand, mulVec_sum', Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [mulVec_sum', Finset.smul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [mulVec_ite_smul]
    split_ifs <;> simp [smul_smul, mul_assoc]
  · simp [ha]

private lemma sum2_symm (f : Fin 9 → Fin 9 → ℝ) (ω : Fin 9 → ℝ) :
    ∑ a : Fin 9, ∑ b : Fin 9, f a b * ω a * ω b =
      ∑ a : Fin 9, ∑ b : Fin 9, f b a * ω a * ω b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _; ring

private lemma sum3_swap_bc (f : Fin 9 → Fin 9 → Fin 9 → ℝ) (ω : Fin 9 → ℝ) :
    ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, f a b c * ω a * ω b * ω c =
      ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, f a c b * ω a * ω b * ω c := by
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _; ring

private lemma sum3_swap_ab (f : Fin 9 → Fin 9 → Fin 9 → ℝ) (ω : Fin 9 → ℝ) :
    ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, f a b c * ω a * ω b * ω c =
      ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, f b a c * ω a * ω b * ω c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _; ring

lemma tay2_eq_T2 (m : Fin 24) (ω : Fin 9 → ℝ) :
    tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) =
      ∑ a : Fin 9, ∑ b : Fin 9,
        ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b).eval / 320) * ω a * ω b := by
  obtain ⟨hi, hj, _, _, _, _⟩ := specsI_match m
  set s := specsI m
  set n := contactN m; set P := contactP m
  set nK := contactNKI_tbl m; set PK := contactPKI_tbl m
  have hnK : kVecEval nK = fun k => 4 * n k := contactNKI_tbl_eval m
  have hPK : kVecEval PK = fun k => 20 * P k := contactPKI_tbl_eval m
  have hsc : ∀ (M1 M2 : M3), dot (M1.mulVec (kVecEval nK)) (M2.mulVec (kVecEval PK)) =
      80 * dot (M1.mulVec n) (M2.mulVec P) := by
    intro M1 M2; rw [hnK, hPK]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  set f1 : Fin 9 → Fin 9 → ℝ := fun a b =>
    if blkOf a = s.j ∧ blkOf b = s.j then
      dot ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec n)) P else 0
  set f2 : Fin 9 → Fin 9 → ℝ := fun a b =>
    if blkOf a = s.j ∧ blkOf b = s.i then
      dot ((basisMat (a.val % 3)).mulVec n) ((basisMat (b.val % 3)).mulVec P) else 0
  set f3 : Fin 9 → Fin 9 → ℝ := fun a b =>
    if blkOf a = s.i ∧ blkOf b = s.i then
      dot n ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec P)) else 0
  have ht1 : dot ((hat (omegaBlock ω s.j) * hat (omegaBlock ω s.j)).mulVec n) P =
      ∑ a : Fin 9, ∑ b : Fin 9, f1 a b * ω a * ω b := by
    rw [hat2_expand, dot_sum_left]
    apply Finset.sum_congr rfl; intro a _
    rw [dot_sum_left]
    apply Finset.sum_congr rfl; intro b _
    simp only [f1]; split_ifs <;> simp [dot_smul_left', dot_zero_left', mul_assoc, mul_comm, mul_left_comm]
  have ht2 : dot ((hat (omegaBlock ω s.j)).mulVec n) ((hat (omegaBlock ω s.i)).mulVec P) =
      ∑ a : Fin 9, ∑ b : Fin 9, f2 a b * ω a * ω b := by
    rw [hat_omegaBlock_mulVec, dot_sum_left]
    apply Finset.sum_congr rfl; intro a _
    rw [hat_omegaBlock_mulVec, dot_sum_right]
    apply Finset.sum_congr rfl; intro b _
    simp only [f2]
    by_cases ha : blkOf a = s.j <;> by_cases hb : blkOf b = s.i <;>
      simp [ha, hb, dot_smul_left', dot_smul_right', dot_zero_left', dot_zero_right']; ring
  have ht3 : dot n ((hat (omegaBlock ω s.i) * hat (omegaBlock ω s.i)).mulVec P) =
      ∑ a : Fin 9, ∑ b : Fin 9, f3 a b * ω a * ω b := by
    rw [hat2_expand, dot_sum_right]
    apply Finset.sum_congr rfl; intro a _
    rw [dot_sum_right]
    apply Finset.sum_congr rfl; intro b _
    simp only [f3]; split_ifs <;> simp [dot_smul_right', dot_zero_right', mul_assoc, mul_comm, mul_left_comm]
  have hT2 : ∀ a b : Fin 9, (T2_F s nK PK a b).eval =
      -(80 * (f1 a b + f1 b a + 2 * (f2 a b + f2 b a) + (f3 a b + f3 b a))) := by
    intro a b
    unfold T2_F; dsimp only
    rw [KInt.eval_neg, KInt.eval_add, KInt.eval_add, KInt.eval_smul, KInt.eval_add]
    have e1 : (if (decide (blkOf a = s.j) && decide (blkOf b = s.j)) = true then
        kDotF (kVAdd (hatBasis (a.val % 3) (hatBasis (b.val % 3) nK))
                     (hatBasis (b.val % 3) (hatBasis (a.val % 3) nK))) PK else KInt.zero).eval =
        80 * (f1 a b + f1 b a) := by
      simp only [f1, Bool.and_eq_true, decide_eq_true_eq]
      by_cases h : blkOf a = s.j ∧ blkOf b = s.j
      · have h' : blkOf b = s.j ∧ blkOf a = s.j := ⟨h.2, h.1⟩
        simp only [h.1, h.2, and_self, ↓reduceIte]
        rw [kDotF_eval, kVAdd_eval, hatBasis_eval, hatBasis_eval, hatBasis_eval, hatBasis_eval]
        have h1 := hsc (basisMat (a.val % 3) * basisMat (b.val % 3)) 1
        have h2 := hsc (basisMat (b.val % 3) * basisMat (a.val % 3)) 1
        simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h1 h2
        have hadd : dot ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec (kVecEval nK)) +
            (basisMat (b.val % 3)).mulVec ((basisMat (a.val % 3)).mulVec (kVecEval nK))) (kVecEval PK) =
            dot ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec (kVecEval nK))) (kVecEval PK) +
            dot ((basisMat (b.val % 3)).mulVec ((basisMat (a.val % 3)).mulVec (kVecEval nK))) (kVecEval PK) := by
          simp [dot, Pi.add_apply]; ring
        rw [hadd, h1, h2]; ring
      · have h' : ¬(blkOf b = s.j ∧ blkOf a = s.j) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h', KInt.eval_zero]
    have e2a : (if (decide (blkOf a = s.j) && decide (blkOf b = s.i)) = true then
        kDotF (hatBasis (a.val % 3) nK) (hatBasis (b.val % 3) PK) else KInt.zero).eval = 80 * f2 a b := by
      simp only [f2, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with h
      · rw [kDotF_eval, hatBasis_eval, hatBasis_eval, hsc]
      · simp [KInt.eval_zero]
    have e2b : (if (decide (blkOf b = s.j) && decide (blkOf a = s.i)) = true then
        kDotF (hatBasis (b.val % 3) nK) (hatBasis (a.val % 3) PK) else KInt.zero).eval = 80 * f2 b a := by
      simp only [f2, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with h
      · rw [kDotF_eval, hatBasis_eval, hatBasis_eval, hsc]
      · simp [KInt.eval_zero]
    have e3 : (if (decide (blkOf a = s.i) && decide (blkOf b = s.i)) = true then
        kDotF nK (kVAdd (hatBasis (a.val % 3) (hatBasis (b.val % 3) PK))
                        (hatBasis (b.val % 3) (hatBasis (a.val % 3) PK))) else KInt.zero).eval =
        80 * (f3 a b + f3 b a) := by
      simp only [f3, Bool.and_eq_true, decide_eq_true_eq]
      by_cases h : blkOf a = s.i ∧ blkOf b = s.i
      · have h' : blkOf b = s.i ∧ blkOf a = s.i := ⟨h.2, h.1⟩
        simp only [h.1, h.2, and_self, ↓reduceIte]
        rw [kDotF_eval, kVAdd_eval, hatBasis_eval, hatBasis_eval, hatBasis_eval, hatBasis_eval]
        have h1 := hsc 1 (basisMat (a.val % 3) * basisMat (b.val % 3))
        have h2 := hsc 1 (basisMat (b.val % 3) * basisMat (a.val % 3))
        simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h1 h2
        have hadd : dot (kVecEval nK)
            ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec (kVecEval PK)) +
             (basisMat (b.val % 3)).mulVec ((basisMat (a.val % 3)).mulVec (kVecEval PK))) =
            dot (kVecEval nK) ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec (kVecEval PK))) +
            dot (kVecEval nK) ((basisMat (b.val % 3)).mulVec ((basisMat (a.val % 3)).mulVec (kVecEval PK))) := by
          simp [dot, Pi.add_apply]; ring
        rw [hadd, h1, h2]; ring
      · have h' : ¬(blkOf b = s.i ∧ blkOf a = s.i) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h', KInt.eval_zero]
    rw [e1, e2a, e2b, e3]; push_cast; ring
  -- Combine via sum2_symm
  unfold tay2
  rw [← hi, ← hj, ht1, ht2, ht3]
  have s1 := sum2_symm f1 ω; have s2 := sum2_symm f2 ω; have s3 := sum2_symm f3 ω
  simp_rw [hT2]
  have hrhs : ∑ a : Fin 9, ∑ b : Fin 9,
      (-(80 * (f1 a b + f1 b a + 2 * (f2 a b + f2 b a) + (f3 a b + f3 b a))) / 320) * ω a * ω b =
      -((1 / 4) * (∑ a, ∑ b, f1 a b * ω a * ω b) + (1 / 4) * (∑ a, ∑ b, f1 b a * ω a * ω b) +
        (1 / 2) * (∑ a, ∑ b, f2 a b * ω a * ω b) + (1 / 2) * (∑ a, ∑ b, f2 b a * ω a * ω b) +
        (1 / 4) * (∑ a, ∑ b, f3 a b * ω a * ω b) + (1 / 4) * (∑ a, ∑ b, f3 b a * ω a * ω b)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; ring
  rw [hrhs, ← s1, ← s2, ← s3]; ring

lemma tay3_eq_T3 (m : Fin 24) (ω : Fin 9 → ℝ) :
    tay3 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) =
      ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
        ((T3_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b c).eval / 2880) * ω a * ω b * ω c := by
  obtain ⟨hi, hj, _, _, _, _⟩ := specsI_match m
  set s := specsI m
  have hne : s.i ≠ s.j := specsI_ne m
  set n := contactN m; set P := contactP m
  set nK := contactNKI_tbl m; set PK := contactPKI_tbl m
  have hnK : kVecEval nK = fun k => 4 * n k := contactNKI_tbl_eval m
  have hPK : kVecEval PK = fun k => 20 * P k := contactPKI_tbl_eval m
  have hsc : ∀ (M1 M2 : M3), dot (M1.mulVec (kVecEval nK)) (M2.mulVec (kVecEval PK)) =
      80 * dot (M1.mulVec n) (M2.mulVec P) := by
    intro M1 M2; rw [hnK, hPK]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  set g : Fin 9 → Fin 9 → Fin 9 → ℝ := fun a b c =>
    (if blkOf a = s.j ∧ blkOf b = s.j ∧ blkOf c = s.j then
      dot ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec ((basisMat (c.val % 3)).mulVec n))) P else 0) +
    3 * (if blkOf a = s.j ∧ blkOf b = s.j ∧ blkOf c = s.i then
      dot ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec n)) ((basisMat (c.val % 3)).mulVec P) else 0) +
    3 * (if blkOf a = s.j ∧ blkOf b = s.i ∧ blkOf c = s.i then
      dot ((basisMat (a.val % 3)).mulVec n) ((basisMat (b.val % 3)).mulVec ((basisMat (c.val % 3)).mulVec P)) else 0) +
    (if blkOf a = s.i ∧ blkOf b = s.i ∧ blkOf c = s.i then
      dot n ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec ((basisMat (c.val % 3)).mulVec P))) else 0)
  have ht3Term : ∀ a b c : Fin 9, (t3TermF s.j s.i nK PK a b c).eval = -(80 * g a b c) := by
    intro a b c
    unfold t3TermF; dsimp only [g]
    have h1 : ∀ (x y z : Fin 9),
        (kDotF (hatBasis (x.val % 3) (hatBasis (y.val % 3) (hatBasis (z.val % 3) nK))) PK).eval =
          80 * dot ((basisMat (x.val % 3)).mulVec ((basisMat (y.val % 3)).mulVec ((basisMat (z.val % 3)).mulVec n))) P := by
      intro x y z
      rw [kDotF_eval, hatBasis_eval, hatBasis_eval, hatBasis_eval]
      have := hsc (basisMat (x.val % 3) * basisMat (y.val % 3) * basisMat (z.val % 3)) 1
      simpa [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using this
    have h2 : ∀ (x y z : Fin 9),
        (kDotF (hatBasis (x.val % 3) (hatBasis (y.val % 3) nK)) (hatBasis (z.val % 3) PK)).eval =
          80 * dot ((basisMat (x.val % 3)).mulVec ((basisMat (y.val % 3)).mulVec n)) ((basisMat (z.val % 3)).mulVec P) := by
      intro x y z
      rw [kDotF_eval, hatBasis_eval, hatBasis_eval, hatBasis_eval]
      have := hsc (basisMat (x.val % 3) * basisMat (y.val % 3)) (basisMat (z.val % 3))
      simpa [← Matrix.mulVec_mulVec] using this
    have h3 : ∀ (x y z : Fin 9),
        (kDotF (hatBasis (x.val % 3) nK) (hatBasis (y.val % 3) (hatBasis (z.val % 3) PK))).eval =
          80 * dot ((basisMat (x.val % 3)).mulVec n) ((basisMat (y.val % 3)).mulVec ((basisMat (z.val % 3)).mulVec P)) := by
      intro x y z
      rw [kDotF_eval, hatBasis_eval, hatBasis_eval, hatBasis_eval]
      have := hsc (basisMat (x.val % 3)) (basisMat (y.val % 3) * basisMat (z.val % 3))
      simpa [← Matrix.mulVec_mulVec] using this
    have h4 : ∀ (x y z : Fin 9),
        (kDotF nK (hatBasis (x.val % 3) (hatBasis (y.val % 3) (hatBasis (z.val % 3) PK)))).eval =
          80 * dot n ((basisMat (x.val % 3)).mulVec ((basisMat (y.val % 3)).mulVec ((basisMat (z.val % 3)).mulVec P))) := by
      intro x y z
      rw [kDotF_eval, hatBasis_eval, hatBasis_eval, hatBasis_eval]
      have := hsc 1 (basisMat (x.val % 3) * basisMat (y.val % 3) * basisMat (z.val % 3))
      simpa [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using this
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases ha_j : blkOf a = s.j <;> by_cases ha_i : blkOf a = s.i <;>
    by_cases hb_j : blkOf b = s.j <;> by_cases hb_i : blkOf b = s.i <;>
    by_cases hc_j : blkOf c = s.j <;> by_cases hc_i : blkOf c = s.i <;>
      first
      | exact absurd (ha_i.symm.trans ha_j) hne
      | exact absurd (hb_i.symm.trans hb_j) hne
      | exact absurd (hc_i.symm.trans hc_j) hne
      | (simp [ha_j, ha_i, hb_j, hb_i, hc_j, hc_i, hne, hne.symm,
          KInt.eval_neg, KInt.eval_smul, KInt.eval_zero, h1, h2, h3, h4, mul_left_comm])
  have hT3 : ∀ a b c : Fin 9, (T3_F s nK PK a b c).eval =
      -(80 * (g a b c + g a c b + g b a c + g b c a + g c a b + g c b a)) := by
    intro a b c
    unfold T3_F
    split_ifs with hout
    · rw [KInt.eval_zero]
      have hz : ∀ x y z : Fin 9, (blkOf x ≠ s.i ∧ blkOf x ≠ s.j) ∨ (blkOf y ≠ s.i ∧ blkOf y ≠ s.j) ∨
          (blkOf z ≠ s.i ∧ blkOf z ≠ s.j) → g x y z = 0 := by
        intro x y z ho; simp only [g]
        rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      have ha1 := hz a b c hout
      have ha2 := hz a c b (by tauto)
      have ha3 := hz b a c (by tauto)
      have ha4 := hz b c a (by tauto)
      have ha5 := hz c a b (by tauto)
      have ha6 := hz c b a (by tauto)
      rw [ha1, ha2, ha3, ha4, ha5, ha6]; ring
    · simp only [KInt.eval_add, ht3Term]; ring
  -- Expand tay3 as -(1/6) * ∑ a b c, g a b c * ω a * ω b * ω c
  have htay3 : tay3 (omegaBlock ω s.j) (omegaBlock ω s.i) n P =
      -(1 / 6) * ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, g a b c * ω a * ω b * ω c := by
    have e1 : dot ((hat (omegaBlock ω s.j) * hat (omegaBlock ω s.j) * hat (omegaBlock ω s.j)).mulVec n) P =
        ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
          (if blkOf a = s.j ∧ blkOf b = s.j ∧ blkOf c = s.j then
            dot ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec ((basisMat (c.val % 3)).mulVec n))) P
          else 0) * ω a * ω b * ω c := by
      rw [hat3_expand, dot_sum_left]
      apply Finset.sum_congr rfl; intro a _
      rw [dot_sum_left]; apply Finset.sum_congr rfl; intro b _
      rw [dot_sum_left]; apply Finset.sum_congr rfl; intro c _
      split_ifs <;> simp [dot_smul_left', dot_zero_left', mul_assoc, mul_comm, mul_left_comm]
    have e2 : dot ((hat (omegaBlock ω s.j) * hat (omegaBlock ω s.j)).mulVec n) ((hat (omegaBlock ω s.i)).mulVec P) =
        ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
          (if blkOf a = s.j ∧ blkOf b = s.j ∧ blkOf c = s.i then
            dot ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec n)) ((basisMat (c.val % 3)).mulVec P)
          else 0) * ω a * ω b * ω c := by
      rw [hat2_expand, dot_sum_left]
      apply Finset.sum_congr rfl; intro a _
      rw [dot_sum_left]; apply Finset.sum_congr rfl; intro b _
      rw [hat_omegaBlock_mulVec, dot_sum_right]
      apply Finset.sum_congr rfl; intro c _
      by_cases hab : blkOf a = s.j ∧ blkOf b = s.j <;> by_cases hc : blkOf c = s.i <;>
        simp [hab, hc, dot_smul_left', dot_smul_right', dot_zero_left', dot_zero_right', mul_assoc, mul_comm, mul_left_comm]
    have e3 : dot ((hat (omegaBlock ω s.j)).mulVec n) ((hat (omegaBlock ω s.i) * hat (omegaBlock ω s.i)).mulVec P) =
        ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
          (if blkOf a = s.j ∧ blkOf b = s.i ∧ blkOf c = s.i then
            dot ((basisMat (a.val % 3)).mulVec n) ((basisMat (b.val % 3)).mulVec ((basisMat (c.val % 3)).mulVec P))
          else 0) * ω a * ω b * ω c := by
      rw [hat_omegaBlock_mulVec, dot_sum_left]
      apply Finset.sum_congr rfl; intro a _
      rw [hat2_expand, dot_sum_right]
      apply Finset.sum_congr rfl; intro b _
      rw [dot_sum_right]
      apply Finset.sum_congr rfl; intro c _
      by_cases ha : blkOf a = s.j <;> by_cases hbc : blkOf b = s.i ∧ blkOf c = s.i <;>
        simp [ha, hbc, dot_smul_left', dot_smul_right', dot_zero_left', dot_zero_right', mul_assoc, mul_comm, mul_left_comm]
    have e4 : dot n ((hat (omegaBlock ω s.i) * hat (omegaBlock ω s.i) * hat (omegaBlock ω s.i)).mulVec P) =
        ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
          (if blkOf a = s.i ∧ blkOf b = s.i ∧ blkOf c = s.i then
            dot n ((basisMat (a.val % 3)).mulVec ((basisMat (b.val % 3)).mulVec ((basisMat (c.val % 3)).mulVec P)))
          else 0) * ω a * ω b * ω c := by
      rw [hat3_expand, dot_sum_right]
      apply Finset.sum_congr rfl; intro a _
      rw [dot_sum_right]; apply Finset.sum_congr rfl; intro b _
      rw [dot_sum_right]; apply Finset.sum_congr rfl; intro c _
      split_ifs <;> simp [dot_smul_right', dot_zero_right', mul_assoc, mul_comm, mul_left_comm]
    unfold tay3
    rw [e1, e2, e3, e4]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    simp only [g]; ring
  rw [← hi, ← hj, htay3]
  simp_rw [hT3]
  have p1 := sum3_swap_bc g ω
  have p2 := sum3_swap_ab g ω
  have p3 : ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, g b c a * ω a * ω b * ω c =
      ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, g a b c * ω a * ω b * ω c := by
    rw [sum3_swap_ab (fun a b c => g b c a) ω, ← p1]
  have p4 : ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, g c a b * ω a * ω b * ω c =
      ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, g a b c * ω a * ω b * ω c := by
    rw [sum3_swap_bc (fun a b c => g c a b) ω, ← p2]
  have p5 : ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, g c b a * ω a * ω b * ω c =
      ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, g a b c * ω a * ω b * ω c := by
    rw [sum3_swap_ab (fun a b c => g c b a) ω, p4]
  have hrhs : ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
      (-(80 * (g a b c + g a c b + g b a c + g b c a + g c a b + g c b a)) / 2880) * ω a * ω b * ω c =
      -(1 / 36) * ((∑ a, ∑ b, ∑ c, g a b c * ω a * ω b * ω c) +
                   (∑ a, ∑ b, ∑ c, g a c b * ω a * ω b * ω c) +
                   (∑ a, ∑ b, ∑ c, g b a c * ω a * ω b * ω c) +
                   (∑ a, ∑ b, ∑ c, g b c a * ω a * ω b * ω c) +
                   (∑ a, ∑ b, ∑ c, g c a b * ω a * ω b * ω c) +
                   (∑ a, ∑ b, ∑ c, g c b a * ω a * ω b * ω c)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _; ring
  rw [hrhs, ← p1, ← p2, p3, p4, p5]; ring

/-! #### Exact `M_R` and `C_R` symmetry and table bridge -/

noncomputable def M_R (a b : Fin 9) : ℝ := (M_tbl a b).eval / 25280000
noncomputable def C_R (a b c : Fin 9) : ℝ := (C_tbl a b c).eval / 910080000

private lemma T2_F_eval_symm (s : SpecI) (n P : KVec3) (a b : Fin 9) :
    (T2_F s n P a b).eval = (T2_F s n P b a).eval := by
  unfold T2_F; dsimp only
  simp only [KInt.eval_neg, KInt.eval_add, KInt.eval_smul]
  have e1 : (if (decide (blkOf a = s.j) && decide (blkOf b = s.j)) = true then
      kDotF (kVAdd (hatBasis (a.val % 3) (hatBasis (b.val % 3) n)) (hatBasis (b.val % 3) (hatBasis (a.val % 3) n))) P
      else KInt.zero).eval =
    (if (decide (blkOf b = s.j) && decide (blkOf a = s.j)) = true then
      kDotF (kVAdd (hatBasis (b.val % 3) (hatBasis (a.val % 3) n)) (hatBasis (a.val % 3) (hatBasis (b.val % 3) n))) P
      else KInt.zero).eval := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases ha : blkOf a = s.j <;> by_cases hb : blkOf b = s.j <;>
      simp [ha, hb, kDotF_eval, kVAdd_eval, add_comm]
  have e3 : (if (decide (blkOf a = s.i) && decide (blkOf b = s.i)) = true then
      kDotF n (kVAdd (hatBasis (a.val % 3) (hatBasis (b.val % 3) P)) (hatBasis (b.val % 3) (hatBasis (a.val % 3) P)))
      else KInt.zero).eval =
    (if (decide (blkOf b = s.i) && decide (blkOf a = s.i)) = true then
      kDotF n (kVAdd (hatBasis (b.val % 3) (hatBasis (a.val % 3) P)) (hatBasis (a.val % 3) (hatBasis (b.val % 3) P)))
      else KInt.zero).eval := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases ha : blkOf a = s.i <;> by_cases hb : blkOf b = s.i <;>
      simp [ha, hb, kDotF_eval, kVAdd_eval, add_comm]
  rw [e1, e3]; ring

private lemma T3_F_eval_symm_ab (s : SpecI) (n P : KVec3) (a b c : Fin 9) :
    (T3_F s n P a b c).eval = (T3_F s n P b a c).eval := by
  unfold T3_F
  by_cases h : (blkOf a ≠ s.i ∧ blkOf a ≠ s.j) ∨ (blkOf b ≠ s.i ∧ blkOf b ≠ s.j) ∨ (blkOf c ≠ s.i ∧ blkOf c ≠ s.j)
  · have h' : (blkOf b ≠ s.i ∧ blkOf b ≠ s.j) ∨ (blkOf a ≠ s.i ∧ blkOf a ≠ s.j) ∨ (blkOf c ≠ s.i ∧ blkOf c ≠ s.j) := by tauto
    simp [h, h']
  · have h' : ¬((blkOf b ≠ s.i ∧ blkOf b ≠ s.j) ∨ (blkOf a ≠ s.i ∧ blkOf a ≠ s.j) ∨ (blkOf c ≠ s.i ∧ blkOf c ≠ s.j)) := by tauto
    simp only [h, h', ↓reduceIte, KInt.eval_add]; ring

private lemma T3_F_eval_symm_bc (s : SpecI) (n P : KVec3) (a b c : Fin 9) :
    (T3_F s n P a b c).eval = (T3_F s n P a c b).eval := by
  unfold T3_F
  by_cases h : (blkOf a ≠ s.i ∧ blkOf a ≠ s.j) ∨ (blkOf b ≠ s.i ∧ blkOf b ≠ s.j) ∨ (blkOf c ≠ s.i ∧ blkOf c ≠ s.j)
  · have h' : (blkOf a ≠ s.i ∧ blkOf a ≠ s.j) ∨ (blkOf c ≠ s.i ∧ blkOf c ≠ s.j) ∨ (blkOf b ≠ s.i ∧ blkOf b ≠ s.j) := by tauto
    simp [h, h']
  · have h' : ¬((blkOf a ≠ s.i ∧ blkOf a ≠ s.j) ∨ (blkOf c ≠ s.i ∧ blkOf c ≠ s.j) ∨ (blkOf b ≠ s.i ∧ blkOf b ≠ s.j)) := by tauto
    simp only [h, h', ↓reduceIte, KInt.eval_add]; ring

lemma M_F_eval_symm (a b : Fin 9) : (M_F a b).eval = (M_F b a).eval := by
  unfold M_F; rw [eval_sum24, eval_sum24]
  apply Finset.sum_congr rfl; intro m _
  dsimp only
  by_cases h : (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨ (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j)
  · have h' : (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j) ∨ (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) := by tauto
    simp [h, h']
  · have h' : ¬((blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j) ∨ (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j)) := by tauto
    simp only [h, h', ↓reduceIte, KInt.eval_sub, eval_lamMulF, KInt.eval_smul, KInt.eval_mulF, T2_F_eval_symm]
    ring

lemma M_F_eval_eq_tbl (a b : Fin 9) : (M_F a b).eval = (M_tbl a b).eval := by
  by_cases hab : a.val ≤ b.val
  · rw [M_F_eq_tbl a b hab]
  · rw [M_F_eval_symm, M_F_eq_tbl b a (by omega), M_tbl_symm]

lemma C_F_eval_symm_ab (a b c : Fin 9) : (C_F a b c).eval = (C_F b a c).eval := by
  unfold C_F; rw [eval_sum24, eval_sum24]
  apply Finset.sum_congr rfl; intro m _
  dsimp only
  by_cases h : (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨ (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j) ∨ (blkOf c ≠ (specsI m).i ∧ blkOf c ≠ (specsI m).j)
  · have h' : (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j) ∨ (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨ (blkOf c ≠ (specsI m).i ∧ blkOf c ≠ (specsI m).j) := by tauto
    simp [h, h']
  · have h' : ¬((blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j) ∨ (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨ (blkOf c ≠ (specsI m).i ∧ blkOf c ≠ (specsI m).j)) := by tauto
    simp only [h, h', ↓reduceIte, KInt.eval_sub, KInt.eval_add, KInt.eval_smul, eval_lamMulF, KInt.eval_mulF,
      T3_F_eval_symm_ab, T2_F_eval_symm (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b]
    ring

lemma C_F_eval_symm_bc (a b c : Fin 9) : (C_F a b c).eval = (C_F a c b).eval := by
  unfold C_F; rw [eval_sum24, eval_sum24]
  apply Finset.sum_congr rfl; intro m _
  dsimp only
  by_cases h : (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨ (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j) ∨ (blkOf c ≠ (specsI m).i ∧ blkOf c ≠ (specsI m).j)
  · have h' : (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨ (blkOf c ≠ (specsI m).i ∧ blkOf c ≠ (specsI m).j) ∨ (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j) := by tauto
    simp [h, h']
  · have h' : ¬((blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨ (blkOf c ≠ (specsI m).i ∧ blkOf c ≠ (specsI m).j) ∨ (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j)) := by tauto
    simp only [h, h', ↓reduceIte, KInt.eval_sub, KInt.eval_add, KInt.eval_smul, eval_lamMulF, KInt.eval_mulF,
      T3_F_eval_symm_bc, T2_F_eval_symm (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) b c]
    ring

lemma C_F_eval_eq_tbl (a b c : Fin 9) : (C_F a b c).eval = (C_tbl a b c).eval := by
  by_cases h1 : a.val ≤ b.val
  · by_cases h2 : b.val ≤ c.val
    · rw [C_F_eq_tbl a b c h1 h2]
    · by_cases h3 : a.val ≤ c.val
      · rw [C_F_eval_symm_bc, C_F_eq_tbl a c b h3 (by omega), C_tbl_symm_bc]
      · rw [C_F_eval_symm_bc, C_F_eval_symm_ab, C_F_eq_tbl c a b (by omega) h1, ← C_tbl_symm_ab, ← C_tbl_symm_bc]
  · by_cases h2 : a.val ≤ c.val
    · rw [C_F_eval_symm_ab, C_F_eq_tbl b a c (by omega) h2, C_tbl_symm_ab]
    · by_cases h3 : b.val ≤ c.val
      · rw [C_F_eval_symm_ab, C_F_eval_symm_bc, C_F_eq_tbl b c a h3 (by omega), ← C_tbl_symm_bc, ← C_tbl_symm_ab]
      · rw [C_F_eval_symm_ab, C_F_eval_symm_bc, C_F_eval_symm_ab, C_F_eq_tbl c b a (by omega) (by omega),
            ← C_tbl_symm_ab, ← C_tbl_symm_bc, ← C_tbl_symm_ab]

private lemma J_KI_tbl_zero_of_out (m : Fin 24) (a : Fin 9)
    (h : blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) : (J_KI_tbl m a).eval = 0 := by
  rw [← J_KI_tbl_eq]; unfold J_KI; simp [h.1, h.2, KInt.eval_zero]

private lemma T2_F_zero_of_out (s : SpecI) (n P : KVec3) (a b : Fin 9)
    (h : (blkOf a ≠ s.i ∧ blkOf a ≠ s.j) ∨ (blkOf b ≠ s.i ∧ blkOf b ≠ s.j)) :
    (T2_F s n P a b).eval = 0 := by
  unfold T2_F; dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, KInt.eval_zero, KInt.eval_add, KInt.eval_smul, KInt.eval_neg]

lemma quad_sum_eq (ω : Fin 9 → ℝ) :
    ∑ m : Fin 24, (lamR m * tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i)
        (contactN m) (contactP m) - (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) ^ 2) =
      ∑ a : Fin 9, ∑ b : Fin 9, M_R a b * ω a * ω b := by
  have h1 : ∀ a b : Fin 9, M_R a b =
      ∑ m : Fin 24, (lamR m * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b).eval / 320) -
        (11 / 10 : ℝ) * J_R m a * J_R m b) := by
    intro a b
    unfold M_R
    rw [← M_F_eval_eq_tbl, M_F, eval_sum24, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    dsimp only
    by_cases h : (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨ (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j)
    · simp only [h, ↓reduceIte, KInt.eval_zero, zero_div]
      rw [T2_F_zero_of_out _ _ _ a b h]
      rcases h with ha | hb
      · have hJ : J_R m a = 0 := by unfold J_R; rw [J_KI_tbl_eq, J_KI_tbl_zero_of_out m a ha]; ring
        rw [hJ]; ring
      · have hJ : J_R m b = 0 := by unfold J_R; rw [J_KI_tbl_eq, J_KI_tbl_zero_of_out m b hb]; ring
        rw [hJ]; ring
    · simp only [h, ↓reduceIte, KInt.eval_sub, eval_lamMulF, KInt.eval_smul, KInt.eval_mulF]
      unfold lamR J_R
      rw [J_KI_tbl_eq m a, J_KI_tbl_eq m b]
      push_cast; ring
  have hlhs : ∑ m : Fin 24, (lamR m * tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i)
        (contactN m) (contactP m) - (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) ^ 2) =
      ∑ m : Fin 24, ∑ a : Fin 9, ∑ b : Fin 9,
        (lamR m * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b).eval / 320) -
          (11 / 10 : ℝ) * J_R m a * J_R m b) * ω a * ω b := by
    apply Finset.sum_congr rfl; intro m _
    rw [tay2_eq_T2, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; ring
  rw [hlhs]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]

lemma cubic_sum_eq (ω : Fin 9 → ℝ) :
    ∑ m : Fin 24, (lamR m * tay3 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i)
        (contactN m) (contactP m) -
        (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) *
          tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m)) =
      ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C_R a b c * ω a * ω b * ω c := by
  have h1 : ∀ a b c : Fin 9, C_R a b c =
      ∑ m : Fin 24, (lamR m * ((T3_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b c).eval / 2880) -
        (11 / 30 : ℝ) * (J_R m a * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) b c).eval / 320) +
                         J_R m b * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a c).eval / 320) +
                         J_R m c * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b).eval / 320))) := by
    intro a b c
    unfold C_R
    rw [← C_F_eval_eq_tbl, C_F, eval_sum24, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    dsimp only
    by_cases h : (blkOf a ≠ (specsI m).i ∧ blkOf a ≠ (specsI m).j) ∨
                 (blkOf b ≠ (specsI m).i ∧ blkOf b ≠ (specsI m).j) ∨
                 (blkOf c ≠ (specsI m).i ∧ blkOf c ≠ (specsI m).j)
    · simp only [h, ↓reduceIte, KInt.eval_zero, zero_div]
      have hT3 : (T3_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b c).eval = 0 := by
        unfold T3_F; simp [h, KInt.eval_zero]
      rw [hT3]
      rcases h with ha | hb | hc
      · have hJa : J_R m a = 0 := by unfold J_R; rw [J_KI_tbl_eq, J_KI_tbl_zero_of_out m a ha]; ring
        rw [hJa, T2_F_zero_of_out _ _ _ a c (Or.inl ha), T2_F_zero_of_out _ _ _ a b (Or.inl ha)]; ring
      · have hJb : J_R m b = 0 := by unfold J_R; rw [J_KI_tbl_eq, J_KI_tbl_zero_of_out m b hb]; ring
        rw [hJb, T2_F_zero_of_out _ _ _ b c (Or.inl hb), T2_F_zero_of_out _ _ _ a b (Or.inr hb)]; ring
      · have hJc : J_R m c = 0 := by unfold J_R; rw [J_KI_tbl_eq, J_KI_tbl_zero_of_out m c hc]; ring
        rw [hJc, T2_F_zero_of_out _ _ _ b c (Or.inr hc), T2_F_zero_of_out _ _ _ a c (Or.inr hc)]; ring
    · simp only [h, ↓reduceIte, KInt.eval_sub, KInt.eval_add, KInt.eval_smul, eval_lamMulF, KInt.eval_mulF]
      unfold lamR J_R
      rw [J_KI_tbl_eq m a, J_KI_tbl_eq m b, J_KI_tbl_eq m c]
      push_cast; ring
  have hperm : ∀ m : Fin 24,
      (∑ a : Fin 9, J_R m a * ω a) *
        (∑ b : Fin 9, ∑ c : Fin 9, ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) b c).eval / 320) * ω b * ω c) =
      (1 / 3 : ℝ) * ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
        (J_R m a * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) b c).eval / 320) +
         J_R m b * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a c).eval / 320) +
         J_R m c * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b).eval / 320)) * ω a * ω b * ω c := by
    intro m
    set f : Fin 9 → Fin 9 → Fin 9 → ℝ := fun a b c =>
      J_R m a * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) b c).eval / 320)
    have hmul : (∑ a : Fin 9, J_R m a * ω a) *
        (∑ b : Fin 9, ∑ c : Fin 9, ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) b c).eval / 320) * ω b * ω c) =
        ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, f a b c * ω a * ω b * ω c := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; simp only [f]; ring
    have p1 := sum3_swap_ab f ω
    have p2 : ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, f c a b * ω a * ω b * ω c =
        ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, f a b c * ω a * ω b * ω c := by
      rw [sum3_swap_ab (fun a b c => f c a b) ω, sum3_swap_bc (fun a b c => f c b a) ω,
          sum3_swap_ab (fun a b c => f b c a) ω, sum3_swap_bc (fun a b c => f a c b) ω]
    rw [hmul]
    have hadd : ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, (f a b c + f b a c + f c a b) * ω a * ω b * ω c =
        (∑ a, ∑ b, ∑ c, f a b c * ω a * ω b * ω c) +
        (∑ a, ∑ b, ∑ c, f b a c * ω a * ω b * ω c) +
        (∑ a, ∑ b, ∑ c, f c a b * ω a * ω b * ω c) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _; ring
    change _ = (1 / 3 : ℝ) * ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, (f a b c + f b a c + f c a b) * ω a * ω b * ω c
    rw [hadd, ← p1, p2]; ring
  have hlhs : ∑ m : Fin 24, (lamR m * tay3 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i)
        (contactN m) (contactP m) -
        (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) *
          tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m)) =
      ∑ m : Fin 24, ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
        (lamR m * ((T3_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b c).eval / 2880) -
         (11 / 30 : ℝ) * (J_R m a * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) b c).eval / 320) +
                          J_R m b * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a c).eval / 320) +
                          J_R m c * ((T2_F (specsI m) (contactNKI_tbl m) (contactPKI_tbl m) a b).eval / 320))) *
          ω a * ω b * ω c := by
    apply Finset.sum_congr rfl; intro m _
    rw [tay3_eq_T3, tay2_eq_T2, mul_assoc, hperm m]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _; ring
  rw [hlhs]
  simp_rw [h1, Finset.sum_mul]
  -- Swap ∑ m past ∑ a, ∑ b, ∑ c
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]

/-! ### Section 5: Hessian and cubic spectral bounds via integer `LDLᵀ` certificates -/

private lemma abs_sub_le_maxAbsSub {x : ℝ} {lo hi v : ℤ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    |x - (v : ℝ)| ≤ (maxAbsSub lo hi v : ℝ) := by
  unfold maxAbsSub
  have h1 : |x - (v : ℝ)| ≤ max |(lo : ℝ) - (v : ℝ)| |(hi : ℝ) - (v : ℝ)| := by
    rw [abs_le]
    have hmlo : -(max |(lo : ℝ) - (v : ℝ)| |(hi : ℝ) - (v : ℝ)|) ≤ (lo : ℝ) - (v : ℝ) := by
      have := neg_abs_le ((lo : ℝ) - (v : ℝ))
      linarith [le_max_left |(lo : ℝ) - (v : ℝ)| |(hi : ℝ) - (v : ℝ)|]
    have hmhi : (hi : ℝ) - (v : ℝ) ≤ max |(lo : ℝ) - (v : ℝ)| |(hi : ℝ) - (v : ℝ)| := by
      have := le_abs_self ((hi : ℝ) - (v : ℝ))
      linarith [le_max_right |(lo : ℝ) - (v : ℝ)| |(hi : ℝ) - (v : ℝ)|]
    constructor <;> linarith
  have hcast : ∀ z : ℤ, ((Int.natAbs z : ℤ) : ℝ) = |(z : ℝ)| := by
    intro z; rw [← Int.cast_abs]; exact congrArg Int.cast (Int.natCast_natAbs z)
  have hmax : ((max ((lo - v).natAbs : ℤ) ((hi - v).natAbs : ℤ) : ℤ) : ℝ) =
      max |(lo : ℝ) - (v : ℝ)| |(hi : ℝ) - (v : ℝ)| := by
    rw [Int.cast_max, hcast, hcast, Int.cast_sub, Int.cast_sub]
  linarith

private lemma ldltEntry_cast (L : Fin 9 → Fin 9 → ℤ) (D : Fin 9 → ℤ) (i j : Fin 9) :
    ((ldltEntry L D i j : ℤ) : ℝ) / (10 ^ 15 : ℝ) =
      ∑ k : Fin 9, ((L i k : ℝ) / 10 ^ 5) * ((D k : ℝ) / 10 ^ 5) * ((L j k : ℝ) / 10 ^ 5) := by
  unfold ldltEntry
  rw [sum9I_cast, Finset.sum_div]
  apply Finset.sum_congr rfl; intro k _
  push_cast; ring

/-- **Hessian upper bound:** `ωᵀ M ω ≤ −(3271 / 100000) · nsq ω`. -/
theorem hessian_bound (ω : Fin 9 → ℝ) :
    ∑ a : Fin 9, ∑ b : Fin 9, M_R a b * ω a * ω b ≤ -(3271 / 100000 : ℝ) * nsq ω := by
  obtain ⟨hDi, hFint⟩ := M_ldlt_ok
  set A : Fin 9 → Fin 9 → ℝ := fun i j => -M_R i j - (if i = j then (3280 : ℝ) / 10 ^ 5 else 0)
  set L : Fin 9 → Fin 9 → ℝ := fun i k => (LiM i k : ℝ) / 10 ^ 5
  set D : Fin 9 → ℝ := fun k => (DiM k : ℝ) / 10 ^ 5
  have hD : ∀ k, 0 ≤ D k := fun k => div_nonneg (Int.cast_nonneg (hDi k)) (by norm_num)
  have hF : ∑ i : Fin 9, ∑ j : Fin 9, (A i j - ∑ k : Fin 9, L i k * D k * L j k) ^ 2 ≤
      ((9 : ℝ) / 10 ^ 5) ^ 2 := by
    have hS : (2528 * 10 ^ 15 : ℝ) > 0 := by norm_num
    have hle : ∑ i : Fin 9, ∑ j : Fin 9,
        ((2528 * 10 ^ 15 : ℝ) * (A i j - ∑ k : Fin 9, L i k * D k * L j k)) ^ 2 ≤
        ((9 : ℝ) * 2528 * 10 ^ 10) ^ 2 := by
      have hcast : (((sum9I (fun i => sum9I (fun j =>
          let e := (M_tbl i j).encl
          let diag := if i = j then (3280 : ℤ) * 2528 * 10000000000 else 0
          let d := maxAbsSub (-10 * e.2 - diag) (-10 * e.1 - diag) (2528 * ldltEntry LiM DiM i j)
          d * d)) : ℤ) : ℝ)) ≤ (((((9 : ℤ) * 2528 * 10000000000) ^ 2 : ℤ) : ℝ)) :=
        Int.cast_le.2 hFint
      rw [sum9I_cast] at hcast
      simp_rw [sum9I_cast] at hcast
      have hterm : ∀ i j : Fin 9,
          ((2528 * 10 ^ 15 : ℝ) * (A i j - ∑ k : Fin 9, L i k * D k * L j k)) ^ 2 ≤
          ((let e := (M_tbl i j).encl
            let diag := if i = j then (3280 : ℤ) * 2528 * 10000000000 else 0
            let d := maxAbsSub (-10 * e.2 - diag) (-10 * e.1 - diag) (2528 * ldltEntry LiM DiM i j)
            d * d : ℤ) : ℝ) := by
        intro i j
        have he := (M_tbl i j).encl_sound
        set e := (M_tbl i j).encl
        set diag : ℤ := if i = j then (3280 : ℤ) * 2528 * 10000000000 else 0
        have hAx : (2528 * 10 ^ 15 : ℝ) * A i j = -10 * (10 ^ 10 * (M_tbl i j).eval) - (diag : ℝ) := by
          simp only [A, M_R, diag]
          split_ifs <;> push_cast <;> ring
        have hlo : ((-10 * e.2 - diag : ℤ) : ℝ) ≤ (2528 * 10 ^ 15 : ℝ) * A i j := by
          rw [hAx]; push_cast; linarith [he.2]
        have hhi : (2528 * 10 ^ 15 : ℝ) * A i j ≤ ((-10 * e.1 - diag : ℤ) : ℝ) := by
          rw [hAx]; push_cast; linarith [he.1]
        have hL : (2528 * 10 ^ 15 : ℝ) * (∑ k : Fin 9, L i k * D k * L j k) =
            ((2528 * ldltEntry LiM DiM i j : ℤ) : ℝ) := by
          rw [← ldltEntry_cast LiM DiM i j]; push_cast; ring
        have habs := abs_sub_le_maxAbsSub hlo hhi (v := 2528 * ldltEntry LiM DiM i j)
        rw [← hL, ← mul_sub] at habs
        have hsq : |2528 * 10 ^ 15 * (A i j - ∑ k, L i k * D k * L j k)| ^ 2 ≤
            (maxAbsSub (-10 * e.2 - diag) (-10 * e.1 - diag) (2528 * ldltEntry LiM DiM i j) : ℝ) ^ 2 :=
          sq_le_sq.2 (by rw [abs_abs]; exact habs.trans (le_abs_self _))
        rw [sq_abs] at hsq
        simpa [sq, Int.cast_mul] using hsq
      have hsum : ∑ i : Fin 9, ∑ j : Fin 9,
          ((2528 * 10 ^ 15 : ℝ) * (A i j - ∑ k : Fin 9, L i k * D k * L j k)) ^ 2 ≤
          ∑ i : Fin 9, ∑ j : Fin 9, ((let e := (M_tbl i j).encl
            let diag := if i = j then (3280 : ℤ) * 2528 * 10000000000 else 0
            let d := maxAbsSub (-10 * e.2 - diag) (-10 * e.1 - diag) (2528 * ldltEntry LiM DiM i j)
            d * d : ℤ) : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      exact hsum.trans (hcast.trans (le_of_eq (by push_cast; ring)))
    have hfac : ∑ i : Fin 9, ∑ j : Fin 9,
        ((2528 * 10 ^ 15 : ℝ) * (A i j - ∑ k : Fin 9, L i k * D k * L j k)) ^ 2 =
        (2528 * 10 ^ 15 : ℝ) ^ 2 * ∑ i : Fin 9, ∑ j : Fin 9, (A i j - ∑ k : Fin 9, L i k * D k * L j k) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hfac] at hle
    have hpos2 : (0 : ℝ) < (2528 * 10 ^ 15 : ℝ) ^ 2 := by positivity
    nlinarith
  have hq := quadForm_ge_of_ldlt hD (by norm_num : (0 : ℝ) ≤ 9 / 10 ^ 5) hF ω
  have hAeq : ∑ i : Fin 9, ∑ j : Fin 9, A i j * ω i * ω j =
      -(∑ i : Fin 9, ∑ j : Fin 9, M_R i j * ω i * ω j) - (3280 / 10 ^ 5 : ℝ) * nsq ω := by
    have hdiag : ∑ i : Fin 9, ∑ j : Fin 9, (if i = j then (3280 : ℝ) / 10 ^ 5 else 0) * ω i * ω j =
        (3280 / 10 ^ 5 : ℝ) * nsq ω := by
      unfold nsq; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp [sq]; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [A, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hdiag]
  rw [hAeq] at hq
  linarith

set_option maxHeartbeats 600000 in
/-- **Cubic spectral bound:** `|∑ a b c, C_R a b c ω a ω b ω c| ≤ (13535 / 10000) · nsq ω · √(nsq ω)`. -/
theorem cubic_bound (ω : Fin 9 → ℝ) :
    |∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C_R a b c * ω a * ω b * ω c| ≤
      (13535 / 10000 : ℝ) * nsq ω * √(nsq ω) := by
  set s : Fin 9 → ℝ := fun a => ((saNums a + epsCNums a : ℤ) : ℝ) / 10 ^ 5
  have hs : ∀ (a : Fin 9) (v : Fin 9 → ℝ),
      |∑ b : Fin 9, ∑ c : Fin 9, C_R a b c * v b * v c| ≤ s a * nsq v := by
    intro a v
    obtain ⟨hDp, hDm, hFp_int, hFm_int⟩ := C_ldlt_ok a
    have heps_nn : (0 : ℝ) ≤ (epsCNums a : ℝ) / 10 ^ 5 := by
      have : 0 ≤ epsCNums a := by fin_cases a <;> decide
      exact div_nonneg (Int.cast_nonneg this) (by norm_num)
    have hdiag : ∑ i : Fin 9, ∑ j : Fin 9,
        (if i = j then (saNums a : ℝ) / 10 ^ 5 else 0) * v i * v j =
        ((saNums a : ℝ) / 10 ^ 5) * nsq v := by
      unfold nsq; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp [sq]; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    -- Upper bound: ∑ C_R a b c v b v c ≤ s a * nsq v (using LpC, DpC on sa*I - C_R a)
    have hup : ∑ b : Fin 9, ∑ c : Fin 9, C_R a b c * v b * v c ≤ s a * nsq v := by
      set Ap : Fin 9 → Fin 9 → ℝ := fun i j => (if i = j then (saNums a : ℝ) / 10 ^ 5 else 0) - C_R a i j
      set Lp : Fin 9 → Fin 9 → ℝ := fun i k => (LpC a i k : ℝ) / 10 ^ 5
      set Dp : Fin 9 → ℝ := fun k => (DpC a k : ℝ) / 10 ^ 5
      have hDp' : ∀ k, 0 ≤ Dp k := fun k => div_nonneg (Int.cast_nonneg (hDp k)) (by norm_num)
      have hFp : ∑ i : Fin 9, ∑ j : Fin 9, (Ap i j - ∑ k : Fin 9, Lp i k * Dp k * Lp j k) ^ 2 ≤
          ((epsCNums a : ℝ) / 10 ^ 5) ^ 2 := by
        have hle : ∑ i : Fin 9, ∑ j : Fin 9,
            ((91008 * 10 ^ 15 : ℝ) * (Ap i j - ∑ k : Fin 9, Lp i k * Dp k * Lp j k)) ^ 2 ≤
            ((epsCNums a : ℝ) * 91008 * 10 ^ 10) ^ 2 := by
          have hcast : (((sum9I (fun i => sum9I (fun j =>
              let e := (C_tbl a i j).encl
              let diag := if i = j then saNums a * 91008 * 10000000000 else 0
              let d := maxAbsSub (diag - 10 * e.2) (diag - 10 * e.1) (91008 * ldltEntry (LpC a) (DpC a) i j)
              d * d)) : ℤ) : ℝ)) ≤ ((((epsCNums a * 91008 * 10000000000) ^ 2 : ℤ) : ℝ)) :=
            Int.cast_le.2 hFp_int
          rw [sum9I_cast] at hcast; simp_rw [sum9I_cast] at hcast
          have hterm : ∀ i j : Fin 9,
              ((91008 * 10 ^ 15 : ℝ) * (Ap i j - ∑ k : Fin 9, Lp i k * Dp k * Lp j k)) ^ 2 ≤
              ((let e := (C_tbl a i j).encl
                let diag := if i = j then saNums a * 91008 * 10000000000 else 0
                let d := maxAbsSub (diag - 10 * e.2) (diag - 10 * e.1) (91008 * ldltEntry (LpC a) (DpC a) i j)
                d * d : ℤ) : ℝ) := by
            intro i j
            have he := (C_tbl a i j).encl_sound
            set e := (C_tbl a i j).encl
            set diag : ℤ := if i = j then saNums a * 91008 * 10000000000 else 0
            have hAx : (91008 * 10 ^ 15 : ℝ) * Ap i j = (diag : ℝ) - 10 * (10 ^ 10 * (C_tbl a i j).eval) := by
              simp only [Ap, C_R, diag]; split_ifs <;> push_cast <;> ring
            have hlo : ((diag - 10 * e.2 : ℤ) : ℝ) ≤ (91008 * 10 ^ 15 : ℝ) * Ap i j := by
              rw [hAx]; push_cast; linarith [he.2]
            have hhi : (91008 * 10 ^ 15 : ℝ) * Ap i j ≤ ((diag - 10 * e.1 : ℤ) : ℝ) := by
              rw [hAx]; push_cast; linarith [he.1]
            have hL : (91008 * 10 ^ 15 : ℝ) * (∑ k : Fin 9, Lp i k * Dp k * Lp j k) =
                ((91008 * ldltEntry (LpC a) (DpC a) i j : ℤ) : ℝ) := by
              rw [← ldltEntry_cast (LpC a) (DpC a) i j]; push_cast; ring
            have habs := abs_sub_le_maxAbsSub hlo hhi (v := 91008 * ldltEntry (LpC a) (DpC a) i j)
            rw [← hL, ← mul_sub] at habs
            have hsq : |91008 * 10 ^ 15 * (Ap i j - ∑ k, Lp i k * Dp k * Lp j k)| ^ 2 ≤
                (maxAbsSub (diag - 10 * e.2) (diag - 10 * e.1) (91008 * ldltEntry (LpC a) (DpC a) i j) : ℝ) ^ 2 :=
              sq_le_sq.2 (by rw [abs_abs]; exact habs.trans (le_abs_self _))
            rw [sq_abs] at hsq
            simpa [sq, Int.cast_mul] using hsq
          exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans (hcast.trans (le_of_eq (by push_cast; ring)))
        have hfac : ∑ i : Fin 9, ∑ j : Fin 9,
            ((91008 * 10 ^ 15 : ℝ) * (Ap i j - ∑ k : Fin 9, Lp i k * Dp k * Lp j k)) ^ 2 =
            (91008 * 10 ^ 15 : ℝ) ^ 2 * ∑ i : Fin 9, ∑ j : Fin 9, (Ap i j - ∑ k : Fin 9, Lp i k * Dp k * Lp j k) ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hfac] at hle
        have hpos2 : (0 : ℝ) < (91008 * 10 ^ 15 : ℝ) ^ 2 := by positivity
        nlinarith
      have hq := quadForm_ge_of_ldlt hDp' heps_nn hFp v
      have hAeq : ∑ i : Fin 9, ∑ j : Fin 9, Ap i j * v i * v j =
          ((saNums a : ℝ) / 10 ^ 5) * nsq v - ∑ i : Fin 9, ∑ j : Fin 9, C_R a i j * v i * v j := by
        simp only [Ap, sub_mul, Finset.sum_sub_distrib]; rw [hdiag]
      rw [hAeq] at hq
      simp only [s, Int.cast_add]; linarith
    -- Lower bound: -s a * nsq v ≤ ∑ C_R a b c v b v c (using LmC, DmC on sa*I + C_R a)
    have hlo : -(s a * nsq v) ≤ ∑ b : Fin 9, ∑ c : Fin 9, C_R a b c * v b * v c := by
      set Am : Fin 9 → Fin 9 → ℝ := fun i j => (if i = j then (saNums a : ℝ) / 10 ^ 5 else 0) + C_R a i j
      set Lm : Fin 9 → Fin 9 → ℝ := fun i k => (LmC a i k : ℝ) / 10 ^ 5
      set Dm : Fin 9 → ℝ := fun k => (DmC a k : ℝ) / 10 ^ 5
      have hDm' : ∀ k, 0 ≤ Dm k := fun k => div_nonneg (Int.cast_nonneg (hDm k)) (by norm_num)
      have hFm : ∑ i : Fin 9, ∑ j : Fin 9, (Am i j - ∑ k : Fin 9, Lm i k * Dm k * Lm j k) ^ 2 ≤
          ((epsCNums a : ℝ) / 10 ^ 5) ^ 2 := by
        have hle : ∑ i : Fin 9, ∑ j : Fin 9,
            ((91008 * 10 ^ 15 : ℝ) * (Am i j - ∑ k : Fin 9, Lm i k * Dm k * Lm j k)) ^ 2 ≤
            ((epsCNums a : ℝ) * 91008 * 10 ^ 10) ^ 2 := by
          have hcast : (((sum9I (fun i => sum9I (fun j =>
              let e := (C_tbl a i j).encl
              let diag := if i = j then saNums a * 91008 * 10000000000 else 0
              let d := maxAbsSub (diag + 10 * e.1) (diag + 10 * e.2) (91008 * ldltEntry (LmC a) (DmC a) i j)
              d * d)) : ℤ) : ℝ)) ≤ ((((epsCNums a * 91008 * 10000000000) ^ 2 : ℤ) : ℝ)) :=
            Int.cast_le.2 hFm_int
          rw [sum9I_cast] at hcast; simp_rw [sum9I_cast] at hcast
          have hterm : ∀ i j : Fin 9,
              ((91008 * 10 ^ 15 : ℝ) * (Am i j - ∑ k : Fin 9, Lm i k * Dm k * Lm j k)) ^ 2 ≤
              ((let e := (C_tbl a i j).encl
                let diag := if i = j then saNums a * 91008 * 10000000000 else 0
                let d := maxAbsSub (diag + 10 * e.1) (diag + 10 * e.2) (91008 * ldltEntry (LmC a) (DmC a) i j)
                d * d : ℤ) : ℝ) := by
            intro i j
            have he := (C_tbl a i j).encl_sound
            set e := (C_tbl a i j).encl
            set diag : ℤ := if i = j then saNums a * 91008 * 10000000000 else 0
            have hAx : (91008 * 10 ^ 15 : ℝ) * Am i j = (diag : ℝ) + 10 * (10 ^ 10 * (C_tbl a i j).eval) := by
              simp only [Am, C_R, diag]; split_ifs <;> push_cast <;> ring
            have hlo' : ((diag + 10 * e.1 : ℤ) : ℝ) ≤ (91008 * 10 ^ 15 : ℝ) * Am i j := by
              rw [hAx]; push_cast; linarith [he.1]
            have hhi' : (91008 * 10 ^ 15 : ℝ) * Am i j ≤ ((diag + 10 * e.2 : ℤ) : ℝ) := by
              rw [hAx]; push_cast; linarith [he.2]
            have hL : (91008 * 10 ^ 15 : ℝ) * (∑ k : Fin 9, Lm i k * Dm k * Lm j k) =
                ((91008 * ldltEntry (LmC a) (DmC a) i j : ℤ) : ℝ) := by
              rw [← ldltEntry_cast (LmC a) (DmC a) i j]; push_cast; ring
            have habs := abs_sub_le_maxAbsSub hlo' hhi' (v := 91008 * ldltEntry (LmC a) (DmC a) i j)
            rw [← hL, ← mul_sub] at habs
            have hsq : |91008 * 10 ^ 15 * (Am i j - ∑ k, Lm i k * Dm k * Lm j k)| ^ 2 ≤
                (maxAbsSub (diag + 10 * e.1) (diag + 10 * e.2) (91008 * ldltEntry (LmC a) (DmC a) i j) : ℝ) ^ 2 :=
              sq_le_sq.2 (by rw [abs_abs]; exact habs.trans (le_abs_self _))
            rw [sq_abs] at hsq
            simpa [sq, Int.cast_mul] using hsq
          exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans (hcast.trans (le_of_eq (by push_cast; ring)))
        have hfac : ∑ i : Fin 9, ∑ j : Fin 9,
            ((91008 * 10 ^ 15 : ℝ) * (Am i j - ∑ k : Fin 9, Lm i k * Dm k * Lm j k)) ^ 2 =
            (91008 * 10 ^ 15 : ℝ) ^ 2 * ∑ i : Fin 9, ∑ j : Fin 9, (Am i j - ∑ k : Fin 9, Lm i k * Dm k * Lm j k) ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hfac] at hle
        have hpos2 : (0 : ℝ) < (91008 * 10 ^ 15 : ℝ) ^ 2 := by positivity
        nlinarith
      have hq := quadForm_ge_of_ldlt hDm' heps_nn hFm v
      have hAeq : ∑ i : Fin 9, ∑ j : Fin 9, Am i j * v i * v j =
          ((saNums a : ℝ) / 10 ^ 5) * nsq v + ∑ i : Fin 9, ∑ j : Fin 9, C_R a i j * v i * v j := by
        simp only [Am, add_mul, Finset.sum_add_distrib]; rw [hdiag]
      rw [hAeq] at hq
      simp only [s, Int.cast_add]; linarith
    exact abs_le.2 ⟨hlo, hup⟩
  have hcub := cubic_abs_le_of_slices hs ω
  have hsum_s : ∑ a : Fin 9, s a ^ 2 ≤ (13535 / 10000 : ℝ) ^ 2 := by
    have hcast : ((sum9I (fun a => (saNums a + epsCNums a) ^ 2) : ℤ) : ℝ) ≤ ((135350 ^ 2 : ℤ) : ℝ) :=
      Int.cast_le.2 cspec_sum_ok
    rw [sum9I_cast] at hcast
    have hsc : ∑ a : Fin 9, s a ^ 2 = (∑ a : Fin 9, (((saNums a + epsCNums a) ^ 2 : ℤ) : ℝ)) / (10 ^ 10 : ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
      simp only [s]; push_cast; ring
    rw [hsc]
    have hpos : (0 : ℝ) < 10 ^ 10 := by norm_num
    rw [div_le_iff₀ hpos]
    exact hcast.trans (by norm_num)
  have hsqrt : √(∑ a : Fin 9, s a ^ 2) ≤ 13535 / 10000 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 13535 / 10000)]
    exact sqrt_le_sqrt hsum_s
  have hnn : 0 ≤ nsq ω * √(nsq ω) := mul_nonneg (nsq_nonneg ω) (sqrt_nonneg _)
  calc |∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C_R a b c * ω a * ω b * ω c|
      ≤ √(∑ a : Fin 9, s a ^ 2) * (nsq ω * √(nsq ω)) := by linarith
    _ ≤ (13535 / 10000 : ℝ) * (nsq ω * √(nsq ω)) := mul_le_mul_of_nonneg_right hsqrt hnn
    _ = (13535 / 10000 : ℝ) * nsq ω * √(nsq ω) := by ring

/-! ### Section 6: Block norms, wedge validity, multiplier positivity, and quartic remainder -/

lemma vnorm_omegaBlock_zero (ω : Fin 9 → ℝ) : vnorm (omegaBlock ω 0) = 0 := by
  simp [vnorm, omegaBlock, dot]

lemma vnorm_omegaBlock_sq_le (ω : Fin 9 → ℝ) (q : Fin 4) :
    vnorm (omegaBlock ω q) ^ 2 ≤ nsq ω := by
  rw [vnorm_sq]
  fin_cases q <;> simp [omegaBlock, dot, nsq, Fin.sum_univ_succ] <;> nlinarith

lemma vnorm_omegaBlock_le (ω : Fin 9 → ℝ) (q : Fin 4) :
    vnorm (omegaBlock ω q) ≤ √(nsq ω) := by
  rw [← sqrt_sq (vnorm_nonneg _)]
  exact sqrt_le_sqrt (vnorm_omegaBlock_sq_le ω q)

lemma vnorm_omegaBlock_pair_sq_le (ω : Fin 9 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    vnorm (omegaBlock ω i) ^ 2 + vnorm (omegaBlock ω j) ^ 2 ≤ nsq ω := by
  rw [vnorm_sq, vnorm_sq]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [omegaBlock, dot, nsq, Fin.sum_univ_succ]; nlinarith)

lemma vnorm_omegaBlock_add_le (ω : Fin 9 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    vnorm (omegaBlock ω j) + vnorm (omegaBlock ω i) ≤ √2 * √(nsq ω) := by
  have h1 := vnorm_omegaBlock_pair_sq_le ω hij
  have hsq : (vnorm (omegaBlock ω j) + vnorm (omegaBlock ω i)) ^ 2 ≤ (√2 * √(nsq ω)) ^ 2 := by
    rw [mul_pow, sqrt2_sq, sq_sqrt (nsq_nonneg ω)]
    nlinarith [sq_nonneg (vnorm (omegaBlock ω j) - vnorm (omegaBlock ω i))]
  have hnn1 : 0 ≤ vnorm (omegaBlock ω j) + vnorm (omegaBlock ω i) := add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)
  have hnn2 : 0 ≤ √2 * √(nsq ω) := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  rw [← sqrt_sq hnn1, ← sqrt_sq hnn2]; exact sqrt_le_sqrt hsq

/-- Every active contact is wedge-valid on the center ball `nsq ω ≤ rhoIn ^ 2`, hence `contactH m ω ≥ 0`
    for any local packing `n4LocalModel.Pack ω`. -/
lemma contactH_nonneg_ball {ω : Fin 9 → ℝ} (hP : n4LocalModel.Pack ω) (hn : nsq ω ≤ rhoIn ^ 2)
    (m : Fin 24) : 0 ≤ contactH m ω := by
  set B : Box := ⟨ω, ω⟩
  have hmem : B.Mem ω := fun i => ⟨le_rfl, le_rfl⟩
  have hwedge : contactWedge B m := by
    intro ω' hω' o
    have hωeq : ω' = ω := funext fun i => le_antisymm (hω' i).2 (hω' i).1
    subst ω'
    obtain ⟨hi, hj, he, _, _, _⟩ := specsI_match m
    have ⟨hd_pos, hmarg⟩ := wedge_margin_ok m o
    set s := specsI m
    set njK := candNormalKI s.j (otherEdgeI s.e o)
    set PK := contactPKI_tbl m
    have hnj_ev : kVecEval njK = fun k => 4 * contactO m o k := by
      unfold njK contactO; rw [candNormalKI_eval, hj, he, otherEdgeI_eq]
    have hP_ev : kVecEval PK = fun k => 20 * contactP m k := contactPKI_tbl_eval m
    have hdot_ev : (kDot njK PK).eval = 80 * dot (contactO m o) (contactP m) := by
      rw [kDot_eval, hnj_ev, hP_ev]; unfold dot; ring
    have hn2_ev : (kDot njK njK).eval = 16 * vnorm (contactO m o) ^ 2 := by
      rw [kDot_eval, hnj_ev, vnorm_sq]; unfold dot; ring
    have hP2_ev : (kDot PK PK).eval = 400 * vnorm (contactP m) ^ 2 := by
      rw [kDot_eval, hP_ev, vnorm_sq]; unfold dot; ring
    have hd_lo : (((kDot njK PK).encl.1 : ℤ) : ℝ) / 10 ^ 10 ≤ 80 * dot (contactO m o) (contactP m) := by
      rw [← hdot_ev]; exact (kDot njK PK).encl_sound.1
    have hn2_hi : 16 * vnorm (contactO m o) ^ 2 ≤ (((kDot njK njK).encl.2 : ℤ) : ℝ) / 10 ^ 10 := by
      rw [← hn2_ev]; exact (kDot njK njK).encl_sound.2
    have hP2_hi : 400 * vnorm (contactP m) ^ 2 ≤ (((kDot PK PK).encl.2 : ℤ) : ℝ) / 10 ^ 10 := by
      rw [← hP2_ev]; exact (kDot PK PK).encl_sound.2
    have hmargR : (31 : ℝ) * 31 * (((kDot njK njK).encl.2 : ℤ) : ℝ) * (((kDot PK PK).encl.2 : ℤ) : ℝ) <
        (1000 * (((kDot njK PK).encl.1 : ℤ) : ℝ)) ^ 2 := by exact_mod_cast hmarg
    have hd_posR : (0 : ℝ) < (((kDot njK PK).encl.1 : ℤ) : ℝ) := by exact_mod_cast hd_pos
    -- Perturbation factor: tj + ti + (tj^2 + ti^2)/2 ≤ 31 / 1000
    set wj := omegaBlock ω (contactSpecs m).j
    set wi := omegaBlock ω (contactSpecs m).i
    have hr : √(nsq ω) ≤ rhoIn := by
      rw [← sqrt_sq rhoIn_pos.le]; exact sqrt_le_sqrt hn
    have hsum_w : vnorm wj + vnorm wi ≤ √2 * rhoIn :=
      (vnorm_omegaBlock_add_le ω (contactSpecs m).hij).trans (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _))
    have hsq_w : vnorm wj ^ 2 + vnorm wi ^ 2 ≤ rhoIn ^ 2 :=
      (vnorm_omegaBlock_pair_sq_le ω (contactSpecs m).hij.symm).trans hn
    have hpert_fac : vnorm wj + vnorm wi + (vnorm wj ^ 2 + vnorm wi ^ 2) / 2 ≤ 31 / 1000 := by
      have h2hi : √2 ≤ 14142135624 / 10 ^ 10 := sqrt2_bounds.2
      unfold rhoIn at hsum_w hsq_w
      nlinarith
    have hpert := abs_rot_dot_sub_le wj wi (contactO m o) (contactP m)
    have hprod_lt : (31 / 1000 : ℝ) * (vnorm (contactO m o) * vnorm (contactP m)) <
        dot (contactO m o) (contactP m) := by
      have hsq_lt : ((31 / 1000 : ℝ) * (80 * (vnorm (contactO m o) * vnorm (contactP m)))) ^ 2 <
          (80 * dot (contactO m o) (contactP m)) ^ 2 := by
        have h1 : (80 * (vnorm (contactO m o) * vnorm (contactP m))) ^ 2 =
            (16 * vnorm (contactO m o) ^ 2) * (400 * vnorm (contactP m) ^ 2) := by ring
        have h2 : (16 * vnorm (contactO m o) ^ 2) * (400 * vnorm (contactP m) ^ 2) ≤
            ((((kDot njK njK).encl.2 : ℤ) : ℝ) / 10 ^ 10) * ((((kDot PK PK).encl.2 : ℤ) : ℝ) / 10 ^ 10) :=
          mul_le_mul hn2_hi hP2_hi (by positivity) (by linarith [sq_nonneg (vnorm (contactO m o))])
        have h3 : ((((kDot njK PK).encl.1 : ℤ) : ℝ) / 10 ^ 10) ^ 2 ≤ (80 * dot (contactO m o) (contactP m)) ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_pos (by positivity), abs_of_pos (by linarith [div_pos hd_posR (by positivity : (0 : ℝ) < 10 ^ 10)])]; exact hd_lo)
        have h4 : (31 / 1000 : ℝ) ^ 2 * (((((kDot njK njK).encl.2 : ℤ) : ℝ) / 10 ^ 10) *
            ((((kDot PK PK).encl.2 : ℤ) : ℝ) / 10 ^ 10)) <
            ((((kDot njK PK).encl.1 : ℤ) : ℝ) / 10 ^ 10) ^ 2 := by
          have hden : (0 : ℝ) < (1000 * (10 ^ 10 : ℝ)) ^ 2 := by positivity
          rw [show (31 / 1000 : ℝ) ^ 2 * (((((kDot njK njK).encl.2 : ℤ) : ℝ) / 10 ^ 10) *
              ((((kDot PK PK).encl.2 : ℤ) : ℝ) / 10 ^ 10)) =
              (31 * 31 * (((kDot njK njK).encl.2 : ℤ) : ℝ) * (((kDot PK PK).encl.2 : ℤ) : ℝ)) /
              (1000 * (10 ^ 10 : ℝ)) ^ 2 by ring,
              show ((((kDot njK PK).encl.1 : ℤ) : ℝ) / 10 ^ 10) ^ 2 =
              (1000 * (((kDot njK PK).encl.1 : ℤ) : ℝ)) ^ 2 / (1000 * (10 ^ 10 : ℝ)) ^ 2 by ring]
          exact div_lt_div_of_pos_right hmargR hden
        have h12 : ((31 / 1000 : ℝ) * (80 * (vnorm (contactO m o) * vnorm (contactP m)))) ^ 2 ≤
            (31 / 1000 : ℝ) ^ 2 * (((((kDot njK njK).encl.2 : ℤ) : ℝ) / 10 ^ 10) *
            ((((kDot PK PK).encl.2 : ℤ) : ℝ) / 10 ^ 10)) := by
          rw [mul_pow, h1]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        exact (h12.trans_lt h4).trans_le h3
      have hdot_pos : 0 < dot (contactO m o) (contactP m) := by linarith [div_pos hd_posR (by positivity : (0 : ℝ) < 10 ^ 10)]
      have hl_nn : 0 ≤ (31 / 1000 : ℝ) * (80 * (vnorm (contactO m o) * vnorm (contactP m))) :=
        mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _)))
      have h80 : (31 / 1000 : ℝ) * (80 * (vnorm (contactO m o) * vnorm (contactP m))) <
          80 * dot (contactO m o) (contactP m) := by nlinarith
      linarith
    have hlo_dot : dot (contactO m o) (contactP m) -
        (vnorm wj + vnorm wi + (vnorm wj ^ 2 + vnorm wi ^ 2) / 2) * (vnorm (contactO m o) * vnorm (contactP m)) ≤
        dot ((localE ω (contactSpecs m).j).mulVec (contactO m o))
            ((localE ω (contactSpecs m).i).mulVec (contactP m)) := by
      unfold localE; linarith [(abs_le.1 hpert).1]
    have hmul_le : (vnorm wj + vnorm wi + (vnorm wj ^ 2 + vnorm wi ^ 2) / 2) * (vnorm (contactO m o) * vnorm (contactP m)) ≤
        (31 / 1000 : ℝ) * (vnorm (contactO m o) * vnorm (contactP m)) :=
      mul_le_mul_of_nonneg_right hpert_fac (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
    linarith
  exact n4_wedge_sound B m ω hwedge hmem hP

lemma J2_KI_eval (m : Fin 24) : (J2_KI m).eval = 6400 * ∑ a : Fin 9, J_R m a ^ 2 := by
  have h1 : ∀ a : Fin 9, ((J_KI_tbl m a).mul (J_KI_tbl m a)).eval = 6400 * J_R m a ^ 2 := by
    intro a; rw [KInt.eval_mul, ← J_KI_tbl_eq]; unfold J_R; ring
  unfold J2_KI
  simp [KInt.eval_add, h1, Fin.sum_univ_succ]; ring

/-- Every effective multiplier `λ_m − (11/10)(J_m · ω)` is positive on `nsq ω ≤ rhoIn ^ 2`. -/
lemma mult_pos_ball {ω : Fin 9 → ℝ} (hn : nsq ω ≤ rhoIn ^ 2) (m : Fin 24) :
    0 < lamR m - (11 / 10 : ℝ) * ∑ a : Fin 9, J_R m a * ω a := by
  have ⟨hlam_pos, hmult⟩ := mult_pos_ok m
  have hlam_lo : (((lamKI m).encl.1 : ℤ) : ℝ) / (79000 * 10 ^ 10) ≤ lamR m := by
    unfold lamR; have := (lamKI m).encl_sound.1; linarith
  have hJ2_hi : 6400 * ∑ a : Fin 9, J_R m a ^ 2 ≤ (((J2_KI m).encl.2 : ℤ) : ℝ) / 10 ^ 10 := by
    rw [← J2_KI_eval m]; exact (J2_KI m).encl_sound.2
  have hcs := fin9_abs_dot_le (J_R m) ω
  have hr : √(nsq ω) ≤ rhoIn := by rw [← sqrt_sq rhoIn_pos.le]; exact sqrt_le_sqrt hn
  have hmultR : ((79 * 583 : ℝ) ^ 2) * (((J2_KI m).encl.2 : ℤ) : ℝ) * 10 ^ 10 <
      (2000 * (((lamKI m).encl.1 : ℤ) : ℝ)) ^ 2 := by exact_mod_cast hmult
  have hlam_posR : (0 : ℝ) < (((lamKI m).encl.1 : ℤ) : ℝ) := by exact_mod_cast hlam_pos
  have hterm_lt : (11 / 10 : ℝ) * rhoIn * √(∑ a : Fin 9, J_R m a ^ 2) < lamR m := by
    have hsq_lt : ((11 / 10 : ℝ) * rhoIn * √(∑ a : Fin 9, J_R m a ^ 2)) ^ 2 <
        ((((lamKI m).encl.1 : ℤ) : ℝ) / (79000 * 10 ^ 10)) ^ 2 := by
      rw [mul_pow, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      unfold rhoIn
      have hpos : (0 : ℝ) < (79000 * 2000 * 10 ^ 10 : ℝ) ^ 2 := by positivity
      nlinarith
    have hnn1 : 0 ≤ (11 / 10 : ℝ) * rhoIn * √(∑ a : Fin 9, J_R m a ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) rhoIn_pos.le) (sqrt_nonneg _)
    have hpos2 : 0 < (((lamKI m).encl.1 : ℤ) : ℝ) / (79000 * 10 ^ 10) := by positivity
    have hlt : (11 / 10 : ℝ) * rhoIn * √(∑ a : Fin 9, J_R m a ^ 2) <
        (((lamKI m).encl.1 : ℤ) : ℝ) / (79000 * 10 ^ 10) := by nlinarith
    exact hlt.trans_le hlam_lo
  have habs_le : (11 / 10 : ℝ) * |∑ a : Fin 9, J_R m a * ω a| ≤
      (11 / 10 : ℝ) * rhoIn * √(∑ a : Fin 9, J_R m a ^ 2) := by
    calc (11 / 10 : ℝ) * |∑ a : Fin 9, J_R m a * ω a|
        ≤ (11 / 10 : ℝ) * (√(∑ a : Fin 9, J_R m a ^ 2) * √(nsq ω)) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ (11 / 10 : ℝ) * (√(∑ a : Fin 9, J_R m a ^ 2) * rhoIn) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _)) (by norm_num)
      _ = _ := by ring
  linarith [le_abs_self (∑ a : Fin 9, J_R m a * ω a)]

/-- The weighted center-ball function `S(ω) = ∑ m, (λ_m − (11/10)(J_m · ω)) h_m(ω)`. -/
noncomputable def centerS (ω : Fin 9 → ℝ) : ℝ :=
  ∑ m : Fin 24, (lamR m - (11 / 10 : ℝ) * ∑ a : Fin 9, J_R m a * ω a) * contactH m ω

lemma centerS_nonneg {ω : Fin 9 → ℝ} (hP : n4LocalModel.Pack ω) (hn : nsq ω ≤ rhoIn ^ 2) :
    0 ≤ centerS ω :=
  Finset.sum_nonneg fun m _ => mul_nonneg (mult_pos_ball hn m).le (contactH_nonneg_ball hP hn m)

private lemma ub_tables_real (m : Fin 24) :
    vnorm (contactN m) * vnorm (contactP m) ≤ (nP_ub m : ℝ) / 10 ^ 4 ∧
    √(∑ a : Fin 9, J_R m a ^ 2) ≤ (Jn_ub m : ℝ) / 10 ^ 4 ∧
    lamR m ≤ (lam_ub m : ℝ) / 10 ^ 4 ∧
    0 ≤ lamR m := by
  obtain ⟨hnP0, hJn0, hlam0, hnP_i, hJn_i, hlam_i⟩ := ub_tables_ok m
  have hn2 : 16 * vnorm (contactN m) ^ 2 ≤ (((kDot (contactNKI_tbl m) (contactNKI_tbl m)).encl.2 : ℤ) : ℝ) / 10 ^ 10 := by
    have h := (kDot (contactNKI_tbl m) (contactNKI_tbl m)).encl_sound.2
    rw [kDot_eval, contactNKI_tbl_eval] at h
    have hs : dot (fun k => 4 * contactN m k) (fun k => 4 * contactN m k) = 16 * vnorm (contactN m) ^ 2 := by
      rw [vnorm_sq]; unfold dot; ring
    linarith
  have hP2 : 400 * vnorm (contactP m) ^ 2 ≤ (((kDot (contactPKI_tbl m) (contactPKI_tbl m)).encl.2 : ℤ) : ℝ) / 10 ^ 10 := by
    have h := (kDot (contactPKI_tbl m) (contactPKI_tbl m)).encl_sound.2
    rw [kDot_eval, contactPKI_tbl_eval] at h
    have hs : dot (fun k => 20 * contactP m k) (fun k => 20 * contactP m k) = 400 * vnorm (contactP m) ^ 2 := by
      rw [vnorm_sq]; unfold dot; ring
    linarith
  have hJ2 : 6400 * ∑ a : Fin 9, J_R m a ^ 2 ≤ (((J2_KI m).encl.2 : ℤ) : ℝ) / 10 ^ 10 := by
    rw [← J2_KI_eval m]; exact (J2_KI m).encl_sound.2
  have hlam_hi : lamR m ≤ (((lamKI m).encl.2 : ℤ) : ℝ) / (79000 * 10 ^ 10) := by
    unfold lamR; linarith [(lamKI m).encl_sound.2]
  have hlam_lo : 0 ≤ lamR m := by
    have hpos : (0 : ℝ) < (((lamKI m).encl.1 : ℤ) : ℝ) := by exact_mod_cast (mult_pos_ok m).1
    unfold lamR; linarith [(lamKI m).encl_sound.1]
  have hnP_R : (10 ^ 8 : ℝ) * (((kDot (contactNKI_tbl m) (contactNKI_tbl m)).encl.2 : ℤ) : ℝ) *
      (((kDot (contactPKI_tbl m) (contactPKI_tbl m)).encl.2 : ℤ) : ℝ) ≤
      ((nP_ub m : ℝ) ^ 2) * 6400 * (10 ^ 10 : ℝ) ^ 2 := by exact_mod_cast hnP_i
  have hJn_R : (10 ^ 8 : ℝ) * (((J2_KI m).encl.2 : ℤ) : ℝ) ≤
      ((Jn_ub m : ℝ) ^ 2) * 6400 * (10 ^ 10 : ℝ) := by exact_mod_cast hJn_i
  have hlam_R : (10 ^ 4 : ℝ) * (((lamKI m).encl.2 : ℤ) : ℝ) ≤
      (lam_ub m : ℝ) * 79000 * (10 ^ 10 : ℝ) := by exact_mod_cast hlam_i
  refine ⟨?_, ?_, ?_, hlam_lo⟩
  · have hsq : (vnorm (contactN m) * vnorm (contactP m)) ^ 2 ≤ ((nP_ub m : ℝ) / 10 ^ 4) ^ 2 := by
      have hm := mul_le_mul hn2 hP2 (by positivity) (by linarith [sq_nonneg (vnorm (contactN m))])
      have hpos : (0 : ℝ) < 6400 * (10 ^ 10 : ℝ) ^ 2 * 10 ^ 8 := by positivity
      nlinarith
    have h1 : 0 ≤ vnorm (contactN m) * vnorm (contactP m) := mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _)
    have h2 : 0 ≤ (nP_ub m : ℝ) / 10 ^ 4 := div_nonneg (Int.cast_nonneg hnP0) (by norm_num)
    nlinarith
  · have hsq : √(∑ a : Fin 9, J_R m a ^ 2) ^ 2 ≤ ((Jn_ub m : ℝ) / 10 ^ 4) ^ 2 := by
      rw [sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hpos : (0 : ℝ) < 6400 * (10 ^ 10 : ℝ) * 10 ^ 8 := by positivity
      nlinarith
    have h2 : 0 ≤ (Jn_ub m : ℝ) / 10 ^ 4 := div_nonneg (Int.cast_nonneg hJn0) (by norm_num)
    nlinarith [sqrt_nonneg (∑ a : Fin 9, J_R m a ^ 2)]
  · have hpos : (0 : ℝ) < 79000 * 10 ^ 10 * 10 ^ 4 := by positivity
    nlinarith

set_option maxHeartbeats 600000 in
/-- **Quartic remainder bound:** on `nsq ω ≤ rhoIn ^ 2`,
    `|S(ω) − ωᵀ M ω − C(ω, ω, ω)| ≤ (87 / 10) · (nsq ω)²`. -/
theorem rem4_bound {ω : Fin 9 → ℝ} (hn : nsq ω ≤ rhoIn ^ 2) :
    |centerS ω - (∑ a : Fin 9, ∑ b : Fin 9, M_R a b * ω a * ω b) -
      (∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C_R a b c * ω a * ω b * ω c)| ≤
      (87 / 10 : ℝ) * nsq ω ^ 2 := by
  have hr : √(nsq ω) ≤ rhoIn := by rw [← sqrt_sq rhoIn_pos.le]; exact sqrt_le_sqrt hn
  have hr0 : 0 ≤ √(nsq ω) := sqrt_nonneg _
  have hdiff : centerS ω - (∑ a : Fin 9, ∑ b : Fin 9, M_R a b * ω a * ω b) -
      (∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, C_R a b c * ω a * ω b * ω c) =
      ∑ m : Fin 24,
        (lamR m * (contactH m ω - (tay1 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) +
          tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) +
          tay3 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m))) -
         (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) *
          (contactH m ω - (tay1 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) +
          tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m)))) := by
    rw [← quad_sum_eq ω, ← cubic_sum_eq ω]
    have h0 := jt_lam_zero ω
    unfold centerS
    have hcomb : ∑ m : Fin 24, (lamR m - (11 / 10 : ℝ) * ∑ a : Fin 9, J_R m a * ω a) * contactH m ω -
        ∑ m : Fin 24, (lamR m * tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) -
          (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) ^ 2) -
        ∑ m : Fin 24, (lamR m * tay3 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) -
          (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) *
            tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m)) =
        ∑ m : Fin 24, ((lamR m - (11 / 10 : ℝ) * ∑ a : Fin 9, J_R m a * ω a) * contactH m ω -
          (lamR m * tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) -
            (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) ^ 2) -
          (lamR m * tay3 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) -
            (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) *
              tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m)) -
          lamR m * (∑ a : Fin 9, J_R m a * ω a)) := by
      simp only [Finset.sum_sub_distrib, h0, sub_zero]
    rw [hcomb]
    apply Finset.sum_congr rfl; intro m _
    rw [tay1_eq_J m ω]; ring
  rw [hdiff]
  have hterm : ∀ m : Fin 24,
      |lamR m * (contactH m ω - (tay1 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) +
          tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) +
          tay3 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m))) -
       (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) *
          (contactH m ω - (tay1 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m) +
          tay2 (omegaBlock ω (contactSpecs m).j) (omegaBlock ω (contactSpecs m).i) (contactN m) (contactP m)))| ≤
      (((let s := specsI m
         let np := nP_ub m; let jn := Jn_ub m; let lm := lam_ub m
         if s.i = 0 ∨ s.j = 0 then lm * np * 1026 * 10 + 11 * jn * np * 1013 * 4
         else lm * np * 4145 * 10 + 11 * jn * np * 480 * 24 : ℤ) : ℝ) / (24000 * 10 ^ 9)) * nsq ω ^ 2 := by
    intro m
    obtain ⟨hi, hj, _, _, _, _⟩ := specsI_match m
    obtain ⟨hnP, hJn, hlam, hlam0⟩ := ub_tables_real m
    set wj := omegaBlock ω (contactSpecs m).j
    set wi := omegaBlock ω (contactSpecs m).i
    set s := vnorm wj + vnorm wi
    have hs0 : 0 ≤ s := add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)
    have hs_le_2 : s ≤ √2 * √(nsq ω) := vnorm_omegaBlock_add_le ω (contactSpecs m).hij
    have hs_half : s ≤ 1 / 2 := by
      have h2hi : √2 ≤ 14142135624 / 10 ^ 10 := sqrt2_bounds.2
      unfold rhoIn at hr
      nlinarith
    have hrem3 := abs_contact_sub_tay3_le (wj := wj) (wi := wi) (contact_dot_zero m) hs_half
    have hrem2 := abs_contact_sub_tay2_le (wj := wj) (wi := wi) (contact_dot_zero m) hs_half
    have hJdot : |∑ a : Fin 9, J_R m a * ω a| ≤ ((Jn_ub m : ℝ) / 10 ^ 4) * √(nsq ω) :=
      (fin9_abs_dot_le (J_R m) ω).trans (mul_le_mul_of_nonneg_right hJn hr0)
    have htri : |lamR m * (contactH m ω - (tay1 wj wi (contactN m) (contactP m) + tay2 wj wi (contactN m) (contactP m) + tay3 wj wi (contactN m) (contactP m))) -
        (11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) *
          (contactH m ω - (tay1 wj wi (contactN m) (contactP m) + tay2 wj wi (contactN m) (contactP m)))| ≤
        lamR m * ((s ^ 4 / 24) * (1 + (11 / 10 : ℝ) * s) * (vnorm (contactN m) * vnorm (contactP m))) +
        (11 / 10 : ℝ) * (((Jn_ub m : ℝ) / 10 ^ 4) * √(nsq ω)) *
          ((s ^ 3 / 6) * (1 + (3 / 5 : ℝ) * s) * (vnorm (contactN m) * vnorm (contactP m))) := by
      have hcontact : contactH m ω = -dot ((rodMat wj).mulVec (contactN m)) ((rodMat wi).mulVec (contactP m)) := rfl
      rw [hcontact]
      have h1 := abs_sub (lamR m * (-dot ((rodMat wj).mulVec (contactN m)) ((rodMat wi).mulVec (contactP m)) -
          (tay1 wj wi (contactN m) (contactP m) + tay2 wj wi (contactN m) (contactP m) + tay3 wj wi (contactN m) (contactP m))))
        ((11 / 10 : ℝ) * (∑ a : Fin 9, J_R m a * ω a) * (-dot ((rodMat wj).mulVec (contactN m)) ((rodMat wi).mulVec (contactP m)) -
          (tay1 wj wi (contactN m) (contactP m) + tay2 wj wi (contactN m) (contactP m))))
      rw [abs_mul, abs_of_nonneg hlam0, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 10)] at h1
      change |-dot ((rodMat wj).mulVec (contactN m)) ((rodMat wi).mulVec (contactP m)) -
        (tay1 wj wi (contactN m) (contactP m) + tay2 wj wi (contactN m) (contactP m) + tay3 wj wi (contactN m) (contactP m))| ≤
        (s ^ 4 / 24) * (1 + (11 / 10 : ℝ) * s) * (vnorm (contactN m) * vnorm (contactP m)) at hrem3
      change |-dot ((rodMat wj).mulVec (contactN m)) ((rodMat wi).mulVec (contactP m)) -
        (tay1 wj wi (contactN m) (contactP m) + tay2 wj wi (contactN m) (contactP m))| ≤
        (s ^ 3 / 6) * (1 + (3 / 5 : ℝ) * s) * (vnorm (contactN m) * vnorm (contactP m)) at hrem2
      have hb1 := mul_le_mul_of_nonneg_left hrem3 hlam0
      have hJn_nn : (0 : ℝ) ≤ (Jn_ub m : ℝ) := Int.cast_nonneg (ub_tables_ok m).2.1
      have hb2 := mul_le_mul (mul_le_mul_of_nonneg_left hJdot (by norm_num : (0 : ℝ) ≤ 11 / 10))
        hrem2 (abs_nonneg _) (by positivity)
      linarith
    have hnsq2 : √(nsq ω) ^ 4 = nsq ω ^ 2 := by
      have := sq_sqrt (nsq_nonneg ω); nlinarith
    have hnsq_r4 : √(nsq ω) * √(nsq ω) ^ 3 = nsq ω ^ 2 := by
      have := sq_sqrt (nsq_nonneg ω); nlinarith
    have h2hi : √2 ≤ 14142135624 / 10 ^ 10 := sqrt2_bounds.2
    dsimp only
    split_ifs with h0
    · -- Single-block contact: s ≤ √(nsq ω) ≤ rhoIn
      have hs_r : s ≤ √(nsq ω) := by
        rcases h0 with hi0 | hj0
        · have : vnorm wi = 0 := by simp [wi, ← hi, hi0, vnorm_omegaBlock_zero]
          simp only [s, this, add_zero]; exact vnorm_omegaBlock_le ω _
        · have : vnorm wj = 0 := by simp [wj, ← hj, hj0, vnorm_omegaBlock_zero]
          simp only [s, this, zero_add]; exact vnorm_omegaBlock_le ω _
      have hs_rho : s ≤ rhoIn := hs_r.trans hr
      have hc3 : (s ^ 4 / 24) * (1 + (11 / 10 : ℝ) * s) ≤ (1026 / 24000 : ℝ) * nsq ω ^ 2 := by
        have h4 : s ^ 4 ≤ √(nsq ω) ^ 4 := pow_le_pow_left₀ hs0 hs_r 4
        have hf : 1 + (6 / 5 : ℝ) * s ≤ 1026 / 1000 := by unfold rhoIn at hs_rho; linarith
        rw [hnsq2] at h4
        nlinarith [sq_nonneg (nsq ω)]
      have hc2 : (s ^ 3 / 6) * (1 + (3 / 5 : ℝ) * s) ≤ (1013 / 6000 : ℝ) * √(nsq ω) ^ 3 := by
        have h3 : s ^ 3 ≤ √(nsq ω) ^ 3 := pow_le_pow_left₀ hs0 hs_r 3
        have hf : 1 + (3 / 5 : ℝ) * s ≤ 1013 / 1000 := by unfold rhoIn at hs_rho; linarith
        nlinarith [pow_nonneg hr0 3]
      have hnp_nn : 0 ≤ vnorm (contactN m) * vnorm (contactP m) := mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _)
      have h1 : lamR m * ((s ^ 4 / 24) * (1 + (11 / 10 : ℝ) * s) * (vnorm (contactN m) * vnorm (contactP m))) ≤
          ((lam_ub m : ℝ) / 10 ^ 4) * (((1026 / 24000 : ℝ) * nsq ω ^ 2) * ((nP_ub m : ℝ) / 10 ^ 4)) := by
        apply mul_le_mul hlam (mul_le_mul hc3 hnP hnp_nn (by positivity)) (by positivity)
        exact div_nonneg (Int.cast_nonneg (ub_tables_ok m).2.2.1) (by norm_num)
      have h2 : (11 / 10 : ℝ) * (((Jn_ub m : ℝ) / 10 ^ 4) * √(nsq ω)) *
          ((s ^ 3 / 6) * (1 + (3 / 5 : ℝ) * s) * (vnorm (contactN m) * vnorm (contactP m))) ≤
          (11 / 10 : ℝ) * (((Jn_ub m : ℝ) / 10 ^ 4) * √(nsq ω)) *
          (((1013 / 6000 : ℝ) * √(nsq ω) ^ 3) * ((nP_ub m : ℝ) / 10 ^ 4)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul hc2 hnP hnp_nn (by positivity))
        have := Int.cast_nonneg (R := ℝ) (ub_tables_ok m).2.1; positivity
      have heq : ((lam_ub m : ℝ) / 10 ^ 4) * (((1026 / 24000 : ℝ) * nsq ω ^ 2) * ((nP_ub m : ℝ) / 10 ^ 4)) +
          (11 / 10 : ℝ) * (((Jn_ub m : ℝ) / 10 ^ 4) * √(nsq ω)) *
          (((1013 / 6000 : ℝ) * √(nsq ω) ^ 3) * ((nP_ub m : ℝ) / 10 ^ 4)) =
          (((lam_ub m * nP_ub m * 1026 * 10 + 11 * Jn_ub m * nP_ub m * 1013 * 4 : ℤ) : ℝ) / (24000 * 10 ^ 9)) * nsq ω ^ 2 := by
        push_cast; linear_combination ((11 * 1013 / (60000 * 10 ^ 8)) * (Jn_ub m : ℝ) * (nP_ub m : ℝ)) * hnsq_r4
      linarith
    · -- Two-block contact: s ≤ √2 * √(nsq ω) ≤ √2 * rhoIn
      have hs_rho : s ≤ √2 * rhoIn := hs_le_2.trans (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _))
      have hc3 : (s ^ 4 / 24) * (1 + (11 / 10 : ℝ) * s) ≤ (4145 / 24000 : ℝ) * nsq ω ^ 2 := by
        have h4 : s ^ 4 ≤ (√2 * √(nsq ω)) ^ 4 := pow_le_pow_left₀ hs0 hs_le_2 4
        have h4' : (√2 * √(nsq ω)) ^ 4 = 4 * nsq ω ^ 2 := by
          rw [mul_pow, hnsq2, show (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, sqrt2_sq]; norm_num
        have hf : 1 + (6 / 5 : ℝ) * s ≤ 4145 / 4000 := by unfold rhoIn at hs_rho; nlinarith
        rw [h4'] at h4
        nlinarith [sq_nonneg (nsq ω)]
      have hc2 : (s ^ 3 / 6) * (1 + (3 / 5 : ℝ) * s) ≤ (480 / 1000 : ℝ) * √(nsq ω) ^ 3 := by
        have h3 : s ^ 3 ≤ (√2 * √(nsq ω)) ^ 3 := pow_le_pow_left₀ hs0 hs_le_2 3
        have h3' : (√2 * √(nsq ω)) ^ 3 = (2 * √2) * √(nsq ω) ^ 3 := by
          rw [mul_pow, show (√2 : ℝ) ^ 3 = √2 ^ 2 * √2 by ring, sqrt2_sq]
        have hf : (2 * √2 / 6) * (1 + (3 / 5 : ℝ) * s) ≤ 480 / 1000 := by unfold rhoIn at hs_rho; nlinarith
        rw [h3'] at h3
        have h1p : 0 ≤ 1 + (3 / 5 : ℝ) * s := by linarith
        calc (s ^ 3 / 6) * (1 + (3 / 5 : ℝ) * s)
            ≤ (((2 * √2) * √(nsq ω) ^ 3) / 6) * (1 + (3 / 5 : ℝ) * s) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 (by norm_num)) h1p
          _ = ((2 * √2 / 6) * (1 + (3 / 5 : ℝ) * s)) * √(nsq ω) ^ 3 := by ring
          _ ≤ (480 / 1000 : ℝ) * √(nsq ω) ^ 3 := mul_le_mul_of_nonneg_right hf (pow_nonneg hr0 3)
      have hnp_nn : 0 ≤ vnorm (contactN m) * vnorm (contactP m) := mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _)
      have h1 : lamR m * ((s ^ 4 / 24) * (1 + (11 / 10 : ℝ) * s) * (vnorm (contactN m) * vnorm (contactP m))) ≤
          ((lam_ub m : ℝ) / 10 ^ 4) * (((4145 / 24000 : ℝ) * nsq ω ^ 2) * ((nP_ub m : ℝ) / 10 ^ 4)) := by
        apply mul_le_mul hlam (mul_le_mul hc3 hnP hnp_nn (by positivity)) (by positivity)
        exact div_nonneg (Int.cast_nonneg (ub_tables_ok m).2.2.1) (by norm_num)
      have h2 : (11 / 10 : ℝ) * (((Jn_ub m : ℝ) / 10 ^ 4) * √(nsq ω)) *
          ((s ^ 3 / 6) * (1 + (3 / 5 : ℝ) * s) * (vnorm (contactN m) * vnorm (contactP m))) ≤
          (11 / 10 : ℝ) * (((Jn_ub m : ℝ) / 10 ^ 4) * √(nsq ω)) *
          (((480 / 1000 : ℝ) * √(nsq ω) ^ 3) * ((nP_ub m : ℝ) / 10 ^ 4)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul hc2 hnP hnp_nn (by positivity))
        have := Int.cast_nonneg (R := ℝ) (ub_tables_ok m).2.1; positivity
      have heq : ((lam_ub m : ℝ) / 10 ^ 4) * (((4145 / 24000 : ℝ) * nsq ω ^ 2) * ((nP_ub m : ℝ) / 10 ^ 4)) +
          (11 / 10 : ℝ) * (((Jn_ub m : ℝ) / 10 ^ 4) * √(nsq ω)) *
          (((480 / 1000 : ℝ) * √(nsq ω) ^ 3) * ((nP_ub m : ℝ) / 10 ^ 4)) =
          (((lam_ub m * nP_ub m * 4145 * 10 + 11 * Jn_ub m * nP_ub m * 480 * 24 : ℤ) : ℝ) / (24000 * 10 ^ 9)) * nsq ω ^ 2 := by
        push_cast; linear_combination ((11 * 480 / (10000 * 10 ^ 8)) * (Jn_ub m : ℝ) * (nP_ub m : ℝ)) * hnsq_r4
      linarith
  have hsum_le : |∑ m : Fin 24, _| ≤ ∑ m : Fin 24,
      (((let s := specsI m
         let np := nP_ub m; let jn := Jn_ub m; let lm := lam_ub m
         if s.i = 0 ∨ s.j = 0 then lm * np * 1026 * 10 + 11 * jn * np * 1013 * 4
         else lm * np * 4145 * 10 + 11 * jn * np * 480 * 24 : ℤ) : ℝ) / (24000 * 10 ^ 9)) * nsq ω ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => hterm m)
  have hB4 : (∑ m : Fin 24,
      (((let s := specsI m
         let np := nP_ub m; let jn := Jn_ub m; let lm := lam_ub m
         if s.i = 0 ∨ s.j = 0 then lm * np * 1026 * 10 + 11 * jn * np * 1013 * 4
         else lm * np * 4145 * 10 + 11 * jn * np * 480 * 24 : ℤ) : ℝ) / (24000 * 10 ^ 9))) ≤ 87 / 10 := by
    have hcast : ((sum24I (fun m =>
        let s := specsI m
        let np := nP_ub m; let jn := Jn_ub m; let lm := lam_ub m
        if s.i = 0 ∨ s.j = 0 then lm * np * 1026 * 10 + 11 * jn * np * 1013 * 4
        else lm * np * 4145 * 10 + 11 * jn * np * 480 * 24) : ℤ) : ℝ) ≤
        (((87 : ℤ) * 24000 * 100000000 : ℤ) : ℝ) := Int.cast_le.2 B4_sum_ok
    rw [sum24I_cast] at hcast
    rw [← Finset.sum_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 24000 * 10 ^ 9)]
    exact hcast.trans (by norm_num)
  rw [← Finset.sum_mul] at hsum_le
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hB4 (sq_nonneg _))

/-! ### Section 7: Center-ball uniqueness (`hcenter`) -/

/-- **Center-ball uniqueness for `n4LocalModel` at `rhoIn = 53 / 2500 = 0.0212`.**
    Every local packing with `nsq ω ≤ rhoIn ^ 2` is the exact candidate (`ω = 0`).
    Standard axioms only (`[propext, Classical.choice, Quot.sound]`; zero `native_decide`). -/
theorem center_ball_unique :
    ∀ ω, n4LocalModel.Pack ω → nsq ω ≤ rhoIn ^ 2 → ω = 0 := by
  intro ω hP hn
  by_contra hne
  have h0 : 0 < nsq ω := by
    rcases (nsq_nonneg ω).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_nsq h.symm) hne
  have hneg : 0 < -centerS ω := by
    refine pos_of_quadratic (F := fun v => -centerS v) (μ := (3271 / 100000 : ℝ))
      (C := (13535 / 10000 : ℝ) + rhoIn * (87 / 10 : ℝ)) (ρ := rhoIn)
      (by unfold rhoIn; norm_num) rhoIn_pos.le (by unfold rhoIn; norm_num) ?_ ω h0 hn
    intro v hv
    have hM := hessian_bound v
    have hC := (abs_le.1 (cubic_bound v)).2
    have hR := (abs_le.1 (rem4_bound hv)).2
    have hvr : √(nsq v) ≤ rhoIn := by rw [← sqrt_sq rhoIn_pos.le]; exact sqrt_le_sqrt hv
    have hsq : nsq v ^ 2 ≤ rhoIn * nsq v * √(nsq v) := by
      have : nsq v ^ 2 = nsq v * √(nsq v) * √(nsq v) := by
        have := sq_sqrt (nsq_nonneg v); nlinarith
      rw [this]
      have h1 : nsq v * √(nsq v) * √(nsq v) ≤ nsq v * √(nsq v) * rhoIn :=
        mul_le_mul_of_nonneg_left hvr (mul_nonneg (nsq_nonneg v) (sqrt_nonneg _))
      linarith
    nlinarith
  have hnn := centerS_nonneg hP hn
  linarith

end FourSqExact
