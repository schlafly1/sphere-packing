/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b3, conclusion: the body-coordinate Jacobian J (18 × 15) of the active incidences at q*(6) has
the exact null vector d_sym (the D3 flex), with d_sym(c₅) > 0. This is "rank J ≤ 14" of the
paper; b4 uses it to recover the dropped 15th equation of Jᵀλ = 0.
-/
import N6.Flex.Flex

namespace N6.Flex

open Real SphereTriangles Matrix N6.Exist N6.Center Interval64.KF RealFP RealFP.Roots

set_option linter.concreteInstances false

/-! ### The family incidence and its derivative -/

noncomputable def V0 (p : Fin 3) : Vec3 := refVerts thetaStar p
noncomputable def N0 (a : Fin 3) : Vec3 := Nv thetaStar a

noncomputable def incS (i : ℕ) (s : ℝ) (m : Fin 18) : ℝ :=
  dot (Fs i s (incs m).2.2.1 *ᵥ N0 (incs m).2.2.2) (Fs i s (incs m).1 *ᵥ V0 (incs m).2.1)

noncomputable def incD (i : ℕ) (m : Fin 18) : ℝ :=
  dot (Fd i (incs m).2.2.1 *ᵥ N0 (incs m).2.2.2) (RD3 (incs m).1 *ᵥ V0 (incs m).2.1) +
  dot (RD3 (incs m).2.2.1 *ᵥ N0 (incs m).2.2.2) (Fd i (incs m).1 *ᵥ V0 (incs m).2.1)

theorem incS_hasDeriv (i : ℕ) (hi : i = 1 ∨ i = 2) (m : Fin 18) :
    HasDerivAt (fun s => incS i s m) (incD i m) (x0.getD i 0) := by
  have h := hasDerivAt_dot_mulVec (Fs_hasDeriv i hi (incs m).2.2.1) (Fs_hasDeriv i hi (incs m).1)
    (N0 (incs m).2.2.2) (V0 (incs m).2.1)
  rw [Fs_x0 i hi, Fs_x0 i hi] at h
  exact h

theorem dom_tauE (a : Fin 3) : Dom x0 (tauE a) := by
  fin_cases a
  · exact dom_x0 (by simp [domList])
  · exact dom_x0 (by simp [domList, tauE])
  · trivial

theorem incD_eq (i : ℕ) (hi : i = 1 ∨ i = 2) (m : Fin 18) :
    incD i m = ((tauE (incs m).2.2.2).diff i).denote x0 := by
  have hT := hasDerivAt_denote (x0_len i hi) (tauE (incs m).2.2.2) (dom_tauE _)
  have hc : (fun s => incS i s m) =ᶠ[nhds (x0.getD i 0)]
      fun s => (tauE (incs m).2.2.2).denote (x0.set i s) := by
    filter_upwards [ρ_eventually i hi] with s hs
    obtain ⟨t, φ, hx⟩ := x0_set i hi s
    rw [hx, ρE_denote] at hs
    rw [hx, tauE_denote, ← famInc_eq _ _ _ hs, incS, Fs, Fs, hx, frE_denote, frE_denote]
    rfl
  exact (incS_hasDeriv i hi m).unique (hT.congr_of_eventuallyEq hc)

/-! ### Stationarity of E1, E2 along v = (∂_φ E1, -∂_t E1) -/

noncomputable def v1 : ℝ := (e1.diff 2).denote x0
noncomputable def v2 : ℝ := -(e1.diff 1).denote x0

theorem e2_x0 : e2.denote x0 = 0 := by
  rw [x0, e2_denote]; exact starParam_spec.2.2.1

theorem D_x0 : (e1.diff 1).denote x0 * (e2.diff 2).denote x0 -
    (e1.diff 2).denote x0 * (e2.diff 1).denote x0 = 0 := by
  have h := dE_denote (θ := starParam.1) (t := starParam.2.1) (φ := starParam.2.2)
    (dom_x0 (by simp [domList])) (dom_x0 (by simp [domList]))
  rw [starParam_spec.2.2.2] at h
  simp only [dE, IExpr.denote, denote_deriv] at h
  exact h

theorem stationary (a : Fin 3) :
    v1 * ((tauE a).diff 1).denote x0 + v2 * ((tauE a).diff 2).denote x0 = 0 := by
  fin_cases a
  · simp only [tauE, IExpr.diff, IExpr.denote, e2_x0, v1, v2, Fin.zero_eta, Fin.isValue]
    linear_combination (-(c0E.denote x0)) * D_x0
  · simp only [tauE, v1, v2, Fin.mk_one, Fin.isValue]; ring
  · simp [tauE, IExpr.diff, IExpr.denote]

theorem incD_flex (m : Fin 18) : v1 * incD 1 m + v2 * incD 2 m = 0 := by
  rw [incD_eq 1 (Or.inl rfl), incD_eq 2 (Or.inr rfl)]; exact stationary _

/-! ### Body coordinates -/

/-- The generators of Rx, Ry, Rz. -/
def Lq : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 0, 0; 0, 0, -1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0], !![0, -1, 0; 1, 0, 0; 0, 0, 0]]

/-- J_m in body coordinates of all six triangles (block k, generator q). -/
noncomputable def Jf (m : Fin 18) (k : Fin 6) (q : Fin 3) : ℝ :=
  (if k = (incs m).1 then dot (RD3 (incs m).2.2.1 *ᵥ N0 (incs m).2.2.2)
      (RD3 (incs m).1 *ᵥ (Lq q *ᵥ V0 (incs m).2.1)) else 0) +
  (if k = (incs m).2.2.1 then dot (RD3 (incs m).2.2.1 *ᵥ (Lq q *ᵥ N0 (incs m).2.2.2))
      (RD3 (incs m).1 *ᵥ V0 (incs m).2.1) else 0)

/-- J (18 × 15): blocks b = 0..4 are the triangles T₁..T₅ (T₀ is fixed). -/
noncomputable def Jb (m : Fin 18) (b : Fin 5) (q : Fin 3) : ℝ := Jf m b.succ q

noncomputable def Wd (i : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Fd i 0 * (RD3 0)ᵀ

noncomputable def Gd (i : ℕ) (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  (RD3 k)ᵀ * (Fd i k - Wd i * RD3 k)

def vee (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := ![M 2 1, M 0 2, M 1 0]

/-- The D3 flex in body coordinates. -/
noncomputable def dsym (b : Fin 5) (q : Fin 3) : ℝ :=
  v1 * vee (Gd 1 b.succ) q + v2 * vee (Gd 2 b.succ) q

theorem vee_sum (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M + Mᵀ = 0) :
    ∑ q, vee M q • Lq q = M := by
  have h' : ∀ a b, M a b + M b a = 0 := fun a b => by
    have := congrFun (congrFun h a) b; simpa using this
  ext a b
  have d0 := h' 0 0; have d1 := h' 1 1; have d2 := h' 2 2
  have o1 := h' 0 1; have o2 := h' 0 2; have o3 := h' 1 2
  fin_cases a <;> fin_cases b <;>
    simp [vee, Lq, Fin.sum_univ_three] <;> linarith

theorem RRt (k : Fin 6) : RD3 k * (RD3 k)ᵀ = 1 := (isRot_RD3 k).2.1
theorem RtR (k : Fin 6) : (RD3 k)ᵀ * RD3 k = 1 := (isRot_RD3 k).1

theorem W_skew (i : ℕ) (hi : i = 1 ∨ i = 2) : Wd i + (Wd i)ᵀ = 0 := by
  have h := skew_RF i hi 0
  have h2 : RD3 0 * ((RD3 0)ᵀ * Fd i 0 + (Fd i 0)ᵀ * RD3 0) * (RD3 0)ᵀ = 0 := by
    rw [h]; simp
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, RRt, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, RRt, Matrix.mul_one] at h2
  rw [Wd, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact h2

theorem G_skew (i : ℕ) (hi : i = 1 ∨ i = 2) (k : Fin 6) : Gd i k + (Gd i k)ᵀ = 0 := by
  have hS := skew_RF i hi k
  have hW := W_skew i hi
  have hW' : (Wd i)ᵀ = -Wd i := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hW
  rw [Gd, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub,
    Matrix.transpose_mul, hW', Matrix.mul_sub, Matrix.sub_mul]
  have : (RD3 k)ᵀ * (Wd i * RD3 k) = (RD3 k)ᵀ * Wd i * RD3 k := by rw [Matrix.mul_assoc]
  rw [this, Matrix.mul_neg, Matrix.neg_mul]
  calc _ = (RD3 k)ᵀ * Fd i k + (Fd i k)ᵀ * RD3 k := by abel
    _ = 0 := hS

theorem RG (i : ℕ) (k : Fin 6) : RD3 k * Gd i k = Fd i k - Wd i * RD3 k := by
  rw [Gd, ← Matrix.mul_assoc, RRt, Matrix.one_mul]

theorem G0 (i : ℕ) : Gd i 0 = 0 := by
  rw [Gd, Wd, Matrix.mul_assoc, RtR, Matrix.mul_one, sub_self, Matrix.mul_zero]

theorem dot_skew (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : W + Wᵀ = 0) (a b : Vec3) :
    dot a (W *ᵥ b) + dot (W *ᵥ a) b = 0 := by
  have hW' : Wᵀ = -W := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hW
  rw [← dot_mulVec_transpose, hW']
  simp [dot, Matrix.neg_mulVec]; ring

theorem sum_lin (c : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (a v : Vec3) :
    ∑ q, c q * dot a (R *ᵥ (Lq q *ᵥ v)) = dot a (R *ᵥ ((∑ q, c q • Lq q) *ᵥ v)) := by
  simp only [dot_eq_dotProduct, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem sum_lin' (c : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (a v : Vec3) :
    ∑ q, c q * dot (R *ᵥ (Lq q *ᵥ a)) v = dot (R *ᵥ ((∑ q, c q • Lq q) *ᵥ a)) v := by
  simp only [dot_eq_dotProduct, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem sum_blk (c : Fin 6) (X : Fin 3 → ℝ) (v : Fin 6 → Fin 3 → ℝ) :
    ∑ k, ∑ q, (if k = c then X q else 0) * v k q = ∑ q, X q * v c q := by
  rw [Finset.sum_comm]; simp [ite_mul]

theorem incs_ne (m : Fin 18) : (incs m).1 ≠ (incs m).2.2.1 := by revert m; decide

/-- J_m · vee(G) = derivative of the family incidence. -/
theorem J_vee (i : ℕ) (hi : i = 1 ∨ i = 2) (m : Fin 18) :
    ∑ k, ∑ q, Jf m k q * vee (Gd i k) q = incD i m := by
  simp only [Jf, add_mul, Finset.sum_add_distrib, sum_blk]
  simp only [mul_comm _ (vee _ _)]
  rw [sum_lin, sum_lin', vee_sum _ (G_skew i hi _), vee_sum _ (G_skew i hi _),
    mulVec_mulVec, mulVec_mulVec, RG, RG, Matrix.sub_mulVec, Matrix.sub_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec]
  have hs := dot_skew (Wd i) (W_skew i hi) (RD3 (incs m).2.2.1 *ᵥ N0 (incs m).2.2.2)
    (RD3 (incs m).1 *ᵥ V0 (incs m).2.1)
  simp only [incD, dot_eq_dotProduct, dotProduct_sub, sub_dotProduct] at hs ⊢
  linarith

/-- **b3 (flex).** J · d_sym = 0. -/
theorem flex (m : Fin 18) : ∑ b, ∑ q, Jb m b q * dsym b q = 0 := by
  have h1 := J_vee 1 (Or.inl rfl) m
  have h2 := J_vee 2 (Or.inr rfl) m
  have hz : ∀ i q, vee (Gd i 0) q = 0 := fun i q => by
    rw [G0]; fin_cases q <;> rfl
  rw [Fin.sum_univ_succ] at h1 h2
  simp only [hz, mul_zero, Finset.sum_const_zero, zero_add] at h1 h2
  have := incD_flex m
  rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at this
  rw [← this]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Jb, dsym]; ring

end N6.Flex
