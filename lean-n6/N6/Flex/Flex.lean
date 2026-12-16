/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b3, analytic part: the flex relation J · d_sym = 0.

Body coordinates (frames.py): T_k = R_D3[k] · Rx(a_k) Ry(b_k) Rz(c_k) · tri(θ*), k = 1..5, and
g_m(x) = -(E_j N₀[a])ᵀ R_D3[j]ᵀ R_D3[i] (E_i V₀[p]). Its first-order part is g_m = -J_m · x + …, with
  J_m,(i,q) = (R_j N₀[a]) · (R_i L_q V₀[p]),   J_m,(j,q) = (R_j L_q N₀[a]) · (R_i V₀[p]).
Moving (t, φ) along the D3 family, renormalized so that T₀ is fixed, has body velocity
d_k = vee(R_kᵀ (F'_k - W R_k)), W = F'₀ R₀ᵀ, and J_m · d = derivative of the family incidence m.
Family.lean writes every incidence as E1, 0 or c₀ E2; with v = (∂_φ E1, -∂_t E1) both E1 and E2
are stationary (the second because D = 0), so J · d_sym = 0.
-/
import N6.Flex.Family

namespace N6.Flex

open Real SphereTriangles Matrix N6.Exist N6.Center Interval64.KF RealFP RealFP.Roots

set_option linter.concreteInstances false

/-! ### Expressions in (θ, t, φ) -/

def idE : Fin 3 → Fin 3 → IExpr := fun i j => .rat (if i = j then 1 else 0)

def YE : Fin 6 → Fin 3 → Fin 3 → IExpr
  | 0 => idE | 1 => rotZE a120 | 2 => rotZE a240 | 3 => C2uE u0E u1E
  | 4 => matMulE (rotZE a120) (C2uE u0E u1E) | 5 => matMulE (rotZE a240) (C2uE u0E u1E)

def frE (k : Fin 6) : Fin 3 → Fin 3 → IExpr := matMulE (YE k) R0E

def w0E : IExpr := .sub (.div u0E (.rat 2)) (.mul (.div s3E (.rat 2)) u1E)
def w1E : IExpr := .add (.mul (.div s3E (.rat 2)) u0E) (.div u1E (.rat 2))
def c0E : IExpr := .div (.mul (.rat (-2)) (.add (.mul w0E (T0E 0 0)) (.mul w1E (T0E 0 1)))) ρE

def tauE : Fin 3 → IExpr
  | 0 => .mul c0E e2 | 1 => e1 | 2 => .rat 0

section denote
variable [ExtTbl] [ExtSem] (θ t φ : ℝ)

theorem R0E_denote : dm [θ, t, φ] R0E = R0 t φ := by
  rw [R0E, matMulE_denote, rotYE_denote, rotZE_denote]; rfl

theorem nE_denote' (i : Fin 3) :
    (Exist.nE i).denote [θ, t, φ] = (R0 t φ *ᵥ cross (refVerts θ 2) (refVerts θ 0)) i := by
  have h : dv [θ, t, φ] Exist.nE = R0 t φ *ᵥ cross (refVerts θ 2) (refVerts θ 0) := by
    rw [Exist.nE, mulVecE_denote, R0E_denote, crossE_denote, refE_denote, refE_denote]
  rw [← h]; rfl

theorem ρE_denote : ρE.denote [θ, t, φ] = famρ θ t φ := by
  simp only [ρE, IExpr.denote, nE_denote', famρ]

theorem u0E_denote : u0E.denote [θ, t, φ] = c2Axis θ t φ 0 := by
  simp only [u0E, IExpr.denote, nE_denote', ρE_denote]; rfl

theorem u1E_denote : u1E.denote [θ, t, φ] = c2Axis θ t φ 1 := by
  simp only [u1E, IExpr.denote, nE_denote', ρE_denote]; rfl

theorem idE_denote (xs : List ℝ) : dm xs idE = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idE, dm, IExpr.denote]

theorem YE_denote (k : Fin 6) :
    dm [θ, t, φ] (YE k) = Ym (c2Axis θ t φ 0) (c2Axis θ t φ 1) k := by
  fin_cases k <;>
    simp only [YE, Ym, idE_denote, rotZE_denote, a120_denote, a240_denote, C2uE_denote,
      u0E_denote, u1E_denote, matMulE_denote, r1, r2] <;> try rfl

theorem frE_denote (k : Fin 6) : dm [θ, t, φ] (frE k) = famFrame θ t φ k := by
  rw [frE, matMulE_denote, YE_denote, R0E_denote, famFrame, frameAt_Ym]

theorem T0E_denote' (p i : Fin 3) : (T0E p i).denote [θ, t, φ] = T0 θ t φ p i := by
  rw [← T0E_denote]; rfl

theorem c0E_denote : c0E.denote [θ, t, φ] = famC0 θ t φ := by
  simp only [c0E, w0E, w1E, IExpr.denote, u0E_denote, u1E_denote, T0E_denote', ρE_denote, s3E,
    famC0]
  norm_num

theorem tauE_denote (a : Fin 3) : (tauE a).denote [θ, t, φ] = tau θ t φ a := by
  fin_cases a
  · simp only [tauE, tau, IExpr.denote, c0E_denote, e2_denote]
  · simp only [tauE, tau, e1_denote]
  · simp [tauE, tau, IExpr.denote]

end denote

/-! ### The base point and domains -/

noncomputable def x0 : List ℝ := [starParam.1, starParam.2.1, starParam.2.2]

theorem x0_box : InBoxes x0 bs := (inBoxes_iff_starBox starParam).2 starParam_spec.1

/-- All the expressions whose domain conditions are needed at x0. -/
def domList : List IExpr :=
  [e1, e2, ρE, c0E, tauE 0] ++ (List.finRange 6).flatMap fun k =>
    (List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => frE k a b

theorem dom_ok : domList.all (domOK (boxes bs)) = true := by native_decide

section dom

theorem dom_x0 {e : IExpr} (he : e ∈ domList) : Dom x0 e := by
  have h := List.all_eq_true.1 dom_ok e he
  exact domOK_sound (boxes_wf bs) (boxes_mem x0_box) e h

theorem dom_frE (k : Fin 6) (a b : Fin 3) : Dom x0 (frE k a b) := by
  apply dom_x0; simp only [domList, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  exact Or.inr ⟨k, a, b, rfl⟩

end dom

/-! ### Derivatives along t (i = 1) and φ (i = 2) -/

theorem x0_set (i : ℕ) (hi : i = 1 ∨ i = 2) (s : ℝ) :
    ∃ t φ, x0.set i s = [thetaStar, t, φ] := by
  rcases hi with rfl | rfl
  · exact ⟨s, starParam.2.2, rfl⟩
  · exact ⟨starParam.2.1, s, rfl⟩

theorem x0_len (i : ℕ) (hi : i = 1 ∨ i = 2) : i < x0.length := by
  rcases hi with rfl | rfl <;> simp [x0]

/-- Product rule for (A s u)·(B s v). -/
theorem hasDerivAt_dot_mulVec {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    {x : ℝ} (hA : ∀ a b, HasDerivAt (fun s => A s a b) (A' a b) x)
    (hB : ∀ a b, HasDerivAt (fun s => B s a b) (B' a b) x) (u v : Vec3) :
    HasDerivAt (fun s => dot (A s *ᵥ u) (B s *ᵥ v))
      (dot (A' *ᵥ u) (B x *ᵥ v) + dot (A x *ᵥ u) (B' *ᵥ v)) x := by
  have hM : ∀ {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {M'} (w : Vec3),
      (∀ a b, HasDerivAt (fun s => M s a b) (M' a b) x) →
      ∀ a, HasDerivAt (fun s => (M s *ᵥ w) a) ((M' *ᵥ w) a) x := by
    intro M M' w h a
    have := (((h a 0).mul_const (w 0)).add ((h a 1).mul_const (w 1))).add ((h a 2).mul_const (w 2))
    have e1 : (fun s => (M s *ᵥ w) a) = fun s => M s a 0 * w 0 + M s a 1 * w 1 + M s a 2 * w 2 := by
      funext s; simp [mulVec, dotProduct, Fin.sum_univ_three]
    have e2 : (M' *ᵥ w) a = M' a 0 * w 0 + M' a 1 * w 1 + M' a 2 * w 2 := by
      simp [mulVec, dotProduct, Fin.sum_univ_three]
    rw [e1, e2]; exact this
  have hu := hM u hA
  have hv := hM v hB
  have := (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))
  have e1 : (fun s => dot (A s *ᵥ u) (B s *ᵥ v)) = fun s => (A s *ᵥ u) 0 * (B s *ᵥ v) 0 +
      (A s *ᵥ u) 1 * (B s *ᵥ v) 1 + (A s *ᵥ u) 2 * (B s *ᵥ v) 2 := rfl
  rw [e1]
  convert this using 1
  simp only [dot]; ring

section deriv

/-- Frame k along direction i. -/
noncomputable def Fs (i : ℕ) (s : ℝ) (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ := dm (x0.set i s) (frE k)

/-- Its derivative at x0. -/
noncomputable def Fd (i : ℕ) (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ((frE k a b).diff i).denote x0

/-- The antiprism frames R_D3. -/
noncomputable def RD3 (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  famFrame starParam.1 starParam.2.1 starParam.2.2 k

theorem Fs_x0 (i : ℕ) (hi : i = 1 ∨ i = 2) (k : Fin 6) : Fs i (x0.getD i 0) k = RD3 k := by
  rw [Fs, set_getD_self (x0_len i hi)]; exact frE_denote _ _ _ k

theorem Fs_hasDeriv (i : ℕ) (hi : i = 1 ∨ i = 2) (k : Fin 6) (a b : Fin 3) :
    HasDerivAt (fun s => Fs i s k a b) (Fd i k a b) (x0.getD i 0) :=
  hasDerivAt_denote (x0_len i hi) (frE k a b) (dom_frE k a b)

theorem Fs_eq (i : ℕ) (hi : i = 1 ∨ i = 2) (s : ℝ) (k : Fin 6) :
    ∃ t φ, Fs i s k = famFrame thetaStar t φ k ∧ x0.set i s = [thetaStar, t, φ] := by
  obtain ⟨t, φ, h⟩ := x0_set i hi s
  exact ⟨t, φ, by rw [Fs, h, frE_denote], h⟩

/-- ρ ≠ 0 near x0 along direction i. -/
theorem ρ_eventually (i : ℕ) (hi : i = 1 ∨ i = 2) :
    ∀ᶠ s in nhds (x0.getD i 0), ρE.denote (x0.set i s) ≠ 0 := by
  have hd := hasDerivAt_denote (x0_len i hi) ρE (dom_x0 (by simp [domList]))
  have h0 : ρE.denote (x0.set i (x0.getD i 0)) ≠ 0 := by
    rw [set_getD_self (x0_len i hi)]
    have : ρE.denote x0 = famρ starParam.1 starParam.2.1 starParam.2.2 := ρE_denote _ _ _
    rw [this]
    intro h0
    have hu := u0s_pos
    have : u0s = 0 := by
      show (R0 starParam.2.1 starParam.2.2 *ᵥ cross (refVerts starParam.1 2) (refVerts starParam.1 0)) 1 /
        famρ starParam.1 starParam.2.1 starParam.2.2 = 0
      rw [h0, div_zero]
    linarith
  exact hd.continuousAt.eventually_ne h0

theorem isRot_famFrame (θ t φ : ℝ) (hρ : famρ θ t φ ≠ 0) (k : Fin 6) : IsRot (famFrame θ t φ k) := by
  have hu := c2Axis_unit θ t φ hρ
  have hC := isRot_C2u hu
  have hR := isRot_R0 t φ
  fin_cases k <;> simp only [famFrame, frameAt]
  · exact hR
  · exact (isRot_rotZ _).mul hR
  · exact (isRot_rotZ _).mul hR
  · exact hC.mul hR
  · exact ((isRot_rotZ _).mul hC).mul hR
  · exact ((isRot_rotZ _).mul hC).mul hR

theorem famρ_star : famρ starParam.1 starParam.2.1 starParam.2.2 ≠ 0 := by
  rw [← ρE_denote]
  have := ρ_eventually 1 (Or.inl rfl)
  have h := this.self_of_nhds
  rwa [set_getD_self (x0_len 1 (Or.inl rfl))] at h

theorem isRot_RD3 (k : Fin 6) : IsRot (RD3 k) := isRot_famFrame _ _ _ famρ_star k

/-- S = R_kᵀ F'_k is skew. -/
theorem skew_RF (i : ℕ) (hi : i = 1 ∨ i = 2) (k : Fin 6) :
    (RD3 k)ᵀ * Fd i k + (Fd i k)ᵀ * RD3 k = 0 := by
  ext a b
  have hd := hasDerivAt_dot_mulVec (Fs_hasDeriv i hi k) (Fs_hasDeriv i hi k)
    (Pi.single a 1) (Pi.single b 1)
  have hc : (fun s => dot (Fs i s k *ᵥ Pi.single a 1) (Fs i s k *ᵥ Pi.single b 1)) =ᶠ[nhds (x0.getD i 0)]
      fun _ => dot (Pi.single a 1) (Pi.single b 1) := by
    filter_upwards [ρ_eventually i hi] with s hs
    obtain ⟨t, φ, hF, hx⟩ := Fs_eq i hi s k
    rw [hx, ρE_denote] at hs
    rw [hF, (isRot_famFrame _ _ _ hs k).dot]
  have h0 := (hd.congr_of_eventuallyEq hc.symm).unique (hasDerivAt_const _ _)
  rw [Fs_x0 i hi] at h0
  rw [Matrix.zero_apply, ← h0]
  fin_cases a <;> fin_cases b <;>
    simp [dot, mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Pi.single_apply] <;> ring

end deriv

end N6.Flex
