/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Wedge checks: for every incidence m = (i, p, j, a) and every other edge a' ≠ a of T_j,
⟨R_j E(τ_j) N_{a'}, R_i E(τ_i) V_p⟩ ≥ 1/100 > 0 whenever all |τ| ≤ 0.04363324
(36 realfp checks with bisection trees, native_decide).
-/
import N6.Wedge.Defs

namespace N6.Wedge

open Real SphereTriangles Matrix N6.Exist N6.Center N6.Flex N6.Psatz Interval64.KF RealFP
  RealFP.Roots

set_option linter.concreteInstances false

theorem w_ok : ∀ m : Fin 18, ∀ a' : Fin 3, a' ≠ (incs m).2.2.2 → wOK m a' = true := by
  native_decide

/-- The variable list of GE. -/
def wList (A : Matrix (Fin 3) (Fin 3) ℝ) (n v τi τj : Fin 3 → ℝ) : List ℝ :=
  [A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2, n 0, n 1, n 2, v 0, v 1, v 2,
    τi 0, τi 1, τi 2, τj 0, τj 1, τj 2]

theorem GE_denote (A : Matrix (Fin 3) (Fin 3) ℝ) (n v τi τj : Fin 3 → ℝ) :
    GE.denote (wList A n v τi τj) = dot (Eb τj *ᵥ n) (A *ᵥ (Eb τi *ᵥ v)) := by
  simp only [GE, dotE_denote, mulVecE_denote, EE, matMulE_denote, rotXE_denote, rotYE_denote,
    rotZE_denote]
  have hA : dm (wList A n v τi τj) AV = A := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have hn : dv (wList A n v τi τj) (VV 9) = n := by funext s; fin_cases s <;> rfl
  have hv : dv (wList A n v τi τj) (VV 12) = v := by funext s; fin_cases s <;> rfl
  rw [hA, hn, hv]; rfl

theorem memW {t : ℝ} (h : |t| ≤ (wq : ℝ)) : QI.Mem (-wq, wq) t := by
  have := abs_le.mp h
  exact ⟨by push_cast; linarith [this.1], this.2⟩

theorem inBoxes_W (m : Fin 18) (a' : Fin 3) (τi τj : Fin 3 → ℝ) (hi : ∀ q, |τi q| ≤ (wq : ℝ))
    (hj : ∀ q, |τj q| ≤ (wq : ℝ)) :
    InBoxes (wList ((RD3 (incs m).2.2.1)ᵀ * RD3 (incs m).1) (N0 a') (V0 (incs m).2.1) τi τj)
      (bsW m a') := by
  unfold InBoxes wList bsW
  exact .cons (Ab_mem _ _ 0 0) (.cons (Ab_mem _ _ 0 1) (.cons (Ab_mem _ _ 0 2)
    (.cons (Ab_mem _ _ 1 0) (.cons (Ab_mem _ _ 1 1) (.cons (Ab_mem _ _ 1 2)
    (.cons (Ab_mem _ _ 2 0) (.cons (Ab_mem _ _ 2 1) (.cons (Ab_mem _ _ 2 2)
    (.cons (Nb_mem _ 0) (.cons (Nb_mem _ 1) (.cons (Nb_mem _ 2)
    (.cons (Vb_mem _ 0) (.cons (Vb_mem _ 1) (.cons (Vb_mem _ 2)
    (.cons (memW (hi 0)) (.cons (memW (hi 1)) (.cons (memW (hi 2))
    (.cons (memW (hj 0)) (.cons (memW (hj 1)) (.cons (memW (hj 2)) .nil))))))))))))))))))))

/-- The other two edge half-spaces of T_j contain V_p of T_i throughout the box. -/
theorem w_pos (m : Fin 18) (a' : Fin 3) (ha : a' ≠ (incs m).2.2.2) (τi τj : Fin 3 → ℝ)
    (hi : ∀ q, |τi q| ≤ (wq : ℝ)) (hj : ∀ q, |τj q| ≤ (wq : ℝ)) :
    0 < dot (RD3 (incs m).2.2.1 *ᵥ (Eb τj *ᵥ N0 a'))
      (RD3 (incs m).1 *ᵥ (Eb τi *ᵥ V0 (incs m).2.1)) := by
  have h := prove_ge GE (bsW m a') (1 / 100) (certW m a') (w_ok m a' ha) _
    (inBoxes_W m a' τi τj hi hj)
  rw [GE_denote] at h
  rw [← dot_mulVec_transpose, mulVec_mulVec]
  have : ((1 / 100 : ℚ) : ℝ) = 1 / 100 := by norm_num
  rw [this] at h
  linarith

end N6.Wedge
