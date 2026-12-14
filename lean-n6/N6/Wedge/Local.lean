/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The wedge side condition: a packing whose bodies are near q* (all body angles within
0.04363324 rad) has g_m ≥ 0 for every incidence m. With psatz_centre this gives local
rigidity when all three body angles are at most 2.5° (local_H). The |c| ≤ 60° part of local_L25
still needs c3.
-/
import N6.Wedge.Check
import N6.Wedge.Geom
import N6.Psatz.Centre

namespace N6.Wedge

open Real SphereTriangles Matrix N6.Exist N6.Center N6.Flex N6.Psatz

theorem inc_ne : ∀ m : Fin 18, (incs m).1 ≠ (incs m).2.2.1 := by decide

theorem edgeNormal_eq (T : SphericalTriangle) (k : Fin 3) :
    T.edgeNormal k = cross (T.v (k + 1)) (T.v (k + 2)) := by
  fin_cases k <;> rfl

theorem isRot_Eb (τ : Fin 3 → ℝ) : IsRot (Eb τ) :=
  ((isRot_rotX _).mul (isRot_rotY _)).mul (isRot_rotZ _)

theorem bc_le {X : Fin 5 → Fin 3 → ℝ} (hX : ∀ b q, |X b q| ≤ (wq : ℝ)) (k : Fin 6) (q : Fin 3) :
    |bc X k q| ≤ (wq : ℝ) := by
  refine Fin.cases ?_ (fun b => ?_) k
  · simp only [bc, Fin.cases_zero, Pi.zero_apply, abs_zero]; simp [wq]; norm_num
  · simp only [bc, Fin.cases_succ]; exact hX b q

/-- The wedge side condition: packings with all body angles in the box have g_m ≥ 0. -/
theorem gm_nonneg {c : ℝ} (X : Fin 5 → Fin 3 → ℝ) (hX : ∀ b q, |X b q| ≤ (wq : ℝ))
    (P : TrianglePacking 6 c) (hP : ∀ k p, (P.triangles k).v p = (RD3 k * Eb (bc X k)) *ᵥ V0 p)
    (m : Fin 18) : 0 ≤ gm m X := by
  by_contra hneg
  push_neg at hneg
  apply not_disjoint_of_vertex (P.triangles (incs m).1) (P.triangles (incs m).2.2.1) (incs m).2.1
    _ (P.pairwise_disjoint _ _ (inc_ne m))
  intro k
  have hR := (isRot_RD3 (incs m).2.2.1).mul (isRot_Eb (bc X (incs m).2.2.1))
  have hk2 : k + 2 = (k + 1) + 1 := by revert k; decide
  rw [edgeNormal_eq, hP, hP, hR.cross, hk2, hP, ← mulVec_mulVec, ← mulVec_mulVec]
  have hN : cross (V0 (k + 1)) (V0 (k + 1 + 1)) = N0 (k + 1) := rfl
  rw [hN]
  by_cases ha : k + 1 = (incs m).2.2.2
  · rw [ha]; unfold gm at hneg; linarith
  · exact w_pos m (k + 1) ha _ _ (bc_le hX _) (bc_le hX _)

theorem RD3_eq (k : Fin 6) : RD3 k = frameD3 k := by
  rw [frameD3_eq, ← frameE_S]; exact frameE_denote _ _ _ _ _ k

/-- Body coordinates as X b q. -/
noncomputable def Xb (x : Fin 5 → ℝ × ℝ × ℝ) : Fin 5 → Fin 3 → ℝ :=
  fun b => ![(x b).1, (x b).2.1, (x b).2.2]

theorem Eb_zero : Eb 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Eb, rotX, rotY, rotZ, Matrix.mul_apply,
    Fin.sum_univ_three]

theorem bodyVerts_eq (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) (p : Fin 3) :
    bodyVerts x k p = (RD3 k * Eb (bc (Xb x) k)) *ᵥ V0 p := by
  refine Fin.cases ?_ (fun j => ?_) k
  · show antiprismVerts 0 p = _
    rw [antiprismVerts, show bc (Xb x) 0 = 0 from rfl, Eb_zero, Matrix.mul_one, RD3_eq]; rfl
  · show (frameD3 j.succ * rotX (x j).1 * rotY (x j).2.1 * rotZ (x j).2.2) *ᵥ refVerts thetaStar p = _
    rw [RD3_eq, show Eb (bc (Xb x) j.succ) = rotX (x j).1 * rotY (x j).2.1 * rotZ (x j).2.2 from rfl,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl

theorem deg_le : deg 2.5 ≤ (wq : ℝ) := by
  have := Real.pi_lt_d6
  simp only [deg, wq]; push_cast; norm_num; linarith

/-- Local rigidity with all three body angles at most 2.5°. -/
theorem local_H {c : ℝ} (x : Fin 5 → ℝ × ℝ × ℝ)
    (hx : ∀ k, |(x k).1| ≤ deg 2.5 ∧ |(x k).2.1| ≤ deg 2.5 ∧ |(x k).2.2| ≤ deg 2.5)
    (P : TrianglePacking 6 c) (hP : ∀ k p, (P.triangles k).v p = bodyVerts x k p) : x = 0 := by
  have hX : ∀ b q, |Xb x b q| ≤ (wq : ℝ) := by
    intro b q
    obtain ⟨h1, h2, h3⟩ := hx b
    fin_cases q
    · exact h1.trans deg_le
    · exact h2.trans deg_le
    · exact h3.trans deg_le
  let x15 : Fin 15 → ℝ := fun r => Xb x ⟨r.val / 3, by omega⟩ ⟨r.val % 3, by omega⟩
  have hXof : Xof x15 = Xb x := by
    funext b q
    simp only [Xof, x15]
    exact congrArg₂ (Xb x) (Fin.ext (by simp <;> omega)) (Fin.ext (by simp <;> omega))
  have hg : ∀ m, 0 ≤ gm m (Xof x15) := by
    intro m; rw [hXof]
    exact gm_nonneg (Xb x) hX P (fun k p => by rw [hP, bodyVerts_eq]) m
  have hb : ∀ r, |x15 r| ≤ 4363324 / 10 ^ 8 := by
    intro r
    have := hX ⟨r.val / 3, by omega⟩ ⟨r.val % 3, by omega⟩
    simp only [wq] at this; push_cast at this; exact this
  have h0 := psatz_centre x15 hb hg
  have hz : ∀ b q, Xb x b q = 0 := by
    intro b q
    have := congrFun hXof b; have := congrFun this q
    rw [← this]; simp only [Xof, h0, Pi.zero_apply]
  funext b
  have e0 := hz b 0; have e1 := hz b 1; have e2 := hz b 2
  simp only [Xb] at e0 e1 e2
  simp at e0 e1 e2
  simp only [Pi.zero_apply]
  ext <;> simp [e0, e1, e2]

end N6.Wedge
