/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Vec
/-! Item 1, layer 6 (assembly, part 1): Euler-angle VX on a contact pair implies the polynomial VX used by the AC
certificate.  `tri x n` are the half-angle tangents of triangle n. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom
noncomputable section

def tri (x : ℕ → ℝ) (n : ℕ) : Fin 3 → ℝ :=
  ![Real.tan (x (offTab.getD n 0) / 2), Real.tan (x (offTab.getD n 0 + 1) / 2), Real.tan (x (offTab.getD n 0 + 2) / 2)]
/-- product of the three half-angle denominators of triangle n (1 for N). -/
def den (x : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else (1 + tri x n 0 ^ 2) * (1 + tri x n 1 ^ 2) * (1 + tri x n 2 ^ 2)
lemma den_pos (x : ℕ → ℝ) (n : ℕ) : 0 < den x n := by unfold den; split_ifs <;> positivity
/-- the triangle's three Euler angles are in (-π, π) -/
def AngOKn (x : ℕ → ℝ) (n : ℕ) : Prop := ∀ d : ℕ, d < 3 → |x (offTab.getD n 0 + d)| < Real.pi

/-- Euler VX for the pair (A, B): no vertex of one strictly inside the other (outward normals `nB`). -/
def EVX (x : ℕ → ℝ) (A B : ℕ) : Prop :=
  (∀ p : Fin 3, ∃ e : Fin 3, 0 ≤ Geom.dot (poseR B x (nB B e)) (poseR A x (vtx A p))) ∧
  (∀ q : Fin 3, ∃ e : Fin 3, 0 ≤ Geom.dot (poseR A x (nB A e)) (poseR B x (vtx B q)))

lemma comp_smul (k : ℝ) (v : V3 ℝ) (c : Fin 3) : comp (smul k v) c = k * comp v c := by
  fin_cases c <;> simp [comp, smul]
lemma dot3_comp (u v : V3 ℝ) : dot3 (comp u) (comp v) = Geom.dot u v := by
  simp [dot3, comp, Geom.dot, Fin.sum_univ_three]

lemma numPose_pose (x : ℕ → ℝ) (n : ℕ) (hx : AngOKn x n) (v : V3 ℝ) :
    numPose n (tri x n 0) (tri x n 1) (tri x n 2) v = smul (den x n) (poseR n x v) := by
  by_cases hn : n = 0
  · subst hn; simp [numPose, den, poseR, smul]
  · have := poseR_num n hn x v (by simpa using hx 0 (by norm_num)) (hx 1 (by norm_num)) (hx 2 (by norm_num))
    simp only [tri, den, hn, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at this ⊢
    rw [← this]

lemma tri_vec (x : ℕ → ℝ) (n : ℕ) : (![tri x n 0, tri x n 1, tri x n 2] : Fin 3 → ℝ) = tri x n := by
  funext d; fin_cases d <;> rfl

/-- vertex / normal polynomial vectors evaluated at the half-angle tangents. -/
lemma evalV_Pv (x : ℕ → ℝ) (n : ℕ) (hn : n < 5) (hx : AngOKn x n) (i : Fin 3) :
    evalV (Pv n i) (tri x n) = comp (smul (8 * den x n) (poseR n x (vtx n i))) := by
  funext c
  have key : evalV (Pv n i) (tri x n) = fun c => 8 * comp (numPose n (tri x n 0) (tri x n 1) (tri x n 2) (vtx n i)) c := by
    rw [← tri_vec x n]; exact Pv_eq n hn i _ _ _
  rw [key]; simp only [numPose_pose x n hx, comp_smul]; ring

lemma evalV_Pn (x : ℕ → ℝ) (n : ℕ) (hn : n < 5) (hx : AngOKn x n) (i : Fin 3) :
    evalV (Pn n i) (tri x n) = comp (smul (64 * den x n) (poseR n x (nB n i))) := by
  funext c
  have key : evalV (Pn n i) (tri x n) = fun c => 64 * comp (numPose n (tri x n 0) (tri x n 1) (tri x n 2) (nB n i)) c := by
    rw [← tri_vec x n]; exact Pn_eq n hn i _ _ _
  rw [key]; simp only [numPose_pose x n hx, comp_smul]; ring

lemma dot3_pair (x : ℕ → ℝ) (A B : ℕ) (hA : A < 5) (hB : B < 5) (hxA : AngOKn x A) (hxB : AngOKn x B) (e p : Fin 3) :
    dot3 (evalV (Pn B e) (tri x B)) (evalV (Pv A p) (tri x A))
      = (64 * den x B) * (8 * den x A) * Geom.dot (poseR B x (nB B e)) (poseR A x (vtx A p)) := by
  rw [evalV_Pn x B hB hxB, evalV_Pv x A hA hxA, dot3_comp]
  simp only [Geom.dot, smul]; ring


/-- Euler VX ⇒ polynomial VX (`VX` of Inst) for the pair (A, B). -/
theorem evx_to_vx (x : ℕ → ℝ) (A B : ℕ) (hA : A < 5) (hB : B < 5) (hxA : AngOKn x A) (hxB : AngOKn x B)
    (h : EVX x A B) :
    VX (fun p => evalV (Pv A p) (tri x A)) (fun e => evalV (Pn A e) (tri x A))
       (fun q => evalV (Pv B q) (tri x B)) (fun e => evalV (Pn B e) (tri x B)) := by
  have kpos : ∀ a b : ℕ, 0 < (64 * den x a) * (8 * den x b) := fun a b => by
    have := den_pos x a; have := den_pos x b; positivity
  refine ⟨fun p => ?_, fun q => ?_⟩
  · obtain ⟨e, he⟩ := h.1 p
    exact ⟨e, by rw [dot3_pair x A B hA hB hxA hxB]; exact mul_nonneg (kpos B A).le he⟩
  · obtain ⟨e, he⟩ := h.2 q
    exact ⟨e, by rw [dot3_pair x B A hB hA hxB hxA]; exact mul_nonneg (kpos A B).le he⟩

end
end N5Pilot.AC
