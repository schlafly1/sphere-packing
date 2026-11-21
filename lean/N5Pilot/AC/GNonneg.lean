/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.IncRed
import N5Pilot.AC.Geo
/-! The twelve incidence inequalities from VX: on the v2 Euler box, Euler VX on the six polar-equatorial pairs
(both directions) gives `gEuler k x ≥ 0` for all k (an incidence function < 0 would put the vertex strictly inside
all three edge half-spaces of the other triangle, by `IncRed.edges_neg_euler`). -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom N5Pilot.IncRed

theorem g_nonneg_of_evx (x : ℕ → ℝ) (hx : N5Pilot.Step1.EulerBox x)
    (hvx : ∀ m : Fin 3, EVX x 1 (m + 2) ∧ EVX x 0 (m + 2)) : ∀ k < 12, 0 ≤ gEuler k x := by
  intro k hk
  by_contra hneg; push_neg at hneg
  have e0 := edges_neg_euler x hx (2 * k) (by omega)
  have e1 := edges_neg_euler x hx (2 * k + 1) (by omega)
  interval_cases k
  · obtain ⟨e, he⟩ := (hvx 0).2.1 0
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 1).2.1 1
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 2).2.1 2
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 0).1.1 0
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 1).1.1 2
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 2).1.1 1
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 0).2.2 1
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 0).1.2 2
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 1).2.2 1
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 1).1.2 2
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 2).2.2 1
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith
  · obtain ⟨e, he⟩ := (hvx 2).1.2 2
    fin_cases e <;> simp [EVX, gEuler, inc, incTab, nrm, edgeEuler, edg, edgeTab, nrmT, nB] at he hneg e0 e1 <;> linarith

#print axioms g_nonneg_of_evx
end N5Pilot.AC
