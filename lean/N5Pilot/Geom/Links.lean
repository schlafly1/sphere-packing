/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Geom.Link0
import N5Pilot.Geom.Link1
import N5Pilot.Geom.Link2
import N5Pilot.Geom.Link3
import N5Pilot.Geom.Link4
import N5Pilot.Geom.Link5
import N5Pilot.Geom.Link6
import N5Pilot.Geom.Link7
import N5Pilot.Geom.Link8
import N5Pilot.Geom.Link9
import N5Pilot.Geom.Link10
import N5Pilot.Geom.Link11
import Mathlib.Tactic.IntervalCases
/-!
# Geometry link for all twelve contacts
-/
namespace N5Pilot.Geom
open N5Pilot

/-- each certificate polynomial `gC_k` is a positive multiple of the Cayley numerator of contact function `k`
at `z = RHO ⊙ y`; hence it is ≥ 0 exactly when the contact function itself is ≥ 0 -/
theorem gC_nonneg_iff (k : ℕ) (hk : k < 12) (y : ℕ → ℝ) :
    0 ≤ evp (Common.gsC.getD k []) y ↔ 0 ≤ contact k (fun i => RHO i * y i) := by
  rw [contact_nonneg_iff]
  interval_cases k
  · rw [show Common.gsC.getD 0 [] = Common.gC0 from rfl, link0]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 1 [] = Common.gC1 from rfl, link1]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 2 [] = Common.gC2 from rfl, link2]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 3 [] = Common.gC3 from rfl, link3]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 4 [] = Common.gC4 from rfl, link4]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 5 [] = Common.gC5 from rfl, link5]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 6 [] = Common.gC6 from rfl, link6]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 7 [] = Common.gC7 from rfl, link7]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 8 [] = Common.gC8 from rfl, link8]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 9 [] = Common.gC9 from rfl, link9]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 10 [] = Common.gC10 from rfl, link10]; exact mul_nonneg_iff_of_pos_left (by norm_num)
  · rw [show Common.gsC.getD 11 [] = Common.gC11 from rfl, link11]; exact mul_nonneg_iff_of_pos_left (by norm_num)

end N5Pilot.Geom
