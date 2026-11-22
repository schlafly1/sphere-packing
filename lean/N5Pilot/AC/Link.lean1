/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Step1
import N5Pilot.AC.Geo2
/-! Link: the AC conclusion plus the central-angle hypothesis give Step1's `EulerBox`. -/
namespace N5Pilot.AC

theorem eulerBox_of (x : ℕ → ℝ) (h : Item1Hyp x)
    (hac : |x 0| ≤ degA 19 ∧ ∀ m : Fin 3, |x (3 * m + 5)| ≤ degA (27 / 2)) :
    N5Pilot.Step1.EulerBox x := by
  refine ⟨fun k hk => ?_, hac.1, fun m hm => ?_⟩
  · have hk' : k ∈ [1, 2, 3, 4, 6, 7, 9, 10] := by simpa [N5Pilot.Top.CENTER] using hk
    exact h.cen k hk'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact (by simpa using hac.2 0 : |x _| ≤ degA (27 / 2))
    · exact (by simpa using hac.2 1 : |x _| ≤ degA (27 / 2))
    · exact (by simpa using hac.2 2 : |x _| ≤ degA (27 / 2))

end N5Pilot.AC
#print axioms N5Pilot.AC.eulerBox_of
