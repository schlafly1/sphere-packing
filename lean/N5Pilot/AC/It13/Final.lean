/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.It13.Top
import N5Pilot.AC.Geo2
import N5Pilot.AC.Link
/-! Item 1 (arc consistency) for the v2 box, assembled.
From the initial angle bounds of `Item1Hyp` (|a_S| ≤ 90°, the eight central-triangle angles ≤ 6°,
spins ≤ 60°, and Euler-pose vertex exclusion VX for triangles 2,3,4 against triangles 0 and 1),
the 14-iteration AC certificate `ac_final` yields |a_S| ≤ 19° and every spin ≤ 13.5°. -/
namespace N5Pilot.AC.It13
open N5Pilot.AC

lemma hS_std : hS = hSstd := rfl
lemma hE_std : hE = hEstd := rfl
lemma init_std : init = initRoot := rfl
lemma PP_std : PP = PPstd := rfl

def KS : ℤ := 180388626432
def KE : ℤ := 223338299392
lemma hKS : allAbs finS27 0 KS = true := by decide +kernel
lemma hKE0 : allAbs finE27_0 2 KE = true := by decide +kernel
lemma hKE1 : allAbs finE27_1 2 KE = true := by decide +kernel
lemma hKE2 : allAbs finE27_2 2 KE = true := by decide +kernel

theorem item1_final (x : ℕ → ℝ) (h : Item1Hyp x) :
    |x 0| ≤ degA 19 ∧ ∀ m : Fin 3, |x (3 * m + 5)| ≤ degA (27 / 2) :=
  ac_conclude finS27 finE27_0 finE27_1 finE27_2 KS KE
    (fun tS tE hF hI => ac_final tS tE hF hI) hKS hKE0 hKE1 hKE2
    (by simp only [KS]; norm_num) (by simp only [KE]; norm_num) x h

/-- Item 1 in Lean, in Step1's terms: the initial bounds and Euler VX give the v2 Euler box. -/
theorem item1_eulerBox (x : ℕ → ℝ) (h : Item1Hyp x) : N5Pilot.Step1.EulerBox x :=
  eulerBox_of x h (item1_final x h)

#print axioms item1_final
#print axioms item1_eulerBox
end N5Pilot.AC.It13
