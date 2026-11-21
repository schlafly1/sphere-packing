/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.It13.R27
namespace N5Pilot.AC.It13
open N5Pilot.AC
/-- AC certificate: 14 iterations of spin/rig_run.py replayed sequentially with tree covers. Every (t_S, t_E)
    in the root boxes satisfying VX (polynomial form) on the six contact pairs lies in the final boxes. -/
theorem ac_final (tS : Fin 3 → ℝ) (tE : Fin 3 → Fin 3 → ℝ) (hF : FeasP PP tS tE) (hI : InvP PP init tS tE) :
    InvP PP ⟨finS27, ![finE27_0, finE27_1, finE27_2]⟩ tS tE := chunk27 tS tE hF (chunk26 tS tE hF (chunk25 tS tE hF (chunk24 tS tE hF (chunk23 tS tE hF (chunk22 tS tE hF (chunk21 tS tE hF (chunk20 tS tE hF (chunk19 tS tE hF (chunk18 tS tE hF (chunk17 tS tE hF (chunk16 tS tE hF (chunk15 tS tE hF (chunk14 tS tE hF (chunk13 tS tE hF (chunk12 tS tE hF (chunk11 tS tE hF (chunk10 tS tE hF (chunk9 tS tE hF (chunk8 tS tE hF (chunk7 tS tE hF (chunk6 tS tE hF (chunk5 tS tE hF (chunk4 tS tE hF (chunk3 tS tE hF (chunk2 tS tE hF (chunk1 tS tE hF (chunk0 tS tE hF (hI))))))))))))))))))))))))))))
#print axioms ac_final
end N5Pilot.AC.It13
