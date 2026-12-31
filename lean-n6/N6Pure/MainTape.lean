/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The N=6 main theorems with both certificates checked under `iv-tape` (`lake build N6PureMainTape`):
* global campaign: `RealFP.N6.NDFullTape.n6_campaign_box0_tape` (over `gen_ndfull.py --iv-tape`
  modules `RealFPGridN6NDGenTape.*` and `--pure` table modules);
* local: `N6.local_L25_tape` (`N6Pure/CheckTape.lean`, needs `certs/local25w.hex`).
Not a default target; `N6` and `N6/Statement.lean` do not import it.
-/
import N6Pure.MainOfCerts
import N6Pure.CheckTape
import RealFPGridN6NDFullTape

namespace N6.FinalP.Tape

open Real SphereTriangles Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.P6 RealFP.N6.TabCertD2Pure
  N6.Global N6.Global.C6

set_option linter.concreteInstances false

#eval show IO Unit from do
  let n ← Interval64.Directed.backendName
  let b ← Interval64.Directed.backendId ()
  IO.println s!"interval backend: {n}"
  unless b != 2 do
    throw <| IO.userError "N6PureMainTape needs the C interval kernels (not IV64_BACKEND=pure)."

theorem campaign_H : ∀ xs, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
    XHolds (n6Prob { collar := c25' }) [tab_d2_pure] xs := by
  have e : RealFP.N6.NDFullTape.c25 = c25' := rfl
  rw [← e]; exact RealFP.N6.NDFullTape.n6_campaign_box0_tape

theorem a5_tape : A5Stmt := a5_of_campaign tab_d2_pure_qs tab_d2_pure_hdr campaign_H

end N6.FinalP.Tape

namespace N6

open Real SphereTriangles

theorem n6_main_tape :
    (∃ P : TrianglePacking 6 cosEdgeStar, ∀ i k, (P.triangles i).v k = antiprismVerts i k) ∧
    (∀ c, c < cosEdgeStar → IsEmpty (TrianglePacking 6 c)) ∧
    (∀ P : TrianglePacking 6 cosEdgeStar, CongruentToVerts P antiprismVerts) :=
  n6_main_of_certs FinalP.Tape.a5_tape local_L25_tape

theorem n6_nonempty_iff_tape (c : ℝ) : Nonempty (TrianglePacking 6 c) ↔ cosEdgeStar ≤ c ∧ c < 1 :=
  n6_nonempty_iff_of_certs FinalP.Tape.a5_tape local_L25_tape c

theorem n6_angle_tape {θ : ℝ} (h1 : π / 3 < θ) (h2 : θ < π) :
    Nonempty (TrianglePacking 6 (edgeCosOfAngle θ)) ↔ θ ≤ thetaStar :=
  n6_angle_of_certs FinalP.Tape.a5_tape local_L25_tape h1 h2

#print axioms n6_main_tape
#print axioms n6_nonempty_iff_tape
#print axioms n6_angle_tape

end N6
