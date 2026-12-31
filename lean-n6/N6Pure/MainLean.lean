/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The N=6 main theorems with both certificates checked by realfp's pure-Lean checkers, choice (2): the pure checkers with the pure-Lean interval backend, no C kernels (`IV64_BACKEND=pure lake build N6PureMainLean`, in its own checkout).
See N6Pure/README.md.

* global campaign: realfp `RealFP.N6.NDFullPure.n6_campaign_box0_pure` (RealFPGridN6NDFullPure, over the `--pure`
  generated modules RealFPGridN6{Tab,Fine,ND}GenPure, which must be generated in realfp first), through
  `a5_of_campaign`;
* local: `N6.local_L25_pureLean` (N6Pure/CheckLean.lean, needs certs/local25w.hex).

Not a default target; N6 and N6/Statement.lean do not import it (their theorems stay proved by the C checkers).
The full build has not been run (2026-12-16): it runs every pure global and local check under `native_decide`.
The first command fails the build at once if the interval backend is not the one this file is for.
-/
import N6Pure.MainOfCerts
import N6Pure.CheckLean
import RealFPGridN6NDFullPure

namespace N6.FinalP.PureLean

open Real SphereTriangles Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.P6 RealFP.N6.TabCertD2Pure
  N6.Global N6.Global.C6

set_option linter.concreteInstances false

#eval show IO Unit from do
  let n ← Interval64.Directed.backendName
  let b ← Interval64.Directed.backendId ()
  IO.println s!"interval backend: {n}"
  unless b == 2 do
    throw <| IO.userError "N6PureMainLean needs the pure-Lean interval backend, but this build uses the C kernels. Rebuild with IV64_BACKEND=pure (in a separate checkout: it rebuilds realfp and N6), or build N6PureMainC instead."

/-- The pure-checker campaign claim on box0, with the collar written as `c25'`. -/
theorem campaign_H : ∀ xs, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
    XHolds (n6Prob { collar := c25' }) [tab_d2_pure] xs := by
  have e : RealFP.N6.NDFullPure.c25 = c25' := rfl
  rw [← e]; exact RealFP.N6.NDFullPure.n6_campaign_box0_pure

/-- **a5** from the pure-checker campaign. -/
theorem a5_pureLean : A5Stmt := a5_of_campaign tab_d2_pure_qs tab_d2_pure_hdr campaign_H

end N6.FinalP.PureLean

namespace N6

open Real SphereTriangles

/-- `N6.n6_main`, both certificates by the pure checkers (choice (2)). -/
theorem n6_main_pureLean :
    (∃ P : TrianglePacking 6 cosEdgeStar, ∀ i k, (P.triangles i).v k = antiprismVerts i k) ∧
    (∀ c, c < cosEdgeStar → IsEmpty (TrianglePacking 6 c)) ∧
    (∀ P : TrianglePacking 6 cosEdgeStar, CongruentToVerts P antiprismVerts) :=
  n6_main_of_certs FinalP.PureLean.a5_pureLean local_L25_pureLean

/-- `N6.n6_nonempty_iff`, both certificates by the pure checkers (choice (2)). -/
theorem n6_nonempty_iff_pureLean (c : ℝ) : Nonempty (TrianglePacking 6 c) ↔ cosEdgeStar ≤ c ∧ c < 1 :=
  n6_nonempty_iff_of_certs FinalP.PureLean.a5_pureLean local_L25_pureLean c

/-- `N6.n6_angle`, both certificates by the pure checkers (choice (2)). -/
theorem n6_angle_pureLean {θ : ℝ} (h1 : π / 3 < θ) (h2 : θ < π) :
    Nonempty (TrianglePacking 6 (edgeCosOfAngle θ)) ↔ θ ≤ thetaStar :=
  n6_angle_of_certs FinalP.PureLean.a5_pureLean local_L25_pureLean h1 h2

#print axioms n6_main_pureLean
#print axioms n6_nonempty_iff_pureLean
#print axioms n6_angle_pureLean

end N6
