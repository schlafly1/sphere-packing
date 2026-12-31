/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The N=6 main theorems with both certificates checked under `iv-gpu` (`lake build N6PureMainGpu`):
* global campaign: `RealFP.N6.NDFullGpu.n6_campaign_box0_gpu` (over `gen_ndfull.py --iv-gpu`
  modules `RealFPGridN6NDGenGpu.*` and `--pure` table modules);
* local: `N6.local_L25_gpu` (`N6Pure/CheckGpu.lean`, needs `certs/local25w.hex`).
Run on a CUDA GPU box (`aegis`, `spark`, or `gx10`). Not a default target; `N6` and
`N6/Statement.lean` do not import it.
-/
import N6Pure.MainOfCerts
import N6Pure.CheckGpu
import RealFPGridN6NDFullGpu

namespace N6.FinalP.Gpu

open Real SphereTriangles Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.P6 RealFP.N6.TabCertD2Pure
  N6.Global N6.Global.C6

set_option linter.concreteInstances false

#eval show IO Unit from do
  let n ← Interval64.Directed.backendName
  let b ← Interval64.Directed.backendId ()
  IO.println s!"interval backend: {n}"
  unless b != 2 do
    throw <| IO.userError "N6PureMainGpu needs the C interval kernels (not IV64_BACKEND=pure)."

theorem campaign_H : ∀ xs, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
    XHolds (n6Prob { collar := c25' }) [tab_d2_pure] xs := by
  have e : RealFP.N6.NDFullGpu.c25 = c25' := rfl
  rw [← e]; exact RealFP.N6.NDFullGpu.n6_campaign_box0_gpu

theorem a5_gpu : A5Stmt := a5_of_campaign tab_d2_pure_qs tab_d2_pure_hdr campaign_H

end N6.FinalP.Gpu

namespace N6

open Real SphereTriangles

theorem n6_main_gpu :
    (∃ P : TrianglePacking 6 cosEdgeStar, ∀ i k, (P.triangles i).v k = antiprismVerts i k) ∧
    (∀ c, c < cosEdgeStar → IsEmpty (TrianglePacking 6 c)) ∧
    (∀ P : TrianglePacking 6 cosEdgeStar, CongruentToVerts P antiprismVerts) :=
  n6_main_of_certs FinalP.Gpu.a5_gpu local_L25_gpu

theorem n6_nonempty_iff_gpu (c : ℝ) : Nonempty (TrianglePacking 6 c) ↔ cosEdgeStar ≤ c ∧ c < 1 :=
  n6_nonempty_iff_of_certs FinalP.Gpu.a5_gpu local_L25_gpu c

theorem n6_angle_gpu {θ : ℝ} (h1 : π / 3 < θ) (h2 : θ < π) :
    Nonempty (TrianglePacking 6 (edgeCosOfAngle θ)) ↔ θ ≤ thetaStar :=
  n6_angle_of_certs FinalP.Gpu.a5_gpu local_L25_gpu h1 h2

#print axioms n6_main_gpu
#print axioms n6_nonempty_iff_gpu
#print axioms n6_angle_gpu

end N6
