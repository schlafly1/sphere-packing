/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Global(θ_t) and a5 unconditionally: the table tab_d2 (qs and header by rfl) and the campaign theorem
n6_campaign_box0 (realfp RealFPGridN6NDFull: all campaign data, by native_decide) at the 2.5° collar c25
discharge the hypothesis H of global_rows and a5_near.
-/
import N6.Global.C6
import RealFPGridN6NDFull

namespace N6.Global

open Real SphereTriangles Matrix Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.P6 RealFP.N6.TabCertD2
  RealFP.N6.NDFull N6.Global.C6

set_option linter.concreteInstances false

theorem tab_d2_qs : tab_d2.qs = RealFP.N6.PairTab.qs := rfl
theorem tab_d2_hdr : tab_d2.hdr = hdr6 := rfl
theorem c25_eq : c25 = c25' := rfl

/-- The campaign claim on box0 (n6_campaign_box0), with the collar written as c25'. -/
theorem campaign_H : ∀ xs, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
    XHolds (n6Prob { collar := c25' }) [tab_d2] xs := by
  rw [← c25_eq]; exact n6_campaign_box0

/-- **Global(θ_t), geometric form**: every TrianglePacking 6 c_t normalizes to a box0 point congruent to
the packing, with a copy row whose centres are within the 2.5° collar of the packing's centres. -/
theorem global_rows_ct (P : TrianglePacking 6 N6.Tab.cT) :
    ∃ x, Box0R N6.Tab.cT x ∧ CongruentToVerts P (fun k p => poseM x k *ᵥ triC N6.Tab.cT p) ∧
      ∃ (r : Nat) (row : List KI), rows[r]? = some row ∧ row.length = 10 ∧ ∀ k : Fin 5,
        (c25' : ℝ) ≤ dot (centreN x k.succ)
          (sph ((row.map rv).getD (2 * k) 0) ((row.map rv).getD (2 * k + 1) 0)) :=
  global_rows (g := { collar := c25' }) (by show (0 : ℚ) < 1 / 2 ^ 1100; positivity) tab_d2_qs tab_d2_hdr
    campaign_H P

/-- **a5**: every TrianglePacking 6 c_t normalizes to a box0 point x congruent to the packing, and an exact
copy (a, refl, m, σ) of q*(6) has each centre within 2.5° of the packing's (k = 0 exactly). -/
theorem a5_ct (P : TrianglePacking 6 N6.Tab.cT) :
    ∃ x, Box0R N6.Tab.cT x ∧ CongruentToVerts P (fun k p => poseM x k *ᵥ triC N6.Tab.cT p) ∧
      ∃ (a : Fin 6) (refl : Bool) (m : ℕ) (σ : Equiv.Perm (Fin 6)), m < 3 ∧ σ 0 = a ∧
        ∀ k : Fin 6, cos (deg 2.5) ≤ dot (centreN x k) (copyM a refl m *ᵥ (frameD3 (σ k) *ᵥ ez)) :=
  a5_near tab_d2_qs tab_d2_hdr campaign_H P

end N6.Global
