/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The collar optimum is attained: the unique candidate of `collar_unique` is a packing, so it is an
  isolated strict local maximum in the collar (up to the gauge `w 0 = 0`).
-/
module

public import N19Opt.Kz.AllCerts
public meta import N19Opt.Kz.AllCerts
public import N19Opt.Kz.Attain
public meta import N19Opt.Kz.Attain

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv Finset Sh

/-- **Strict local maximum, attained and unique in the collar (up to gauge).** There is a packing
`(u*, w*)` in the collar such that every packing in the collar has `u ≥ u*`, with equality only at
`w = w*`. -/
theorem collar_strict_max : ∃ (us : ℝ) (ws : Fin 19 → Vec3), uLow ≤ us ∧ us ≤ uStar ∧ InNbhd ws ∧
    ConfigDisjoint us ws ∧ ∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
      us ≤ u ∧ (u = us → w = ws) := by
  obtain ⟨z, hzR, hz, H⟩ := unique_of_certs all_ok
  obtain ⟨h1, h2, hN⟩ := RG_admissible z hzR
  refine ⟨z 0, wOf z, h1, h2, hN, At.configDisjoint_z z hzR hz, fun u w hu hw hd => ?_⟩
  by_cases huS : u ≤ uStar
  · have hL : uLow ≤ u := Pl.localMax u w hu hw hd
    have hb := BxR.boxCertR u hL huS w hw
    have hc := constraints_of_disjoint u w hu hb hd
    have hdist := localize u w hu huS hw hd
    obtain ⟨hle, heq⟩ := H u w hL huS hw.1 hdist hc
    exact ⟨hle, fun he => w_eq_of_Pv u w hw.1 z (heq he)⟩
  · push Not at huS
    exact ⟨by linarith, fun he => absurd he (by linarith)⟩

/-- **Isolated strict local maximum.** The packing `(u*, w*)` lies in the collar, and every other packing
of the collar (`w ≠ w*`) has `u > u*`, i.e. a strictly smaller vertex angle. -/
theorem collar_isolated : ∃ (us : ℝ) (ws : Fin 19 → Vec3), -1 / 3 < us ∧ InNbhd ws ∧ ConfigDisjoint us ws ∧
    ∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w → w ≠ ws → us < u := by
  obtain ⟨us, ws, h1, -, hN, hD, H⟩ := collar_strict_max
  refine ⟨us, ws, by unfold uLow at h1; linarith, hN, hD, fun u w hu hw hd hne => ?_⟩
  obtain ⟨hle, heq⟩ := H u w hu hw hd
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (heq h.symm) hne

end Kz
end N19Opt
end SphereTriangles
