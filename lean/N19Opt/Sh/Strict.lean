/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Localization (quantitative strictness) of the collar optimum.

  At the level `uStar = ⌈uFeas⌉₂₄` (the 24-digit ceiling of the size of the explicit feasible packing
  `(uFeas, wF)`), every packing of the collar lies within distance `ρ = 1.2·10⁻⁹` of `what`
  (`shellCert`, an SOS certificate with an extra shell entry). By nesting, the same holds for every
  packing of size `u ≤ uStar`. Equivalently: every packing of the collar at distance `≥ ρ` from
  `what` is strictly worse than the feasible packing (`u > uStar ≥ uFeas`).
-/
module

public import N19Opt.Collar
public meta import N19Opt.Collar
public import N19Opt.Sh.BoxCheck
public meta import N19Opt.Sh.BoxCheck
public import N19Opt.Sh.ShellCert
public meta import N19Opt.Sh.ShellCert

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Sh

open FC

noncomputable section

lemma uStar_gt : -1 / 3 < uStar := by unfold uStar; norm_num

/-- **Localization.** Every packing of the collar of size `u ≤ uStar` lies within distance
  `ρ = 1.2·10⁻⁹` of `what`. -/
theorem localize (u : ℝ) (w : Fin 19 → Vec3) (hu : -1 / 3 < u) (huS : u ≤ uStar)
    (hw : InNbhd w) (hd : ConfigDisjoint u w) : distSq w < rhoSq := by
  by_contra hge
  push Not at hge
  have hsub : ∀ i, coneInt (vert uStar w i) ⊆ coneInt (vert u w i) := by
    intro i
    refine coneInt_subset (vert u w i) (vert uStar w i) ((uStar - u) / (1 + 3 * u)) ?_
      (det_vert_pos u hu w i) (fun k => vert_shift u uStar hu w i k)
    have : 0 < 1 + 3 * u := by linarith
    exact div_nonneg (by linarith) this.le
  have hd' : ConfigDisjoint uStar w := fun i j hij => (hd i j hij).mono (hsub i) (hsub j)
  exact shellCert w hw (constraints_of_disjoint uStar w uStar_gt (boxCertS w hw) hd') hge

/-- Contrapositive form: far from `what`, every packing of the collar is strictly worse than
  the feasible packing `(uFeas, wF)`. -/
theorem far_worse (u : ℝ) (w : Fin 19 → Vec3) (hu : -1 / 3 < u) (hw : InNbhd w)
    (hd : ConfigDisjoint u w) (hfar : rhoSq ≤ distSq w) : uFeas < u := by
  have h1 : uFeas ≤ uStar := by rw [uFeas_eq]; unfold uStar; norm_num
  by_contra h
  push Not at h
  exact absurd (localize u w hu (h.trans h1) hw hd) (not_lt.2 hfar)

/-- **Collar optimum, localized.**
  (1) `uFeas ≤ uStar < uFeas + 10⁻²⁴`;
  (2) every packing of the collar has `u ≥ uLow` (`collar_optimum`), and if `u ≤ uStar` (in
      particular if it is at least as good as the feasible packing) it lies within
      distance `ρ = 1.2·10⁻⁹` of `what`;
  (3) the feasible packing `wF` itself lies within distance `ρ` of `what`;
  (4) every packing of the collar at distance `≥ ρ` from `what` has `u > uFeas`. -/
theorem collar_localized :
    (uFeas ≤ uStar ∧ uStar - uFeas < 1 / 10 ^ 24) ∧
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
      uLow ≤ u ∧ (u ≤ uStar → distSq w < rhoSq)) ∧
    distSq wF < rhoSq ∧
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
      rhoSq ≤ distSq w → uFeas < u) := by
  refine ⟨⟨?_, ?_⟩, fun u w hu hw hd => ⟨Pl.localMax u w hu hw hd, fun h => localize u w hu h hw hd⟩,
    ?_, far_worse⟩
  · rw [uFeas_eq]; unfold uStar; norm_num
  · rw [uFeas_eq]; unfold uStar; norm_num
  · exact localize uFeas wF uFeas_gt (by rw [uFeas_eq]; unfold uStar; norm_num) inNbhd_feas
      configDisjoint_feas

end

end Sh
end N19Opt
end SphereTriangles
