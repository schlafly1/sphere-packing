/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The size optimum over the collar is pinned between `uLow` and `uFeas`.
  Combines `localMax` (BranchCert.lean) with the feasible packing in the collar (FeasCollar.lean).
-/
module

public import N19Opt.BranchCert
public meta import N19Opt.BranchCert
public import N19Opt.Feasible
public meta import N19Opt.Feasible
public import N19Opt.FeasCollar
public meta import N19Opt.FeasCollar

@[expose] public section

namespace SphereTriangles
namespace N19Opt

open FC

noncomputable section

/-- Edge cosine of the configurations of size `u`: `c(u) = (2u + 3u²)/(1 + 2u + 3u²)`. -/
def edgeCosOf (u : ℝ) : ℝ := (2 * u + 3 * u ^ 2) / (1 + 2 * u + 3 * u ^ 2)

/-- The sizes `u` of packings in the collar. -/
def collarSizes : Set ℝ := {u | -1 / 3 < u ∧ ∃ w, InNbhd w ∧ ConfigDisjoint u w}

lemma uFeas_eq : uFeas = (107687563748405649033000000000000000000000 : ℝ) /
    380715824865527420447294831337494026164911 := by
  simp only [uFeas, fA, fB]; norm_num

/-- **Collar optimum, two-sided.**
  (1) every packing in the collar has `u ≥ uLow`;
  (2) the explicit packing `(uFeas, wF)` is a packing in the collar;
  (3) `uFeas - uLow` is the explicit rational below (about `4.76·10⁻²¹`);
  (4) its edge cosine is `cFeas`, the edge cosine of `Feasible.lean`. -/
theorem collar_optimum :
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w → uLow ≤ u) ∧
    (-1 / 3 < uFeas ∧ InNbhd wF ∧ ConfigDisjoint uFeas wF) ∧
    uFeas - uLow = (1812750206887938857864494824912810172040965167 : ℝ) /
      380715824865527420447294831337494026164911000000000000000000000000 ∧
    edgeCosOf uFeas = cFeas := by
  refine ⟨Pl.localMax, ⟨uFeas_gt, inNbhd_feas, configDisjoint_feas⟩, ?_, ?_⟩
  · rw [uFeas_eq]; unfold uLow; norm_num
  · rw [uFeas_eq]; unfold edgeCosOf cFeas; norm_num

/-- The infimum of the collar sizes lies in `[uLow, uFeas]`, an interval of length below `5·10⁻²¹`. -/
theorem collar_inf :
    uFeas ∈ collarSizes ∧ uLow ≤ sInf collarSizes ∧ sInf collarSizes ≤ uFeas ∧
      0 < uFeas - uLow ∧ uFeas - uLow < 5 / 10 ^ 21 := by
  obtain ⟨hmax, ⟨hu, hw, hd⟩, heq, -⟩ := collar_optimum
  have hmem : uFeas ∈ collarSizes := ⟨hu, wF, hw, hd⟩
  have hlb : uLow ∈ lowerBounds collarSizes := fun u ⟨hu', w, hw', hd'⟩ => hmax u w hu' hw' hd'
  refine ⟨hmem, le_csInf ⟨_, hmem⟩ fun u hu' => hlb hu', csInf_le ⟨uLow, hlb⟩ hmem, ?_, ?_⟩
  · rw [heq]; norm_num
  · rw [heq]; norm_num

end

end N19Opt
end SphereTriangles
