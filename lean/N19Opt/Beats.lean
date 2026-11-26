/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The explicit packing of `N19Opt/Feasible.lean` beats the icosahedron minus a face.  Its edge
  cosine `cFeas` is below the icosahedral value `1/√5`, and its vertex angle
  `arccos (cFeas / (1 + cFeas))` exceeds `72° = 2π/5`.
-/
module

public import N19Opt.Feasible
public meta import N19Opt.Feasible
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace SphereTriangles
namespace N19Opt

open Real

lemma cFeas_pos : 0 < cFeas := by unfold cFeas; norm_num

/-- The edge cosine of the explicit packing is below the icosahedral value `1/√5`. -/
theorem cFeas_lt_inv_sqrt5 : cFeas < 1 / Real.sqrt 5 := by
  have h5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc2 : 5 * cFeas ^ 2 < 1 := by unfold cFeas; norm_num
  rw [lt_div_iff₀ h5]
  by_contra h
  push Not at h
  nlinarith [mul_le_mul h h zero_le_one (by positivity)]

/-- `cos 72° = (√5 - 1)/4`. -/
lemma cos_two_pi_div_five : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 8 : ℝ) * hs

/-- The vertex angle `θ = arccos (c/(1+c))` of the explicit packing exceeds `72° = 2π/5`. -/
theorem theta_feas_gt_72 : 2 * π / 5 < Real.arccos (cFeas / (1 + cFeas)) := by
  have hc := cFeas_pos
  have hlt := cFeas_lt_inv_sqrt5
  have h5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  have hcs : cFeas * Real.sqrt 5 < 1 := by rwa [lt_div_iff₀ h5] at hlt
  have hx : cFeas / (1 + cFeas) < (Real.sqrt 5 - 1) / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 hcs)]
  have hpi : 0 ≤ 2 * π / 5 := by positivity
  have hpi' : 2 * π / 5 ≤ π := by linarith [Real.pi_pos]
  rw [← Real.arccos_cos hpi hpi', cos_two_pi_div_five]
  apply Real.arccos_lt_arccos
  · have : 0 ≤ cFeas / (1 + cFeas) := by positivity
    linarith
  · exact hx
  · nlinarith

/-- **The explicit N = 19 packing beats the icosahedron minus a face.** Nineteen congruent
  equilateral spherical triangles with pairwise disjoint interiors, edge cosine `cFeas < 1/√5`,
  and vertex angle above `72°`. -/
theorem n19opt_beats_ico :
    (∃ T : Fin 19 → SphericalTriangle,
      (∀ i, (T i).IsEquilateralWithEdgeCos cFeas) ∧ ∀ i j, i ≠ j → DisjointInteriors (T i) (T j)) ∧
    cFeas < 1 / Real.sqrt 5 ∧ 2 * π / 5 < Real.arccos (cFeas / (1 + cFeas)) :=
  ⟨n19opt_feasible, cFeas_lt_inv_sqrt5, theta_feas_gt_72⟩

end N19Opt
end SphereTriangles
