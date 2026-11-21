/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 5 (symmetry breaking), first steps: rotations about z compose additively, and the
  θ* base triangle is invariant under the 120° rotation (vertices cycle k ↦ k+1). These give
  the reduction β ↦ β mod 2π/3 (and likewise σ) used by the spin tables.
-/
module

public import SphereTriangles.BaseTri
public meta import SphereTriangles.BaseTri


@[expose] public section

namespace SphereTriangles.Symmetry
open AtomGlue

lemma rotZ_add (a b : ℝ) (x : Vec3) : (rotZ a).app ((rotZ b).app x) = (rotZ (a + b)).app x := by
  funext i; fin_cases i <;>
  simp [rotZ, Real.cos_add, Real.sin_add] <;> ring

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

/-- 120° rotation sends base vertex 0 to vertex 1. -/
lemma tv_cycle0 : (rotZ (2 * Real.pi / 3)).app (tv 0) = tv 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  funext i
  have e : (rotZ (2 * Real.pi / 3)).app (tv 0) i =
      ![(-1 / 2) * tv 0 0 - Real.sqrt 3 / 2 * tv 0 1, Real.sqrt 3 / 2 * tv 0 0 + (-1 / 2) * tv 0 1,
        tv 0 2] i := by
    show ![_, _, _] i = _
    rw [cos_two_pi_div_three, sin_two_pi_div_three]
  rw [e]
  fin_cases i
  · show (-1 / 2) * ((1 / 2 : ℝ) * Real.sqrt 3) - Real.sqrt 3 / 2 * (0) = (-1 / 4 : ℝ) * Real.sqrt 3
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3
  · show Real.sqrt 3 / 2 * ((1 / 2 : ℝ) * Real.sqrt 3) + (-1 / 2) * (0) = 3 / 4
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3
  · show 1 / 2 = 1 / 2
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3

/-- 120° rotation sends base vertex 1 to vertex 2. -/
lemma tv_cycle1 : (rotZ (2 * Real.pi / 3)).app (tv 1) = tv 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  funext i
  have e : (rotZ (2 * Real.pi / 3)).app (tv 1) i =
      ![(-1 / 2) * tv 1 0 - Real.sqrt 3 / 2 * tv 1 1, Real.sqrt 3 / 2 * tv 1 0 + (-1 / 2) * tv 1 1,
        tv 1 2] i := by
    show ![_, _, _] i = _
    rw [cos_two_pi_div_three, sin_two_pi_div_three]
  rw [e]
  fin_cases i
  · show (-1 / 2) * ((-1 / 4 : ℝ) * Real.sqrt 3) - Real.sqrt 3 / 2 * (3 / 4) = (-1 / 4 : ℝ) * Real.sqrt 3
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3
  · show Real.sqrt 3 / 2 * ((-1 / 4 : ℝ) * Real.sqrt 3) + (-1 / 2) * (3 / 4) = -3 / 4
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3
  · show 1 / 2 = 1 / 2
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3

/-- 120° rotation sends base vertex 2 to vertex 0. -/
lemma tv_cycle2 : (rotZ (2 * Real.pi / 3)).app (tv 2) = tv 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  funext i
  have e : (rotZ (2 * Real.pi / 3)).app (tv 2) i =
      ![(-1 / 2) * tv 2 0 - Real.sqrt 3 / 2 * tv 2 1, Real.sqrt 3 / 2 * tv 2 0 + (-1 / 2) * tv 2 1,
        tv 2 2] i := by
    show ![_, _, _] i = _
    rw [cos_two_pi_div_three, sin_two_pi_div_three]
  rw [e]
  fin_cases i
  · show (-1 / 2) * ((-1 / 4 : ℝ) * Real.sqrt 3) - Real.sqrt 3 / 2 * (-3 / 4) = (1 / 2 : ℝ) * Real.sqrt 3
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3
  · show Real.sqrt 3 / 2 * ((-1 / 4 : ℝ) * Real.sqrt 3) + (-1 / 2) * (-3 / 4) = 0
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3
  · show 1 / 2 = 1 / 2
    first | ring1 | linear_combination (1 / 4 : ℝ) * h3 | linear_combination (-1 / 8 : ℝ) * h3

lemma tv_cycle (k : Fin 3) : (rotZ (2 * Real.pi / 3)).app (tv k) = tv (k + 1) := by
  fin_cases k
  · exact tv_cycle0
  · exact tv_cycle1
  · exact tv_cycle2

/-- Cyclically relabelled vertices give the same open interior. -/
lemma openInterior_cycle {T T' : SphericalTriangle} (h : ∀ k, T'.v k = T.v (k + 1)) :
    T'.openInterior = T.openInterior := by
  have hn : ∀ k, T'.edgeNormal k = T.edgeNormal (k + 1) := by
    intro k; fin_cases k
    · show cross (T'.v 1) (T'.v 2) = cross (T.v 2) (T.v 0); rw [h 1, h 2]; rfl
    · show cross (T'.v 2) (T'.v 0) = cross (T.v 0) (T.v 1); rw [h 2, h 0]; rfl
    · show cross (T'.v 0) (T'.v 1) = cross (T.v 1) (T.v 2); rw [h 0, h 1]; rfl
  ext x
  refine ⟨fun hx => ⟨hx.1, fun j => ?_⟩, fun hx => ⟨hx.1, fun k => ?_⟩⟩
  · have := hx.2 (j + 2); rw [hn] at this
    have e : j + 2 + 1 = j := by fin_cases j <;> rfl
    rwa [e] at this
  · rw [hn]; exact hx.2 (k + 1)

/-- Spinning the base triangle by 120° does not change its interior. -/
lemma interior_rotZ_add (β : ℝ) :
    ((rotZ (β + 2 * Real.pi / 3)).tri T0star).openInterior = ((rotZ β).tri T0star).openInterior := by
  apply openInterior_cycle; intro k
  show (rotZ (β + 2 * Real.pi / 3)).app (tv k) = (rotZ β).app (tv (k + 1))
  rw [← tv_cycle, rotZ_add]

lemma interior_B_add (d σ : ℝ) :
    ((rotY d).tri ((rotZ (σ + 2 * Real.pi / 3)).tri T0star)).openInterior =
      ((rotY d).tri ((rotZ σ).tri T0star)).openInterior := by
  apply openInterior_cycle; intro k
  show (rotY d).app ((rotZ (σ + 2 * Real.pi / 3)).app (tv k)) = (rotY d).app ((rotZ σ).app (tv (k + 1)))
  rw [← tv_cycle, rotZ_add]

/-- Reduction of an angle to the fundamental domain `[0, 2π/3)`. -/
lemma reduce (β : ℝ) : ∃ n : ℤ, 0 ≤ β - n * (2 * Real.pi / 3) ∧ β - n * (2 * Real.pi / 3) < 2 * Real.pi / 3 := by
  have hc : 0 < 2 * Real.pi / 3 := by positivity
  refine ⟨⌊β / (2 * Real.pi / 3)⌋, ?_, ?_⟩
  · have := Int.floor_le (β / (2 * Real.pi / 3))
    have := (le_div_iff₀ hc).1 this; linarith
  · have := Int.lt_floor_add_one (β / (2 * Real.pi / 3))
    have := (div_lt_iff₀ hc).1 this; nlinarith

/-- **Symmetry breaking.** Disjointness of the pose (β, d, σ) is equivalent to that of a pose with
    β, σ ∈ [0, 2π/3). -/
theorem disjoint_reduce (β d σ : ℝ) : ∃ β' σ' : ℝ,
    0 ≤ β' ∧ β' < 2 * Real.pi / 3 ∧ 0 ≤ σ' ∧ σ' < 2 * Real.pi / 3 ∧
    (DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ↔
     DisjointInteriors ((rotZ β').tri T0star) ((rotY d).tri ((rotZ σ').tri T0star))) := by
  have pA : Function.Periodic (fun b => ((rotZ b).tri T0star).openInterior) (2 * Real.pi / 3) :=
    fun b => interior_rotZ_add b
  have pB : Function.Periodic (fun s => ((rotY d).tri ((rotZ s).tri T0star)).openInterior)
      (2 * Real.pi / 3) := fun s => interior_B_add d s
  obtain ⟨n, hn0, hn1⟩ := reduce β
  obtain ⟨m, hm0, hm1⟩ := reduce σ
  refine ⟨_, _, hn0, hn1, hm0, hm1, ?_⟩
  have eA := pA.sub_int_mul_eq (x := β) n
  have eB := pB.sub_int_mul_eq (x := σ) m
  unfold DisjointInteriors; rw [eA, eB]

end SphereTriangles.Symmetry
