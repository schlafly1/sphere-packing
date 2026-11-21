/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 8: the optimal packing (c = 0, side 90°) is NOT unique up to isometry.

  `twistPacking`: the 4 upper octants (z > 0) together with the 4 lower octants rotated about the
  z-axis by the angle with cos = 3/5, sin = 4/5. The two hemispheres are tiled independently, so
  any rotation of the lower half gives a valid packing ("brick" tiling with T-junctions on the
  equator). `n8_not_unique`: no dot-preserving map sends the octahedral packing's vertices onto
  the twisted packing's vertices (octahedral vertex dots lie in {-1,0,1}; the twisted packing has
  vertices (1,0,0) and (3/5,4/5,0) with dot 3/5).
-/
module

public import SphereTriangles.N8Attain
public meta import SphereTriangles.N8Attain

@[expose] public section

namespace SphereTriangles
open SphericalTriangle
namespace N8

/-- Rotation about the z-axis with cos = 3/5, sin = 4/5. -/
noncomputable def rotZ (v : Vec3) : Vec3 := ![(3 * v 0 - 4 * v 1) / 5, (4 * v 0 + 3 * v 1) / 5, v 2]

noncomputable def rotTri (b0 b1 : Bool) : SphericalTriangle where
  v k := rotZ (octV b0 b1 false k)
  unit_vertices := by
    intro k
    cases b0 <;> cases b1 <;> fin_cases k <;>
      simp [rotZ, octV, sg, dot, Matrix.vecHead, Matrix.vecTail] <;> norm_num
  pos_oriented := by
    cases b0 <;> cases b1 <;> simp [rotZ, octV, sg, det3, dot, cross, Matrix.vecHead, Matrix.vecTail] <;>
      norm_num

lemma rotTri_equilateral (b0 b1 : Bool) : (rotTri b0 b1).IsEquilateralWithEdgeCos 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    cases b0 <;> cases b1 <;> simp [rotTri, rotZ, octV, sg, dot, Matrix.vecHead, Matrix.vecTail] <;>
      norm_num

lemma rotTri_interior (b0 b1 : Bool) {x : Vec3} (hx : x ∈ (rotTri b0 b1).openInterior) :
    0 < sg b0 * (3 * x 0 + 4 * x 1) ∧ 0 < sg b1 * (-4 * x 0 + 3 * x 1) ∧ x 2 < 0 := by
  have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2
  cases b0 <;> cases b1 <;>
    simp [rotTri, rotZ, octV, sg, edgeNormal_zero, edgeNormal_one, edgeNormal_two, cross, dot, Matrix.vecHead, Matrix.vecTail] at h0 h1 h2 ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Upper octants (bit 2 set) and rotated lower octants. -/
noncomputable def twistTri (i : Fin 8) : SphericalTriangle :=
  if octBits i 2 then octTri (octBits i 0) (octBits i 1) true else rotTri (octBits i 0) (octBits i 1)

lemma twist_interior (i : Fin 8) {x : Vec3} (hx : x ∈ (twistTri i).openInterior) :
    (octBits i 2 = true → 0 < sg (octBits i 0) * x 0 ∧ 0 < sg (octBits i 1) * x 1 ∧ 0 < x 2) ∧
    (octBits i 2 = false → 0 < sg (octBits i 0) * (3 * x 0 + 4 * x 1) ∧
       0 < sg (octBits i 1) * (-4 * x 0 + 3 * x 1) ∧ x 2 < 0) := by
  unfold twistTri at hx
  constructor
  · intro h; rw [if_pos h] at hx
    have := octTri_interior _ _ _ hx; simpa [sg] using this
  · intro h; rw [if_neg (by simp [h])] at hx; exact rotTri_interior _ _ hx

noncomputable def twistPacking : EightTrianglePacking 0 where
  triangles := twistTri
  equilateral i := by
    unfold twistTri; split_ifs
    · exact octTri_equilateral _ _ _
    · exact rotTri_equilateral _ _
  pairwise_disjoint i j hij := by
    rw [DisjointInteriors, Set.disjoint_left]
    intro x hx hy
    have A := twist_interior i hx
    have B := twist_interior j hy
    obtain ⟨k, hk⟩ := octBits_sep i j hij
    have hs := sg_ne hk
    cases hi2 : octBits i 2 <;> cases hj2 : octBits j 2
    · have a := A.2 hi2; have b := B.2 hj2
      match k with
      | 0 => rw [hs] at b; nlinarith [a.1, b.1]
      | 1 => rw [hs] at b; nlinarith [a.2.1, b.2.1]
      | 2 => exact absurd (hi2.trans hj2.symm) hk
    · linarith [(A.2 hi2).2.2, (B.1 hj2).2.2]
    · linarith [(A.1 hi2).2.2, (B.2 hj2).2.2]
    · have a := A.1 hi2; have b := B.1 hj2
      match k with
      | 0 => rw [hs] at b; nlinarith [a.1, b.1]
      | 1 => rw [hs] at b; nlinarith [a.2.1, b.2.1]
      | 2 => exact absurd (hi2.trans hj2.symm) hk

lemma sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

lemma octV_coord (b0 b1 b2 : Bool) (k j : Fin 3) :
    octV b0 b1 b2 k j = 1 ∨ octV b0 b1 b2 k j = 0 ∨ octV b0 b1 b2 k j = -1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> fin_cases k <;> fin_cases j <;>
    simp [octV, sg, Matrix.vecHead, Matrix.vecTail]

lemma tri_mul {a b : ℝ} (ha : a = 1 ∨ a = 0 ∨ a = -1) (hb : b = 1 ∨ b = 0 ∨ b = -1) :
    a * b = 1 ∨ a * b = 0 ∨ a * b = -1 := by
  rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;> simp [h, h']

lemma oct_dot_ne (i i' : Fin 8) (k k' : Fin 3) :
    dot ((octPacking.triangles i).v k) ((octPacking.triangles i').v k') ≠ 3 / 5 := by
  show dot (octV _ _ _ k) (octV _ _ _ k') ≠ 3 / 5
  unfold dot
  have p0 := tri_mul (octV_coord (octBits i 0) (octBits i 1) (octBits i 2) k 0)
    (octV_coord (octBits i' 0) (octBits i' 1) (octBits i' 2) k' 0)
  have p1 := tri_mul (octV_coord (octBits i 0) (octBits i 1) (octBits i 2) k 1)
    (octV_coord (octBits i' 0) (octBits i' 1) (octBits i' 2) k' 1)
  have p2 := tri_mul (octV_coord (octBits i 0) (octBits i 1) (octBits i 2) k 2)
    (octV_coord (octBits i' 0) (octBits i' 1) (octBits i' 2) k' 2)
  rcases p0 with h0 | h0 | h0 <;> rcases p1 with h1 | h1 | h1 <;> rcases p2 with h2 | h2 | h2 <;>
    rw [h0, h1, h2] <;> norm_num

/-- **N = 8 optimal packing is not unique.** No inner-product-preserving map `Q` (in particular
    no orthogonal map) carries the octahedral packing onto the twisted packing, i.e. makes every
    vertex of the twisted packing the image of an octahedral vertex. -/
theorem n8_not_unique :
    ¬ ∃ Q : Vec3 → Vec3, (∀ x y, dot (Q x) (Q y) = dot x y) ∧
      ∀ j k, ∃ i k', (twistPacking.triangles j).v k = Q ((octPacking.triangles i).v k') := by
  rintro ⟨Q, hQ, h⟩
  obtain ⟨i, k, hA⟩ := h 5 0
  obtain ⟨i', k', hB⟩ := h 1 0
  have b5 : octBits 5 2 = true ∧ octBits 5 0 = true ∧ octBits 5 1 = false := by decide
  have b1 : octBits 1 2 = false ∧ octBits 1 0 = true ∧ octBits 1 1 = false := by decide
  have e : dot ((twistPacking.triangles 5).v 0) ((twistPacking.triangles 1).v 0) = 3 / 5 := by
    show dot ((twistTri 5).v 0) ((twistTri 1).v 0) = 3 / 5
    simp only [twistTri, b5.1, b5.2.1, b5.2.2, b1.1, b1.2.1, b1.2.2, if_true]
    simp [octTri, rotTri, rotZ, octV, sg, dot, Matrix.vecHead, Matrix.vecTail]
  rw [hA, hB, hQ] at e
  exact oct_dot_ne _ _ _ _ e

end N8
end SphereTriangles
