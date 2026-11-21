/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- N = 8: the octahedral (octant) packing attains the bound of `N8Octahedron.lean`. -/
module

public import SphereTriangles.N8Octahedron
public meta import SphereTriangles.N8Octahedron

@[expose] public section

namespace SphereTriangles
open SphericalTriangle
namespace N8

noncomputable def octV (b0 b1 b2 : Bool) : Fin 3 → Vec3 :=
  if xor (xor b0 b1) b2 then ![![sg b0, 0, 0], ![0, sg b1, 0], ![0, 0, sg b2]]
  else ![![sg b0, 0, 0], ![0, 0, sg b2], ![0, sg b1, 0]]

noncomputable def octTri (b0 b1 b2 : Bool) : SphericalTriangle where
  v := octV b0 b1 b2
  unit_vertices := by
    intro k
    cases b0 <;> cases b1 <;> cases b2 <;> fin_cases k <;> simp [octV, sg, dot, Matrix.vecHead, Matrix.vecTail]
  pos_oriented := by
    cases b0 <;> cases b1 <;> cases b2 <;> simp [octV, sg, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]

lemma octTri_equilateral (b0 b1 b2 : Bool) : (octTri b0 b1 b2).IsEquilateralWithEdgeCos 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [octTri, octV, sg, dot, Matrix.vecHead, Matrix.vecTail]

lemma octTri_interior (b0 b1 b2 : Bool) {x : Vec3} (hx : x ∈ (octTri b0 b1 b2).openInterior) :
    0 < sg b0 * x 0 ∧ 0 < sg b1 * x 1 ∧ 0 < sg b2 * x 2 := by
  have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [octTri, octV, sg, edgeNormal_zero, edgeNormal_one, edgeNormal_two, cross, dot, Matrix.vecHead, Matrix.vecTail] at h0 h1 h2 ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma sg_ne {b b' : Bool} (h : b ≠ b') : sg b' = -sg b := by
  cases b <;> cases b' <;> simp_all [sg]

def octBits (i : Fin 8) (k : Fin 3) : Bool := Nat.testBit i.val k.val

lemma octBits_sep : ∀ i j : Fin 8, i ≠ j → ∃ k : Fin 3, octBits i k ≠ octBits j k := by
  decide

/-- The octahedral packing: the 8 coordinate octants, edge cosine 0 (side 90°). -/
noncomputable def octPacking : EightTrianglePacking 0 where
  triangles i := octTri (octBits i 0) (octBits i 1) (octBits i 2)
  equilateral i := octTri_equilateral _ _ _
  pairwise_disjoint i j hij := by
    rw [DisjointInteriors, Set.disjoint_left]
    intro x hx hy
    obtain ⟨k, hk⟩ := octBits_sep i j hij
    have A := octTri_interior _ _ _ hx
    have B := octTri_interior _ _ _ hy
    have hs := sg_ne hk
    match k with
    | 0 => rw [hs] at B; linarith [A.1, B.1]
    | 1 => rw [hs] at B; linarith [A.2.1, B.2.1]
    | 2 => rw [hs] at B; linarith [A.2.2, B.2.2]

/-- **N = 8 sharp bound.** The maximal edge cosine bound `c ≥ 0` holds for every 8-packing and is
    attained by the octahedral (octant) packing. -/
theorem n8_sharp_bound :
    (∀ c : ℝ, ∀ P : EightTrianglePacking c, 0 ≤ c) ∧ Nonempty (EightTrianglePacking 0) :=
  ⟨fun _ P' => n8_packing_cos_edge_nonneg P', ⟨octPacking⟩⟩

end N8
end SphereTriangles
