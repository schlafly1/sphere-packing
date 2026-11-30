/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public meta import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Sqrt
public meta import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public meta import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Basic
public meta import Mathlib.Logic.Equiv.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public meta import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Packings of congruent spherical polygons: all Palomar-checkable theorems

This is the single Palomar entry (`comparator_all.json`, proofs in `SolutionAll`). Every theorem
below is proved in this repository with only the axioms `propext`, `Quot.sound` and
`Classical.choice`. All definitions are self-contained copies of the repository's definitions
(same names, namespaces and bodies).

* `SphereTriangles`: congruent equilateral triangles (N = 2, 3, 4, 8; N = 5 existence and a local
  certificate; N = 19 packings beating the icosahedron minus a face), regular squares (N = 2, 3,
  5, 6), and triangles packing `RP²` (N = 1, 2, 3, 4, 10).
* `NGonN3`: congruent regular `n`-gons for N = 2, 3, 4, 5, 6 and every `n ≥ 3`, and polygons of
  different sizes (maximizing the smallest polygon is the same problem).

Not stated here: the sharp bound and uniqueness for five triangles (proved only modulo
`native_decide`, which Palomar does not permit), and the N = 19 collar theorems
(`comparator_n19.json`; too large for the Palomar budget). See `VERIFY.md`.
-/

@[expose] public section

namespace SphereTriangles
/-- A point in Euclidean 3-space ℝ³. -/
abbrev Vec3 := Fin 3 → ℝ
/-- Standard Euclidean dot product on ℝ³. -/
def dot (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2
/-- Standard 3D cross product u × v. -/
def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]
/-- Scalar triple product det(u, v, w) = ⟨u × v, w⟩. -/
def det3 (u v w : Vec3) : ℝ :=
  dot (cross u v) w
/-- The unit 2-sphere S² ⊂ ℝ³. -/
def UnitSphere : Set Vec3 :=
  {x : Vec3 | dot x x = 1}
/-- A spherical triangle on S² represented by an ordered triple of positively oriented unit vertices (v₀, v₁, v₂) lying in an open hemisphere (det(v₀, v₁, v₂) > 0). -/
structure SphericalTriangle where
  v : Fin 3 → Vec3
  unit_vertices : ∀ k : Fin 3, dot (v k) (v k) = 1
  pos_oriented : det3 (v 0) (v 1) (v 2) > 0

namespace SphericalTriangle
/-- The three unnormalized inward-pointing edge normals n_k = v_{k+1} × v_{k+2}. -/
def edgeNormal (T : SphericalTriangle) (k : Fin 3) : Vec3 :=
  Fin.cases (cross (T.v 1) (T.v 2))
    (Fin.cases (cross (T.v 2) (T.v 0)) (fun _ => cross (T.v 0) (T.v 1))) k
/-- The open interior int(T) ⊂ S² is the intersection of S² with the three open linear half-spaces ⟨n_k, x⟩ > 0. -/
def openInterior (T : SphericalTriangle) : Set Vec3 :=
  {x ∈ UnitSphere | ∀ k : Fin 3, dot (T.edgeNormal k) x > 0}
/-- A spherical triangle is equilateral with edge cosine `cos_a = cos(a)` if every pair of distinct vertices has inner product `cos_a`. By the spherical law of cosines, an interior vertex angle `θ ∈ (π/3, 2π/3)` corresponds to `cos_a = cos θ / (1 - cos θ)`. -/
def IsEquilateralWithEdgeCos (T : SphericalTriangle) (cos_a : ℝ) : Prop :=
  dot (T.v 0) (T.v 1) = cos_a ∧
  dot (T.v 1) (T.v 2) = cos_a ∧
  dot (T.v 2) (T.v 0) = cos_a
end SphericalTriangle
/-- Two spherical triangles have disjoint open interiors on S². -/
def DisjointInteriors (T₁ T₂ : SphericalTriangle) : Prop :=
  Disjoint T₁.openInterior T₂.openInterior
/-- A packing of 5 congruent equilateral spherical triangles on S² with edge cosine `cos_a`. -/
structure FiveTrianglePacking (cos_a : ℝ) where
  triangles : Fin 5 → SphericalTriangle
  equilateral : ∀ i : Fin 5, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 5, i ≠ j → DisjointInteriors (triangles i) (triangles j)
/-- A packing of 3 congruent equilateral spherical triangles on S² with edge cosine `cos_a`. -/
structure ThreeTrianglePacking (cos_a : ℝ) where
  triangles : Fin 3 → SphericalTriangle
  equilateral : ∀ i : Fin 3, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 3, i ≠ j → DisjointInteriors (triangles i) (triangles j)
def negVec (u : Vec3) : Vec3 := fun j => -u j
/-- **Degenerate convention.** An equilateral triangle of angle cosine `-1` (edge cosine `-1/2`).  `SphericalTriangle.pos_oriented` forbids it. -/
structure HemiTriangle where
  v : Fin 3 → Vec3
  pole : Vec3
  unit_vertices : ∀ k : Fin 3, dot (v k) (v k) = 1
  edge01 : dot (v 0) (v 1) = -1 / 2
  edge12 : dot (v 1) (v 2) = -1 / 2
  edge20 : dot (v 2) (v 0) = -1 / 2
  pole_unit : dot pole pole = 1
  pole_orth0 : dot pole (v 0) = 0
  pole_orth1 : dot pole (v 1) = 0
  pole_orth2 : dot pole (v 2) = 0
  pole_side : 0 < det3 (v 0) (v 1) pole

namespace HemiTriangle
/-- Open hemisphere on the side of `pole`.  The vertex triple may still spin on the boundary great circle; the interior depends only on `pole`. -/
def openInterior (H : HemiTriangle) : Set Vec3 :=
  {x | dot x x = 1 ∧ 0 < dot H.pole x}
end HemiTriangle
/-- Manuscript formulas.  `c` is the interior-angle cosine, not the edge cosine. -/
noncomputable def angleCosToEdge (c : ℝ) : ℝ := c / (1 - c)
noncomputable def angleCosToCircumSq (c : ℝ) : ℝ := (1 + c) / ((Nat.cast 3 : ℝ) * (1 - c))
/-- Every triple of unit vectors with equal pairwise inner products has that inner product at least `-1/2`. -/
theorem equilateral_edge_cos_ge_neg_half (v0 v1 v2 : Vec3) (c : ℝ)
    (h0 : dot v0 v0 = 1) (h1 : dot v1 v1 = 1) (h2 : dot v2 v2 = 1)
    (h01 : dot v0 v1 = c) (h12 : dot v1 v2 = c) (h20 : dot v2 v0 = c) :
    -1 / 2 ≤ c := by sorry
/-- A nondegenerate equilateral triangle has edge cosine strictly above `-1/2`. -/
theorem n2_nondegenerate_edge_cos_gt {T : SphericalTriangle} {c : ℝ}
    (hT : T.IsEquilateralWithEdgeCos c) : -1 / 2 < c := by sorry
/-- Two open hemispheres are disjoint if and only if their poles are opposite. -/
theorem n2_hemispheres_disjoint_iff (H K : HemiTriangle) :
    Disjoint H.openInterior K.openInterior ↔ K.pole = negVec H.pole := by sorry
/-- Opposite degenerate hemispheres attain angle cosine `-1`, where the edge cosine is `-1/2` and `cos² R = 0`. -/
theorem n2_hemisphere_pair :
    angleCosToEdge (-1) = -1 / 2 ∧
    angleCosToCircumSq (-1) = 0 ∧
    ∃ H K : HemiTriangle, Disjoint H.openInterior K.openInterior ∧ K.pole = negVec H.pole := by
  sorry

noncomputable section
/-- The quadratic field element √3. -/
def sq3 : ℝ := Real.sqrt (Nat.cast 3)
/-- At the optimal angle θ* = arccos(-1/7), the negative cosine is 1/7 and the spherical edge cosine is cos(a*) = cos(θ*) / (1 - cos(θ*)) = -1/8. -/
def optimalNegCosTheta : ℝ := (1 : ℝ) / (Nat.cast 7 : ℝ)
def optimalCosTheta : ℝ := -(1 : ℝ) / (Nat.cast 7 : ℝ)
def optimalCosEdge : ℝ := -(1 : ℝ) / (Nat.cast 8 : ℝ)
/-- Optimal interior angle cosine `cos(θ*(3)) = -1/2` (`θ*(3) = 120° = 2π/3`) and optimal spherical edge cosine `cos(a*(3)) = cos(θ*) / (1 - cos(θ*)) = -1/3`. -/
def n3OptimalCosTheta : ℝ := -(1 : ℝ) / (Nat.cast 2 : ℝ)
def n3OptimalCosEdge  : ℝ := -(1 : ℝ) / (Nat.cast 3 : ℝ)
/-- The 4 unit vertices of the regular tetrahedron inscribed in `S²`, over `ℚ(√3)`: `V₀ = (√3/3)(1, 1, 1)`, `V₁ = (√3/3)(1, -1, -1)`, `V₂ = (√3/3)(-1, 1, -1)`, `V₃ = (√3/3)(-1, -1, 1)`. -/
def v_Tet0 : Vec3 := ![ sq3 / 3,  sq3 / 3,  sq3 / 3]
def v_Tet1 : Vec3 := ![ sq3 / 3, -sq3 / 3, -sq3 / 3]
def v_Tet2 : Vec3 := ![-sq3 / 3,  sq3 / 3, -sq3 / 3]
def v_Tet3 : Vec3 := ![-sq3 / 3, -sq3 / 3,  sq3 / 3]
/-- The 3 unit vertices of the antipodal southern face `F₂⁻ = (W₀, W₁, W₂)` inside the third 120° spherical lune `W₂`: `W₀ = -V₀ = (-√3/3, -√3/3, -√3/3)`, `W₁ = V₁ + (2/3)V₀ = (5√3/9, -√3/9, -√3/9)`, `W₂ = V₃ + (2/3)V₀ = (-√3/9, -√3/9, 5√3/9)`. -/
def v_W0 : Vec3 := ![-sq3 / 3, -sq3 / 3, -sq3 / 3]
def v_W1 : Vec3 := ![ 5 * sq3 / 9, -sq3 / 9, -sq3 / 9]
def v_W2 : Vec3 := ![-sq3 / 9, -sq3 / 9,  5 * sq3 / 9]
/-- Vertex maps for `F₀⁺ = (V₀, V₁, V₂)`, `F₁⁺ = (V₀, V₂, V₃)`, `F₂⁺ = (V₀, V₃, V₁)`, and `F₂⁻ = (W₀, W₁, W₂)`. -/
def v_F0_plus : Fin 3 → Vec3
  | ⟨0, _⟩ => v_Tet0
  | ⟨1, _⟩ => v_Tet1
  | ⟨2, _⟩ => v_Tet2
def v_F1_plus : Fin 3 → Vec3
  | ⟨0, _⟩ => v_Tet0
  | ⟨1, _⟩ => v_Tet2
  | ⟨2, _⟩ => v_Tet3
def v_F2_plus : Fin 3 → Vec3
  | ⟨0, _⟩ => v_Tet0
  | ⟨1, _⟩ => v_Tet3
  | ⟨2, _⟩ => v_Tet1
def v_F2_minus : Fin 3 → Vec3
  | ⟨0, _⟩ => v_W0
  | ⟨1, _⟩ => v_W1
  | ⟨2, _⟩ => v_W2
/-- Class I reference faces, as vertex maps: three faces of the regular tetrahedron. -/
def classIVerts : Fin 3 → Fin 3 → Vec3
  | 0 => v_F0_plus
  | 1 => v_F1_plus
  | 2 => v_F2_plus
/-- Class II reference faces. The third face is the flipped lune `F₂⁻`. -/
def classIIVerts : Fin 3 → Fin 3 → Vec3
  | 0 => v_F0_plus
  | 1 => v_F1_plus
  | 2 => v_F2_minus
/-- The fourth face `F₃_tet = (V₁, V₃, V₂)` of the regular spherical tetrahedron at `cos a = -1/3`. -/
def v_F3_tet : Fin 3 → Vec3
  | ⟨0, _⟩ => v_Tet1
  | ⟨1, _⟩ => v_Tet3
  | ⟨2, _⟩ => v_Tet2
/-- The four faces of the regular tetrahedral packing, as vertex maps. -/
def n4FaceVerts : Fin 4 → Fin 3 → Vec3
  | 0 => v_F0_plus
  | 1 => v_F1_plus
  | 2 => v_F2_plus
  | 3 => v_F3_tet
/-- A packing of 4 congruent equilateral spherical triangles on `S²` with edge cosine `cos_a`. -/
structure FourTrianglePacking (cos_a : ℝ) where
  triangles : Fin 4 → SphericalTriangle
  equilateral : ∀ i : Fin 4, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 4, i ≠ j → DisjointInteriors (triangles i) (triangles j)
/-- Every triangle in a 3-packing has edge cosine at least `-1/3`. -/
theorem n3_packing_cos_edge_ge {c : ℝ} (P : ThreeTrianglePacking c) :
    n3OptimalCosEdge ≤ c := by sorry
/-- Every triangle in a 4-packing has edge cosine at least `-1/3`. -/
theorem n4_packing_cos_edge_ge {c : ℝ} (P : FourTrianglePacking c) :
    n3OptimalCosEdge ≤ c := by sorry
/-- The bounds for three and four triangles are sharp, and both are attained. -/
theorem n3_n4_sharp_bound :
    (∀ c, ∀ _ : ThreeTrianglePacking c, n3OptimalCosEdge ≤ c) ∧
    (∀ c, ∀ _ : FourTrianglePacking c, n3OptimalCosEdge ≤ c) ∧
    Nonempty (ThreeTrianglePacking n3OptimalCosEdge) ∧
    Nonempty (FourTrianglePacking n3OptimalCosEdge) := by sorry
/-- Every optimal 3-packing is, after a cyclic relabeling, the orthogonal image of Class I or Class II, as vertex sets of the tetrahedron and flipped-lune faces. -/
theorem n3_classification_vertices (P : ThreeTrianglePacking n3OptimalCosEdge) :
    ∃ (Q : Vec3 → Vec3) (r : Fin 3),
      (∀ x y, dot (Q x) (Q y) = dot x y) ∧
      ((∀ i k,
          (∃ k', (P.triangles (i + r)).v k = Q (classIVerts i k')) ∧
          (∃ k', Q (classIVerts i k) = (P.triangles (i + r)).v k')) ∨
       (∀ i k,
          (∃ k', (P.triangles (i + r)).v k = Q (classIIVerts i k')) ∧
          (∃ k', Q (classIIVerts i k) = (P.triangles (i + r)).v k'))) := by sorry
/-- Every optimal 4-packing is the orthogonal image of the regular tetrahedron, as vertex sets. -/
theorem n4_uniqueness_vertices (P : FourTrianglePacking n3OptimalCosEdge) :
    ∃ Q : Vec3 → Vec3, (∀ x y, dot (Q x) (Q y) = dot x y) ∧
      ∀ i k,
        (∃ k', (P.triangles i).v k = Q (n4FaceVerts i k')) ∧
        (∃ k', Q (n4FaceVerts i k) = (P.triangles i).v k') := by sorry
/-- A packing of five congruent equilateral triangles exists at edge cosine `-1/8`. -/
theorem n5_existence_at_optimal_angle :
    Nonempty (FiveTrianglePacking optimalCosEdge) := by sorry

namespace N8
open SphericalTriangle
/-- A packing of 8 congruent equilateral spherical triangles with edge cosine `cos_a`. -/
structure EightTrianglePacking (cos_a : ℝ) where
  triangles : Fin 8 → SphericalTriangle
  equilateral : ∀ i : Fin 8, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 8, i ≠ j → DisjointInteriors (triangles i) (triangles j)
def sg (b : Bool) : ℝ := if b then 1 else -1
noncomputable def octV (b0 b1 b2 : Bool) : Fin 3 → Vec3 :=
  if xor (xor b0 b1) b2 then ![![sg b0, 0, 0], ![0, sg b1, 0], ![0, 0, sg b2]]
  else ![![sg b0, 0, 0], ![0, 0, sg b2], ![0, sg b1, 0]]
/-- A positively oriented orthonormal basis of `ℝ³`. -/
structure ONBFrame where
  q0 : Vec3
  q1 : Vec3
  q2 : Vec3
  h00 : dot q0 q0 = 1
  h11 : dot q1 q1 = 1
  h22 : dot q2 q2 = 1
  h01 : dot q0 q1 = 0
  h02 : dot q0 q2 = 0
  h12 : dot q1 q2 = 0
  hdet : det3 q0 q1 q2 = 1
def fin3_0 : Fin 3 := Fin.mk 0 (Nat.zero_lt_succ 2)
def fin3_1 : Fin 3 := Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
def fin3_2 : Fin 3 := Fin.mk 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))
def preimage (F : ONBFrame) (x : Vec3) : Vec3 :=
  fun j => x fin3_0 * F.q0 j + x fin3_1 * F.q1 j + x fin3_2 * F.q2 j
def OnOpenEdge (T : SphericalTriangle) (x : Vec3) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
    ∀ t, x t = α * (T.v i) t + β * (T.v j) t
def HasVertices (T : SphericalTriangle) (a b c : Vec3) : Prop :=
  (∀ k, T.v k = a ∨ T.v k = b ∨ T.v k = c) ∧
  (∃ k, T.v k = a) ∧ (∃ k, T.v k = b) ∧ (∃ k, T.v k = c)
/-- Upper coordinate octants, or lower coordinate octants rotated about `e₂`. -/
def refVertex (c s : ℝ) (upper : Bool) (b0 b1 : Bool) : Fin 3 → Vec3 :=
  if upper then octV b0 b1 true
  else fun k =>
    let v := octV b0 b1 false k
    ![c * v fin3_0 - s * v fin3_1,
      s * v fin3_0 + c * v fin3_1,
      v fin3_2]
/-- No vertex of the packing lies in an open edge of any triangle. -/
def CornerToCorner (P : EightTrianglePacking 0) : Prop :=
  ∀ i j : Fin 8, ∀ k : Fin 3, ¬ OnOpenEdge (P.triangles j) ((P.triangles i).v k)
/-- Eight triangles of edge cosine `0` exist, and no packing has negative edge cosine. -/
theorem n8_sharp_bound :
    (∀ c : ℝ, ∀ P : EightTrianglePacking c, 0 ≤ c) ∧ Nonempty (EightTrianglePacking 0) := by
  sorry
/-- Every optimal 8-packing is a twisted octahedron. -/
theorem n8_classification (P : EightTrianglePacking 0) :
    ∃ F : ONBFrame, ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      ∀ i : Fin 8, ∃ upper : Bool, ∃ b0 b1 : Bool,
        HasVertices (P.triangles i)
          (preimage F (refVertex c s upper b0 b1 0))
          (preimage F (refVertex c s upper b0 b1 1))
          (preimage F (refVertex c s upper b0 b1 2)) := by sorry
/-- A corner-to-corner optimal 8-packing is a regular octahedron in some orthonormal frame. -/
theorem n8_corner_to_corner_octahedron (P : EightTrianglePacking 0)
    (hcc : CornerToCorner P) :
    ∃ F : ONBFrame, ∀ i, ∃ b0 b1 b2 : Bool,
      HasVertices (P.triangles i)
        (preimage F (octV b0 b1 b2 0))
        (preimage F (octV b0 b1 b2 1))
        (preimage F (octV b0 b1 b2 2)) := by sorry
end N8
/-- A vector in the 12-D intrinsic tangent space ℝ¹² around the C_{3h} optimum: x = (a_S, b_S, c_S, a_0, b_0, c_0, a_1, b_1, c_1, a_2, b_2, c_2). -/
@[ext]
structure Vec12 where
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ
  x5 : ℝ
  x6 : ℝ
  x7 : ℝ
  x8 : ℝ
  x9 : ℝ
  x10 : ℝ
  x11 : ℝ
instance : Zero Vec12 := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- Componentwise non-negativity u ≥ 0 on ℝ¹². -/
def Vec12.Nonneg (u : Vec12) : Prop :=
  0 ≤ u.x0 ∧ 0 ≤ u.x1 ∧ 0 ≤ u.x2 ∧ 0 ≤ u.x3 ∧
  0 ≤ u.x4 ∧ 0 ≤ u.x5 ∧ 0 ≤ u.x6 ∧ 0 ≤ u.x7 ∧
  0 ≤ u.x8 ∧ 0 ≤ u.x9 ∧ 0 ≤ u.x10 ∧ 0 ≤ u.x11
/-- Membership in the 12-D hypercube [-r, r]¹². -/
def Vec12.InCube (x : Vec12) (r : ℝ) : Prop :=
  (-r ≤ x.x0 ∧ x.x0 ≤ r) ∧ (-r ≤ x.x1 ∧ x.x1 ≤ r) ∧
  (-r ≤ x.x2 ∧ x.x2 ≤ r) ∧ (-r ≤ x.x3 ∧ x.x3 ≤ r) ∧
  (-r ≤ x.x4 ∧ x.x4 ≤ r) ∧ (-r ≤ x.x5 ∧ x.x5 ≤ r) ∧
  (-r ≤ x.x6 ∧ x.x6 ≤ r) ∧ (-r ≤ x.x7 ∧ x.x7 ≤ r) ∧
  (-r ≤ x.x8 ∧ x.x8 ≤ r) ∧ (-r ≤ x.x9 ∧ x.x9 ≤ r) ∧
  (-r ≤ x.x10 ∧ x.x10 ≤ r) ∧ (-r ≤ x.x11 ∧ x.x11 ≤ r)
/-- A 12 × 12 real matrix represented by its 12 row vectors in ℝ¹². -/
@[ext]
structure Mat12 where
  r0 : Vec12
  r1 : Vec12
  r2 : Vec12
  r3 : Vec12
  r4 : Vec12
  r5 : Vec12
  r6 : Vec12
  r7 : Vec12
  r8 : Vec12
  r9 : Vec12
  r10 : Vec12
  r11 : Vec12
/-- Standard Euclidean dot product on ℝ¹². -/
def dot12 (u v : Vec12) : ℝ :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
  u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7 +
  u.x8 * v.x8 + u.x9 * v.x9 + u.x10 * v.x10 + u.x11 * v.x11
/-- Squared Euclidean norm ‖x‖₂² on ℝ¹². -/
def normSq12 (x : Vec12) : ℝ :=
  dot12 x x
/-- Matrix-vector product A x on ℝ¹². -/
def mulVec12 (A : Mat12) (x : Vec12) : Vec12 :=
  ⟨dot12 A.r0 x, dot12 A.r1 x, dot12 A.r2 x, dot12 A.r3 x,
   dot12 A.r4 x, dot12 A.r5 x, dot12 A.r6 x, dot12 A.r7 x,
   dot12 A.r8 x, dot12 A.r9 x, dot12 A.r10 x, dot12 A.r11 x⟩
/-- Positive left nullvector λ = (1,1,1,1,1,1, 6,6,6,6,6,6)ᵀ ∈ ker(Jᵀ). -/
def lam : Vec12 := ⟨
  1,
  1,
  1,
  1,
  1,
  1,
  (Nat.cast 6 : ℝ),
  (Nat.cast 6 : ℝ),
  (Nat.cast 6 : ℝ),
  (Nat.cast 6 : ℝ),
  (Nat.cast 6 : ℝ),
  (Nat.cast 6 : ℝ)⟩
/-- Right nullvector (1-D C_{3h} flex direction) d ∈ ker(J) with ‖d‖₂² = (Nat.cast 11 : ℝ). -/
def d_flex : Vec12 := ⟨
  (Nat.cast 2 : ℝ),
  0,
  0,
  1,
  1 * sq3 / (Nat.cast 3 : ℝ),
  -1,
  1,
  1 * sq3 / (Nat.cast 3 : ℝ),
  -1,
  1,
  1 * sq3 / (Nat.cast 3 : ℝ),
  -1⟩
/-- Exact (Nat.cast 12 : ℝ) × (Nat.cast 12 : ℝ) Positivstellensatz multiplier matrix K₀ over ℚ(√(Nat.cast 3 : ℝ)). -/
def K₀ : Mat12 := ⟨
  ⟨-(Nat.cast 26237 : ℝ) * sq3 / (Nat.cast 16940 : ℝ), -(Nat.cast 41 : ℝ)/(Nat.cast 40 : ℝ), (Nat.cast 151 : ℝ) * sq3 / (Nat.cast 120 : ℝ), -(Nat.cast 3853 : ℝ) * sq3 / (Nat.cast 4235 : ℝ), (Nat.cast 17729 : ℝ)/(Nat.cast 4235 : ℝ), -(Nat.cast 37556 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 1879 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 69 : ℝ)/(Nat.cast 242 : ℝ), (Nat.cast 419 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), (Nat.cast 2171 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), -(Nat.cast 103 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 307 : ℝ) * sq3 / (Nat.cast 3630 : ℝ)⟩,
  ⟨-(Nat.cast 26237 : ℝ) * sq3 / (Nat.cast 16940 : ℝ), (Nat.cast 12 : ℝ)/(Nat.cast 5 : ℝ), -(Nat.cast 7 : ℝ) * sq3 / (Nat.cast 60 : ℝ), (Nat.cast 2171 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), -(Nat.cast 103 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 307 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), -(Nat.cast 3853 : ℝ) * sq3 / (Nat.cast 4235 : ℝ), (Nat.cast 17729 : ℝ)/(Nat.cast 4235 : ℝ), -(Nat.cast 37556 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 1879 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 69 : ℝ)/(Nat.cast 242 : ℝ), (Nat.cast 419 : ℝ) * sq3 / (Nat.cast 3630 : ℝ)⟩,
  ⟨-(Nat.cast 26237 : ℝ) * sq3 / (Nat.cast 16940 : ℝ), -(Nat.cast 11 : ℝ)/(Nat.cast 8 : ℝ), -(Nat.cast 137 : ℝ) * sq3 / (Nat.cast 120 : ℝ), -(Nat.cast 1879 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 69 : ℝ)/(Nat.cast 242 : ℝ), (Nat.cast 419 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), (Nat.cast 2171 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), -(Nat.cast 103 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 307 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), -(Nat.cast 3853 : ℝ) * sq3 / (Nat.cast 4235 : ℝ), (Nat.cast 17729 : ℝ)/(Nat.cast 4235 : ℝ), -(Nat.cast 37556 : ℝ) * sq3 / (Nat.cast 12705 : ℝ)⟩,
  ⟨-(Nat.cast 49 : ℝ) * sq3 / (Nat.cast 484 : ℝ), (Nat.cast 181 : ℝ)/(Nat.cast 280 : ℝ), (Nat.cast 157 : ℝ) * sq3 / (Nat.cast 840 : ℝ), -(Nat.cast 2446 : ℝ) * sq3 / (Nat.cast 4235 : ℝ), -(Nat.cast 2962 : ℝ)/(Nat.cast 847 : ℝ), (Nat.cast 7577 : ℝ) * sq3 / (Nat.cast 2541 : ℝ), (Nat.cast 2342 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 211 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 65 : ℝ) * sq3 / (Nat.cast 726 : ℝ), (Nat.cast 10613 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), (Nat.cast 453 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 1051 : ℝ) * sq3 / (Nat.cast 3630 : ℝ)⟩,
  ⟨-(Nat.cast 49 : ℝ) * sq3 / (Nat.cast 484 : ℝ), -(Nat.cast 3 : ℝ)/(Nat.cast 70 : ℝ), -(Nat.cast 5 : ℝ) * sq3 / (Nat.cast 12 : ℝ), (Nat.cast 10613 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), (Nat.cast 453 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 1051 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), -(Nat.cast 2446 : ℝ) * sq3 / (Nat.cast 4235 : ℝ), -(Nat.cast 2962 : ℝ)/(Nat.cast 847 : ℝ), (Nat.cast 7577 : ℝ) * sq3 / (Nat.cast 2541 : ℝ), (Nat.cast 2342 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 211 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 65 : ℝ) * sq3 / (Nat.cast 726 : ℝ)⟩,
  ⟨-(Nat.cast 49 : ℝ) * sq3 / (Nat.cast 484 : ℝ), -(Nat.cast 169 : ℝ)/(Nat.cast 280 : ℝ), (Nat.cast 193 : ℝ) * sq3 / (Nat.cast 840 : ℝ), (Nat.cast 2342 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 211 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 65 : ℝ) * sq3 / (Nat.cast 726 : ℝ), (Nat.cast 10613 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), (Nat.cast 453 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 1051 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), -(Nat.cast 2446 : ℝ) * sq3 / (Nat.cast 4235 : ℝ), -(Nat.cast 2962 : ℝ)/(Nat.cast 847 : ℝ), (Nat.cast 7577 : ℝ) * sq3 / (Nat.cast 2541 : ℝ)⟩,
  ⟨(Nat.cast 28957 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), (Nat.cast 87 : ℝ)/(Nat.cast 20 : ℝ), (Nat.cast 11 : ℝ) * sq3 / (Nat.cast 20 : ℝ), (Nat.cast 12511 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 5653 : ℝ)/(Nat.cast 8470 : ℝ), (Nat.cast 74363 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), -(Nat.cast 5639 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 281 : ℝ)/(Nat.cast 242 : ℝ), (Nat.cast 1289 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), (Nat.cast 12148 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 47 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 3067 : ℝ) * sq3 / (Nat.cast 3630 : ℝ)⟩,
  ⟨-(Nat.cast 65 : ℝ) * sq3 / (Nat.cast 726 : ℝ), (Nat.cast 473 : ℝ)/(Nat.cast 140 : ℝ), (Nat.cast 157 : ℝ) * sq3 / (Nat.cast 140 : ℝ), (Nat.cast 8927 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 2445 : ℝ)/(Nat.cast 1694 : ℝ), -(Nat.cast 10261 : ℝ) * sq3 / (Nat.cast 5082 : ℝ), -(Nat.cast 9223 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 1849 : ℝ)/(Nat.cast 1210 : ℝ), (Nat.cast 401 : ℝ) * sq3 / (Nat.cast 726 : ℝ), (Nat.cast 8564 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 397 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 2351 : ℝ) * sq3 / (Nat.cast 3630 : ℝ)⟩,
  ⟨(Nat.cast 28957 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), -(Nat.cast 27 : ℝ)/(Nat.cast 20 : ℝ), -(Nat.cast 49 : ℝ) * sq3 / (Nat.cast 20 : ℝ), (Nat.cast 12148 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 47 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 3067 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), (Nat.cast 12511 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 5653 : ℝ)/(Nat.cast 8470 : ℝ), (Nat.cast 74363 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), -(Nat.cast 5639 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 281 : ℝ)/(Nat.cast 242 : ℝ), (Nat.cast 1289 : ℝ) * sq3 / (Nat.cast 3630 : ℝ)⟩,
  ⟨-(Nat.cast 65 : ℝ) * sq3 / (Nat.cast 726 : ℝ), -1/(Nat.cast 140 : ℝ), -(Nat.cast 9 : ℝ) * sq3 / (Nat.cast 4 : ℝ), (Nat.cast 8564 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 397 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 2351 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), (Nat.cast 8927 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 2445 : ℝ)/(Nat.cast 1694 : ℝ), -(Nat.cast 10261 : ℝ) * sq3 / (Nat.cast 5082 : ℝ), -(Nat.cast 9223 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 1849 : ℝ)/(Nat.cast 1210 : ℝ), (Nat.cast 401 : ℝ) * sq3 / (Nat.cast 726 : ℝ)⟩,
  ⟨(Nat.cast 28957 : ℝ) * sq3 / (Nat.cast 25410 : ℝ), -(Nat.cast 3 : ℝ), (Nat.cast 19 : ℝ) * sq3 / (Nat.cast 10 : ℝ), -(Nat.cast 5639 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 281 : ℝ)/(Nat.cast 242 : ℝ), (Nat.cast 1289 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), (Nat.cast 12148 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 47 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 3067 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), (Nat.cast 12511 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 5653 : ℝ)/(Nat.cast 8470 : ℝ), (Nat.cast 74363 : ℝ) * sq3 / (Nat.cast 25410 : ℝ)⟩,
  ⟨-(Nat.cast 65 : ℝ) * sq3 / (Nat.cast 726 : ℝ), -(Nat.cast 118 : ℝ)/(Nat.cast 35 : ℝ), (Nat.cast 79 : ℝ) * sq3 / (Nat.cast 70 : ℝ), -(Nat.cast 9223 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 1849 : ℝ)/(Nat.cast 1210 : ℝ), (Nat.cast 401 : ℝ) * sq3 / (Nat.cast 726 : ℝ), (Nat.cast 8564 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), -(Nat.cast 397 : ℝ)/(Nat.cast 1210 : ℝ), -(Nat.cast 2351 : ℝ) * sq3 / (Nat.cast 3630 : ℝ), (Nat.cast 8927 : ℝ) * sq3 / (Nat.cast 12705 : ℝ), (Nat.cast 2445 : ℝ)/(Nat.cast 1694 : ℝ), -(Nat.cast 10261 : ℝ) * sq3 / (Nat.cast 5082 : ℝ)⟩⟩
/-- Squared norm of the orthogonal component ‖e_⊥(x)‖₂² = ‖x‖₂² - ⟨d, x⟩² / (Nat.cast 11 : ℝ). -/
def normSq_perp (x : Vec12) : ℝ :=
  normSq12 x - (dot12 d_flex x) ^ 2 / (Nat.cast 11 : ℝ)
/-- Squared coordinate along the unit flex direction s_x² = ⟨d, x⟩² / 11. -/
def s_flex_sq (x : Vec12) : ℝ :=
  (dot12 d_flex x) ^ 2 / (Nat.cast 11 : ℝ)
/-- The linear Positivstellensatz multiplier vector Λ(x) = λ - K₀ x. -/
def Lambda (x : Vec12) : Vec12 :=
  let kx := mulVec12 K₀ x
  ⟨lam.x0 - kx.x0, lam.x1 - kx.x1, lam.x2 - kx.x2, lam.x3 - kx.x3,
   lam.x4 - kx.x4, lam.x5 - kx.x5, lam.x6 - kx.x6, lam.x7 - kx.x7,
   lam.x8 - kx.x8, lam.x9 - kx.x9, lam.x10 - kx.x10, lam.x11 - kx.x11⟩
/-- Upper bound 0.05235988 rad > 3.00° × (π / 180) ≈ 0.05235987756 rad. -/
def rad_3deg_ub : ℝ := (Nat.cast 5235988 : ℝ) / (Nat.cast 100000000 : ℝ)
/-- Entries of the certified (Nat.cast 2 : ℝ) × (Nat.cast 2 : ℝ) Positivstellensatz matrix M on [-(Nat.cast 3 : ℝ).00°, (Nat.cast 3 : ℝ).00°]¹². -/
def M11_3deg : ℝ := (Nat.cast 1756958 : ℝ) / (Nat.cast 1000000 : ℝ)
def M22_3deg : ℝ := (Nat.cast 1145710 : ℝ) / (Nat.cast 1000000 : ℝ)
def M12_3deg : ℝ := (Nat.cast 1317937 : ℝ) / (Nat.cast 1000000 : ℝ)
/-- On the cube of radius `3°`, a feasible first-order perturbation enclosed by the Positivstellensatz inequality is zero. -/
theorem local_uniqueness_from_positivstellensatz
    (x g : Vec12) (Δρ s_abs e_norm : ℝ)
    (hx : Vec12.InCube x rad_3deg_ub)
    (hρ : 0 ≤ Δρ)
    (hg : Vec12.Nonneg g)
    (hs : s_abs ^ 2 = s_flex_sq x)
    (he : e_norm ^ 2 = normSq_perp x)
    (hub : dot12 (Lambda x) g ≤
      -(315 / 4) * Δρ -
        (1 / 2) * (M11_3deg * s_abs ^ 2 - 2 * M12_3deg * s_abs * e_norm + M22_3deg * e_norm ^ 2)) :
    Δρ = 0 ∧ x = 0 := by sorry
end
/-- Class I and Class II vertex sets are not images of each other under any map of `ℝ³` and any cyclic relabeling of the faces. -/
theorem classI_vertices_not_classII :
    ¬ ∃ (Q : Vec3 → Vec3) (r : Fin 3), ∀ i k, ∃ k',
      Q (classIVerts i k) = classIIVerts (i + r) k' := by sorry

namespace SquaresN3
/-- A regular spherical square with edge-normal parameters `s = sin r`, `t = cos r`. -/
structure RegSquare where
  c : Vec3
  e₁ : Vec3
  e₂ : Vec3
  hc : dot c c = 1
  h₁ : dot e₁ e₁ = 1
  h₂ : dot e₂ e₂ = 1
  hc₁ : dot c e₁ = 0
  hc₂ : dot c e₂ = 0
  h₁₂ : dot e₁ e₂ = 0
def RegSquare.normal (s t : ℝ) (Q : RegSquare) : Fin 4 → Vec3 :=
  fun k =>
    Fin.cases (fun j => s * Q.c j + t * Q.e₁ j)
      (Fin.cases (fun j => s * Q.c j + (-t) * Q.e₁ j)
        (Fin.cases (fun j => s * Q.c j + t * Q.e₂ j)
          (fun _ => fun j => s * Q.c j + (-t) * Q.e₂ j))) k
def RegSquare.interior (s t : ℝ) (Q : RegSquare) : Set Vec3 :=
  {x | ∀ k, 0 < dot (Q.normal s t k) x}
noncomputable def r3 : ℝ := Real.sqrt (Nat.cast 3)
/-- The four signed frame axes.  Rotating them by a right angle does not change the square. -/
def frameDir (Q : RegSquare) : Fin 4 → Vec3 :=
  fun k =>
    Fin.cases Q.e₁
      (Fin.cases (fun j => -Q.e₁ j)
        (Fin.cases Q.e₂ (fun _ => fun j => -Q.e₂ j))) k
/-- Unit contact point of the two caps when the centers are 120° apart. -/
def contact (A B : RegSquare) : Vec3 := fun j => A.c j + B.c j
/-- Tangential component of `B.c` at `A.c`, when `A.c · B.c = -1/2`. -/
noncomputable def tang (A B : RegSquare) : Vec3 :=
  fun j => B.c j + ((1 : ℝ) / (Nat.cast 2 : ℝ)) * A.c j
/-- Unit vector at `A.c` pointing toward `B.c`. -/
noncomputable def axisToward (A B : RegSquare) : Vec3 :=
  fun j => ((Nat.cast 2 : ℝ) / r3) * tang A B j
/-- Every regular square in a 3-packing has inradius cosine at least `1/2`, hence `cos² R` at least `1/7`. -/
theorem n3_squares_bound {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (Q : Fin 3 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    1 / 4 ≤ t ^ 2 ∧ 1 / 7 ≤ t ^ 2 / (1 + s ^ 2) := by sorry
/-- The right prism attains `cos² R = 1/7`. -/
theorem n3_squares_prism_exists :
    ∃ s t : ℝ, 0 < s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧ t ^ 2 / (1 + s ^ 2) = 1 / 7 ∧
      ∃ Q : Fin 3 → RegSquare,
        ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t := by sorry
/-- At equality the three centers are pairwise at inner product `-1/2` and sum to zero. -/
theorem n3_squares_equality_centres {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 = 1) (ht4 : t ^ 2 = 1 / 4) (Q : Fin 3 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    dot (Q 0).c (Q 1).c = -1 / 2 ∧ dot (Q 0).c (Q 2).c = -1 / 2 ∧ dot (Q 1).c (Q 2).c = -1 / 2 ∧
      ∀ j, (Q 0).c j + (Q 1).c j + (Q 2).c j = 0 := by sorry
/-- At equality a frame axis of each square points along the tangent toward each neighbor. -/
theorem n3_squares_forced_axis {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (ht4 : t ^ 2 = 1 / 4) (Q : Fin 3 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t)
    (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 4, frameDir (Q i) k = fun α => -(axisToward (Q i) (Q j) α) := by sorry
end SquaresN3

namespace SquaresN2
open SquaresN3
def negVec (u : Vec3) : Vec3 := fun j => -u j
/-- At inradius cosine `0` the open square is the open hemisphere about the center. -/
theorem n2_hemisphere_interior (Q : RegSquare) :
    Q.interior 1 0 = {x | 0 < dot Q.c x} := by sorry
/-- `cos² R = 0` if and only if the inradius cosine vanishes. -/
theorem n2_cos_sq_zero_iff {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) :
    t ^ 2 / (1 + s ^ 2) = 0 ↔ t = 0 := by sorry
/-- Two open hemispheres are disjoint if and only if the centers are antipodal. -/
theorem n2_squares_antipodal (A B : RegSquare)
    (hdisj : ∀ x, x ∈ A.interior 1 0 → x ∉ B.interior 1 0) :
    B.c = negVec A.c := by sorry
/-- Opposite open hemispheres, with antipodal centers, pack at inradius cosine `0`. -/
theorem n2_squares_hemisphere_packing :
    ∃ A B : RegSquare,
      (∀ x, x ∈ A.interior 1 0 → x ∉ B.interior 1 0) ∧ B.c = negVec A.c := by sorry
end SquaresN2

namespace SquaresN6
open SquaresN3
/-- Three vectors forming an orthonormal basis of `ℝ³`. -/
def Orthonormal3 (u : Fin 3 → Vec3) : Prop :=
  ∀ k l, dot (u k) (u l) = if k = l then 1 else 0
/-- The sign `+1` or `-1` named by a boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1
/-- The open face of the cube in the frame `u` with center `ε uₖ`: `|uₘ · x| < ε uₖ · x` for both `m ≠ k`. -/
def cubeFace (u : Fin 3 → Vec3) (k : Fin 3) (ε : ℝ) : Set Vec3 :=
  {x | ∀ m, m ≠ k → |dot (u m) x| < ε * dot (u k) x}
/-- Every regular square in a 6-packing has `cos² R` at least `1/3`. -/
theorem n6_squares_bound {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (Q : Fin 6 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    1 / 2 ≤ t ^ 2 ∧ 1 / 3 ≤ t ^ 2 / (1 + s ^ 2) := by sorry
/-- The cube attains `cos² R = 1/3`. -/
theorem n6_squares_cube_exists :
    ∃ s t : ℝ, 0 < s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧ t ^ 2 / (1 + s ^ 2) = 1 / 3 ∧
      ∃ Q : Fin 6 → RegSquare,
        ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t := by sorry
/-- At equality the six squares are the open faces of a cube in some orthonormal frame. -/
theorem n6_squares_cube {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (heq : t ^ 2 / (1 + s ^ 2) = 1 / 3) (Q : Fin 6 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    ∃ u : Fin 3 → Vec3, Orthonormal3 u ∧ ∀ i, ∃ k : Fin 3, ∃ β : Bool,
      (Q i).c = (fun j => sgn β * u k j) ∧ (Q i).interior s t = cubeFace u k (sgn β) := by sorry
/-- Any two optimal 6-packings differ by an orthogonal map and a relabeling of the squares. -/
theorem n6_squares_unique {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (heq : t ^ 2 / (1 + s ^ 2) = 1 / 3) (Q Q' : Fin 6 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t)
    (hdisj' : ∀ i j, i ≠ j → ∀ x, x ∈ (Q' i).interior s t → x ∉ (Q' j).interior s t) :
    ∃ R : Vec3 → Vec3, (∀ x y, dot (R x) (R y) = dot x y) ∧
      ∃ σ : Equiv.Perm (Fin 6), ∀ i,
        (Q' (σ i)).c = R (Q i).c ∧ (Q' (σ i)).interior s t = R '' (Q i).interior s t := by sorry
end SquaresN6
/-- Edge cosine `-1/2` is angle cosine `-1` (the degenerate N = 2 hemisphere). -/
theorem n2_angle_cos_iff_edge (c : ℝ) (hc : c < 1) :
    angleCosToEdge c = -1 / 2 ↔ c = -1 := by sorry
/-- At angle cosine `-1`, `cos² R = 0`. -/
theorem n2_circum_sq_at_angle_pi :
    angleCosToCircumSq (-1) = 0 := by sorry

namespace SquaresN5
open SquaresN3 SquaresN6
/-- **Five squares.** Every packing of five congruent regular squares has `cos² R ≥ 1/3`, and the cube minus one face attains it. -/
theorem n5_squares_sharp :
    (∀ s t : ℝ, 0 < s → 0 ≤ t → s ^ 2 + t ^ 2 = 1 → ∀ Q : Fin 5 → RegSquare,
      (∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) →
      1 / 3 ≤ t ^ 2 / (1 + s ^ 2)) ∧
    ∃ s t : ℝ, 0 < s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧ t ^ 2 / (1 + s ^ 2) = 1 / 3 ∧
      ∃ Q : Fin 5 → RegSquare,
        ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t := by sorry
end SquaresN5
/-- `i : Fin 3` with the instance proof `p`. -/
local macro "fin3%" p:ident i:num : term =>
  `(@OfNat.ofNat (Fin 3) (nat_lit $i) (@Fin.instOfNat (n := 3) $p (nat_lit $i)))

/-! ### Triangles packing the real projective plane `RP² = S²/±`
An RP² triangle is one of its two lifts `T`; the other lift is `RP2.neg T`. A packing of RP² by `N`
triangles is a family whose `2N` lifts have pairwise disjoint interiors. -/

namespace RP2
open SphericalTriangle
/-! Auxiliary instance proofs under the library's auto-generated names (see the note in `NGonN3`). -/
theorem neg._proof_3 :
    @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
theorem VertexEdge._proof_1 :
    @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
theorem IsHybrid._proof_1 :
    @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
theorem rI._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (1 : Nat) (@Nat.instNeZeroSucc (0 : Nat))
lemma dot_neg_left (x y : Vec3) : dot (-x) y = -dot x y := by
  unfold dot; simp only [Pi.neg_apply]; ring
lemma dot_neg_right (x y : Vec3) : dot x (-y) = -dot x y := by
  unfold dot; simp only [Pi.neg_apply]; ring
lemma dot_neg_neg (x y : Vec3) : dot (-x) (-y) = dot x y := by
  rw [dot_neg_left, dot_neg_right, neg_neg]
lemma det3_neg_swap (a b c : Vec3) : det3 (-a) (-c) (-b) = det3 a b c := by
  unfold det3 dot cross; simp only [Pi.neg_apply]
  simp [Matrix.vecHead, Matrix.vecTail]; ring
theorem neg._proof_1 (T : SphericalTriangle) :
    ∀ k : Fin 3, dot ((![-T.v 0, -T.v 2, -T.v 1] : Fin 3 → Vec3) k) ((![-T.v 0, -T.v 2, -T.v 1] : Fin 3 → Vec3) k) = 1 := by
  intro k
  fin_cases k
  · simpa [dot_neg_neg] using T.unit_vertices 0
  · simpa [dot_neg_neg] using T.unit_vertices 2
  · simpa [dot_neg_neg] using T.unit_vertices 1
theorem neg._proof_2 (T : SphericalTriangle) :
    det3 ((![-T.v 0, -T.v 2, -T.v 1] : Fin 3 → Vec3) (0 : Fin 3)) ((![-T.v 0, -T.v 2, -T.v 1] : Fin 3 → Vec3) (1 : Fin 3))
      ((![-T.v 0, -T.v 2, -T.v 1] : Fin 3 → Vec3) (2 : Fin 3)) > 0 := by
  have := T.pos_oriented
  simpa [det3_neg_swap] using this
/-- The antipodal lift of a spherical triangle: vertices `![-T.v 0, -T.v 2, -T.v 1]`. -/
def neg (T : SphericalTriangle) : SphericalTriangle :=
  ⟨![-T.v (fin3% neg._proof_3 0), -T.v (fin3% neg._proof_3 2), -T.v (fin3% neg._proof_3 1)],
    neg._proof_1 T, neg._proof_2 T⟩
end RP2
/-- A packing of RP² by `N` congruent equilateral triangles with edge cosine `c`. -/
structure RP2Packing (N : ℕ) (c : ℝ) where
  triangles : Fin N → SphericalTriangle
  equilateral : ∀ i, (triangles i).IsEquilateralWithEdgeCos c
  disjoint : ∀ i j, i ≠ j → DisjointInteriors (triangles i) (triangles j)
  disjoint_neg : ∀ i j, i ≠ j → DisjointInteriors (triangles i) (RP2.neg (triangles j))

namespace RP2
open SphericalTriangle N8
/-- All three vertices of `T` lie in the closed quarter `{u ≥ 0, w ≥ 0}`. -/
def InQuarter (T : SphericalTriangle) (u w : Vec3) : Prop :=
  ∀ k, 0 ≤ dot u (T.v k) ∧ 0 ≤ dot w (T.v k)
/-- `p` is the vertex `T.v k`, and `q` lies on the closed opposite edge. -/
def VertexEdge (T : SphericalTriangle) (p q : Vec3) : Prop :=
  ∃ k : Fin 3, T.v k = p ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧
    q = a • T.v (k + fin3% VertexEdge._proof_1 1) + b • T.v (k + fin3% VertexEdge._proof_1 2)
/-- Type (A): vertex at `u`, `w` on the opposite edge; or type (B): vertex at `w`, `u` on the opposite edge. -/
def QuarterType (T : SphericalTriangle) (u w : Vec3) : Prop :=
  VertexEdge T u w ∨ VertexEdge T w u
/-- `S` and `T` share an RP² vertex: some vertex of `S` is `±` some vertex of `T`. -/
def SharesVertex (S T : SphericalTriangle) : Prop :=
  ∃ k l : Fin 3, S.v k = T.v l ∨ S.v k = -T.v l
/-- Fan: an RP² vertex common to all three triangles. -/
def IsFan {c : ℝ} (P : RP2Packing 3 c) : Prop :=
  ∃ p : Vec3, ∀ i, ∃ k, (P.triangles i).v k = p ∨ (P.triangles i).v k = -p
/-- Hybrid: exactly one of the three pairs shares an RP² vertex. -/
-- Readable bodies: as in the library, with `P.triangles 0`, `1`, `2`.
def IsHybrid {c : ℝ} (P : RP2Packing 3 c) : Prop :=
  (SharesVertex (P.triangles (fin3% IsHybrid._proof_1 0)) (P.triangles (fin3% IsHybrid._proof_1 1)) ∧ ¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 0)) (P.triangles (fin3% IsHybrid._proof_1 2)) ∧
      ¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 1)) (P.triangles (fin3% IsHybrid._proof_1 2))) ∨
    (¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 0)) (P.triangles (fin3% IsHybrid._proof_1 1)) ∧ SharesVertex (P.triangles (fin3% IsHybrid._proof_1 0)) (P.triangles (fin3% IsHybrid._proof_1 2)) ∧
      ¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 1)) (P.triangles (fin3% IsHybrid._proof_1 2))) ∨
    (¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 0)) (P.triangles (fin3% IsHybrid._proof_1 1)) ∧ ¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 0)) (P.triangles (fin3% IsHybrid._proof_1 2)) ∧
      SharesVertex (P.triangles (fin3% IsHybrid._proof_1 1)) (P.triangles (fin3% IsHybrid._proof_1 2)))
/-- Pinwheel: no pair shares an RP² vertex. -/
def IsPinwheel {c : ℝ} (P : RP2Packing 3 c) : Prop :=
  ¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 0)) (P.triangles (fin3% IsHybrid._proof_1 1)) ∧ ¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 0)) (P.triangles (fin3% IsHybrid._proof_1 2)) ∧
    ¬SharesVertex (P.triangles (fin3% IsHybrid._proof_1 1)) (P.triangles (fin3% IsHybrid._proof_1 2))
noncomputable section
/-- The golden ratio. -/
def gφ : ℝ := Real.goldenRatio
/-- Edge cosine of the icosahedron, `gφ / (gφ + 2)` (equal to `1/√5`). -/
def cIco : ℝ :=
  gφ / (gφ + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast rI._proof_1)))
end
/-- **RP², N = 1.** Every edge cosine in `(-1/2, 1)` is attained, and none at or below `-1/2`. -/
theorem rp2_n1 :
    (∀ c : ℝ, ∀ _ : RP2Packing 1 c, -1 / 2 < c) ∧
    (∀ c : ℝ, -1 / 2 < c → c < 1 → Nonempty (RP2Packing 1 c)) := by sorry
/-- **RP², N = 1, degenerate maximum.** A hemisphere and its antipode have disjoint interiors and cover every point off the boundary circle. -/
theorem rp2_n1_degenerate (H : HemiTriangle) :
    Disjoint H.openInterior {x | -x ∈ H.openInterior} ∧
    ∀ x : Vec3, dot x x = 1 → dot H.pole x ≠ 0 →
      x ∈ H.openInterior ∨ -x ∈ H.openInterior := by sorry
/-- **RP², N = 2 sharp bound**: `θ ≤ 90°`, attained. -/
theorem rp2_n2_sharp_bound :
    (∀ c : ℝ, ∀ _ : RP2Packing 2 c, 0 ≤ c) ∧ Nonempty (RP2Packing 2 0) := by sorry
/-- **RP², N ≥ 2**: every RP² packing with at least two triangles has `θ ≤ 90°`. -/
theorem rp2_cos_nonneg_of_two_le {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (P : RP2Packing N c) : 0 ≤ c := by
  sorry
/-- **RP², N = 2 classification at `θ = 90°`.** -/
theorem rp2_n2_classification (P : RP2Packing 2 0) :
    ∃ u w : Vec3, dot u u = 1 ∧ dot w w = 1 ∧ dot u w = 0 ∧
      InQuarter (P.triangles 0) u w ∧ InQuarter (neg (P.triangles 1)) u (-w) ∧
      QuarterType (P.triangles 0) u w ∧ QuarterType (neg (P.triangles 1)) u (-w) := by sorry
/-- **RP², N = 3 sharp bound**: `θ ≤ 90°`, attained. -/
theorem rp2_n3_sharp_bound :
    (∀ c : ℝ, ∀ _ : RP2Packing 3 c, 0 ≤ c) ∧ Nonempty (RP2Packing 3 0) := by sorry
/-- **RP², N = 3 classification**: every maximal packing is a fan, a hybrid, or a pinwheel. -/
theorem rp2_n3_classification (P : RP2Packing 3 0) : IsFan P ∨ IsHybrid P ∨ IsPinwheel P := by
  sorry
/-- The three types are mutually exclusive. -/
theorem rp2_n3_types_exclusive (P : RP2Packing 3 0) :
    (IsFan P → ¬IsHybrid P ∧ ¬IsPinwheel P) ∧ (IsHybrid P → ¬IsPinwheel P) := by sorry
/-- All three types occur. -/
theorem rp2_n3_types_exist :
    (∃ P : RP2Packing 3 0, IsFan P) ∧ (∃ P : RP2Packing 3 0, IsHybrid P) ∧
      (∃ P : RP2Packing 3 0, IsPinwheel P) := by sorry
/-- **RP², N = 4 sharp bound**: `θ ≤ 90°`, attained. -/
theorem rp2_n4_sharp_bound :
    (∀ c : ℝ, ∀ _ : RP2Packing 4 c, 0 ≤ c) ∧ Nonempty (RP2Packing 4 0) := by sorry
/-- **RP², N = 4 uniqueness**: in some orthonormal frame each triangle is a coordinate octant. -/
theorem rp2_n4_octahedron (P : RP2Packing 4 0) :
    ∃ F : ONBFrame, ∀ i : Fin 4, ∃ b0 b1 b2 : Bool,
      HasVertices (P.triangles i)
        (preimage F (octV b0 b1 b2 0))
        (preimage F (octV b0 b1 b2 1))
        (preimage F (octV b0 b1 b2 2)) := by sorry
/-- **RP², N = 10 sharp bound**: edge cosine `≥ 1/√5` (`θ ≤ 72°`), attained by half of the icosahedron. -/
theorem rp2_n10_sharp_bound :
    (∀ c : ℝ, ∀ _ : RP2Packing 10 c, 1 / Real.sqrt 5 ≤ c) ∧
      Nonempty (RP2Packing 10 (1 / Real.sqrt 5)) := by sorry
end RP2

/-! ### Nineteen triangles: the icosahedron minus a face is not maximal -/

namespace N19
open SphericalTriangle
/-- **N = 19.** Nineteen congruent equilateral triangles with disjoint interiors and edge cosine below `1/√5` (angle above 72°). -/
theorem n19_exists :
    ∃ (c : ℝ) (T : Fin 19 → SphericalTriangle), c < RP2.cIco ∧
      (∀ i, (T i).IsEquilateralWithEdgeCos c) ∧ ∀ i j, i ≠ j → DisjointInteriors (T i) (T j) := by
  sorry
end N19

namespace N19Local
open SphericalTriangle
noncomputable section
/-- The golden ratio. -/
def gp : ℝ := Real.goldenRatio
/-- Unnormalized icosahedron vertices. -/
def icoVert : Fin 12 → Vec3 := ![![0, 1, gp], ![0, -1, gp], ![0, 1, -gp], ![0, -1, -gp], ![1, gp, 0], ![-1, gp, 0], ![1, -gp, 0], ![-1, -gp, 0], ![gp, 0, 1], ![-gp, 0, 1], ![gp, 0, -1], ![-gp, 0, -1]]
theorem icoUnit._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (1 : Nat) (@Nat.instNeZeroSucc (0 : Nat))
/-- Unit icosahedron vertices: `(√(gp + 2))⁻¹ • icoVert a`. -/
def icoUnit (a : Fin 12) : Vec3 :=
  (Real.sqrt (gp + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast icoUnit._proof_1))))⁻¹ • icoVert a
end
/-- The 19 faces of the icosahedron other than `![3, 7, 11]`. -/
def face19 : Fin 19 → Fin 3 → Fin 12 := ![![0, 1, 8], ![0, 9, 1], ![0, 4, 5], ![0, 8, 4], ![0, 5, 9], ![1, 7, 6], ![1, 6, 8], ![1, 9, 7], ![2, 10, 3], ![2, 3, 11], ![2, 5, 4], ![2, 4, 10], ![2, 11, 5], ![3, 6, 7], ![3, 10, 6], ![4, 8, 10], ![5, 11, 9], ![6, 10, 8], ![7, 9, 11]]
/-- **The icosahedron minus a face is not locally maximal.** For every `ε > 0` there is a better packing (edge cosine below `1/√5`) with every vertex coordinate within `ε` of the icosahedron minus a face. -/
theorem ico19_not_locally_optimal (ε : ℝ) (hε : 0 < ε) :
    ∃ (c : ℝ) (T : Fin 19 → SphericalTriangle), c < 1 / Real.sqrt 5 ∧
      (∀ i, (T i).IsEquilateralWithEdgeCos c) ∧
      (∀ i j, i ≠ j → DisjointInteriors (T i) (T j)) ∧
      ∀ i k m, |(T i).v k m - icoUnit (face19 i k) m| < ε := by sorry
end N19Local

namespace N19Opt
open Real
open SphericalTriangle
noncomputable section
/-- Edge cosine of the explicit packing of `N19Opt.Feasible`. -/
def cFeas : ℝ := 116786553478667440805644624741411372747268971643207001691362126000000000000000000000 / 261731092781706387695154940854749776173997647751628054318391231447083630670567637921
/-- **The explicit N = 19 packing beats the icosahedron minus a face**: edge cosine `cFeas < 1/√5` and vertex angle above `72°`. -/
theorem n19opt_beats_ico :
    (∃ T : Fin 19 → SphericalTriangle,
      (∀ i, (T i).IsEquilateralWithEdgeCos cFeas) ∧ ∀ i j, i ≠ j → DisjointInteriors (T i) (T j)) ∧
    cFeas < 1 / Real.sqrt 5 ∧ 2 * π / 5 < Real.arccos (cFeas / (1 + cFeas)) := by
  sorry
end
end N19Opt
end SphereTriangles

namespace NGonN3
/-- A point of Euclidean 3-space. -/
abbrev Vec3 := Fin 3 → ℝ

/-! Auxiliary instance proofs under the library's auto-generated names. This one file restates
definitions from several library modules, and each module has its own `_proof_N` lemmas, so the
numerals below that need them are written as explicit terms (`-- Readable body:` gives the source). -/
theorem dot._proof_1 :
    @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
theorem theta._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (1 : Nat) (@Nat.instNeZeroSucc (0 : Nat))
/-- `i : Fin 3` with the instance proof `dot._proof_1`. -/
local macro "fin3%" i:num : term =>
  `(@OfNat.ofNat (Fin 3) (nat_lit $i) (@Fin.instOfNat (n := 3) dot._proof_1 (nat_lit $i)))
/-- Standard Euclidean dot product on ℝ³. -/
-- Readable body: `u 0 * v 0 + u 1 * v 1 + u 2 * v 2`
def dot (u v : Vec3) : ℝ :=
  u (fin3% 0) * v (fin3% 0) + u (fin3% 1) * v (fin3% 1) + u (fin3% 2) * v (fin3% 2)
/-- Standard cross product `u × v`. -/
-- Readable body: `![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]`
def cross (u v : Vec3) : Vec3 :=
  ![u (fin3% 1) * v (fin3% 2) - u (fin3% 2) * v (fin3% 1), u (fin3% 2) * v (fin3% 0) - u (fin3% 0) * v (fin3% 2),
    u (fin3% 0) * v (fin3% 1) - u (fin3% 1) * v (fin3% 0)]
/-- Scalar triple product `det(u, v, w) = ⟨u × v, w⟩`. -/
def det3 (u v w : Vec3) : ℝ := dot (cross u v) w
/-- The unit sphere `S² ⊂ ℝ³`. -/
def UnitSphere : Set Vec3 := {x | dot x x = 1}
/-- The vector `x a + y b + z c`. -/
def comb (x y z : ℝ) (a b c : Vec3) : Vec3 := fun i => x * a i + y * b i + z * c i
/-- An orthonormal, positively oriented frame `(a, b, c)` of ℝ³. -/
structure Frame where
  a : Vec3
  b : Vec3
  c : Vec3
  aa : dot a a = 1
  bb : dot b b = 1
  cc : dot c c = 1
  ab : dot a b = 0
  bc : dot b c = 0
  ac : dot a c = 0
  pos : det3 a b c = 1

noncomputable section
open Real
/-- The rotation `x ↦ x₀ a + x₁ b + x₂ c` given by the frame `G = (a, b, c)`. -/
-- Readable body: `comb (x 0) (x 1) (x 2) G.a G.b G.c`
def Frame.act (G : Frame) (x : Vec3) : Vec3 := comb (x (fin3% 0)) (x (fin3% 1)) (x (fin3% 2)) G.a G.b G.c
/-- The angle `θ_k = 2πk/n` of vertex `k`. -/
-- Readable body: `2 * π * k / n`
def theta (n : ℕ) (k : ℤ) : ℝ :=
  (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast theta._proof_1)) * π * k / n
/-- The vertex `k` of the standard regular `n`-gon (center the north pole `e_z`). -/
def stdVertex (n : ℕ) (R : ℝ) (k : ℤ) : Vec3 :=
  ![sin R * cos (theta n k), sin R * sin (theta n k), cos R]
/-- A regular spherical `n`-gon of circumradius `R`, given by its frame `(a, b, c)`. -/
structure RegularNGon (n : ℕ) (R : ℝ) where
  frame : Frame
/-- The center `c`. -/
def RegularNGon.center {n : ℕ} {R : ℝ} (P : RegularNGon n R) : Vec3 := P.frame.c
/-- The vertex `v_k = cos R · c + sin R · (cos θ_k · a + sin θ_k · b)`. -/
def RegularNGon.vertex {n : ℕ} {R : ℝ} (P : RegularNGon n R) (k : ℤ) : Vec3 :=
  P.frame.act (stdVertex n R k)
/-- The raw inward normal `N_k = v_k × v_{k+1}` of edge `k`. -/
def RegularNGon.normal {n : ℕ} {R : ℝ} (P : RegularNGon n R) (k : ℤ) : Vec3 :=
  cross (P.vertex k) (P.vertex (k + 1))
/-- The open spherical `n`-gon (its interior on `S²`). -/
def RegularNGon.openInterior {n : ℕ} {R : ℝ} (P : RegularNGon n R) : Set Vec3 :=
  {x | x ∈ UnitSphere ∧ ∀ k, 0 < dot (P.normal k) x}
/-- Two `n`-gons have disjoint interiors. -/
def DisjointInteriors {n : ℕ} {R : ℝ} (P Q : RegularNGon n R) : Prop :=
  Disjoint P.openInterior Q.openInterior
/-- A packing of three congruent regular spherical `n`-gons of circumradius `R`: their open interiors are pairwise disjoint. -/
structure ThreeNGonPacking (n : ℕ) (R : ℝ) where
  poly : Fin 3 → RegularNGon n R
  disjoint : ∀ i j, i ≠ j → DisjointInteriors (poly i) (poly j)
/-- `Q` is the image of `P` under the rotation `G`, after relabeling the `n`-gons by `σ` and cyclically relabeling the vertices of `n`-gon `i` by `s i`. -/
def ThreeNGonPacking.IsImage {n : ℕ} {R : ℝ} (Q P : ThreeNGonPacking n R) (G : Frame)
    (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) : Prop :=
  ∀ i k, (Q.poly i).vertex (k + s i) = G.act ((P.poly (σ i)).vertex k)
/-- `Q` is congruent to `P`: the image of `P` under a rotation in `SO(3)`, up to relabeling the three `n`-gons and cyclically relabeling vertices. -/
def ThreeNGonPacking.Congruent {n : ℕ} {R : ℝ} (Q P : ThreeNGonPacking n R) : Prop :=
  ∃ (G : Frame) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ), Q.IsImage P G σ s
/-- The optimal circumradius `R*(n) = arctan(√(1 - 2 cos(2π⌊n/2⌋/n)) / cos(π/n))`, written out (`⌊n/2⌋` is natural-number division). -/
local notation "Rstar(" n ")" =>
  Real.arctan (√(1 - 2 * Real.cos (2 * Real.pi * ((n / 2 : ℕ) : ℝ) / (n : ℝ))) /
    Real.cos (Real.pi / (n : ℝ)))
/-- **Bound.** Three congruent regular spherical `n`-gons (`n ≥ 3`) of circumradius `R ∈ (0, π/2)` with pairwise disjoint interiors have `R ≤ R*(n)`. -/
theorem ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : ThreeNGonPacking n R) : R ≤ Rstar(n) := by sorry
/-- **Attainment.** A packing of circumradius `R*(n)` exists. -/
theorem ngon_attained {n : ℕ} (hn : 3 ≤ n) : Nonempty (ThreeNGonPacking n Rstar(n)) := by
  sorry
/-- **Even `n`: uniqueness.** Any two optimal packings are congruent. -/
theorem ngon_even_unique {n : ℕ} (hn : 3 ≤ n) (he : Even n)
    (P Q : ThreeNGonPacking n Rstar(n)) : P.Congruent Q := by sorry
/-- **Odd `n`: exactly two classes.** There are two optimal packings that are not congruent, and every optimal packing is congruent to one of them. -/
theorem ngon_odd_two_classes {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    ∃ A B : ThreeNGonPacking n Rstar(n), ¬ A.Congruent B ∧
      ∀ P : ThreeNGonPacking n Rstar(n), P.Congruent A ∨ P.Congruent B := by sorry
/-- **Pentagons.** `R*(5) = arctan 2`. -/
theorem ngon_Rstar_five : Rstar(5) = Real.arctan 2 := by sorry

/-! ### Packings of `N = 2, 4, 5, 6` congruent regular `n`-gons -/
/-- A packing of `N` congruent regular spherical `n`-gons of circumradius `R`: their open interiors are pairwise disjoint. -/
structure NGonPacking (n N : ℕ) (R : ℝ) where
  poly : Fin N → RegularNGon n R
  disjoint : ∀ i j, i ≠ j → DisjointInteriors (poly i) (poly j)
/-- `Q` is the image of `P` under the rotation `G`, after relabeling the `n`-gons by `σ` and cyclically relabeling the vertices of `n`-gon `i` by `s i`. -/
def NGonPacking.IsImage {n : ℕ} {R : ℝ} {N : ℕ} (Q P : NGonPacking n N R) (G : Frame)
    (σ : Equiv.Perm (Fin N)) (s : Fin N → ℤ) : Prop :=
  ∀ i k, (Q.poly i).vertex (k + s i) = G.act ((P.poly (σ i)).vertex k)
/-- `Q` is congruent to `P`: the image of `P` under a rotation in `SO(3)`, up to relabeling the `n`-gons and cyclically relabeling vertices. -/
def NGonPacking.Congruent {n : ℕ} {R : ℝ} {N : ℕ} (Q P : NGonPacking n N R) : Prop :=
  ∃ (G : Frame) (σ : Equiv.Perm (Fin N)) (s : Fin N → ℤ), Q.IsImage P G σ s
/-- **Two `n`-gons: hemisphere.** At circumradius `π/2` the open `n`-gon is the open hemisphere about its center. -/
theorem two_ngon_hemisphere {n : ℕ} (hn : 3 ≤ n) (P : RegularNGon n (π / 2)) :
    P.openInterior = {x | x ∈ UnitSphere ∧ 0 < dot P.center x} := by sorry
/-- **Two `n`-gons: antipodal.** Two `n`-gons of circumradius `π/2` with disjoint interiors have antipodal centers. -/
theorem two_ngon_antipodal {n : ℕ} (hn : 3 ≤ n) {P Q : RegularNGon n (π / 2)}
    (h : DisjointInteriors P Q) : Q.center = -P.center := by sorry
/-- **Two `n`-gons: attainment.** -/
theorem two_ngon_attained {n : ℕ} (hn : 3 ≤ n) : Nonempty (NGonPacking n 2 (π / 2)) := by sorry
/-- **Four `n`-gons: bound** (every `n ≥ 3`). -/
theorem four_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 4 R) : R ≤ Real.arctan (√2 / Real.cos (π / n)) := by sorry
/-- **Four `n`-gons, `3 ∣ n`: attainment** (the faces of the regular tetrahedron). -/
theorem four_ngon_attained {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    Nonempty (NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) := by sorry
/-- **Four `n`-gons: optimal centers.** At the bound the centers form a regular tetrahedron. -/
theorem four_ngon_optimal_centers {n : ℕ} (hn : 3 ≤ n)
    (pk : NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) :
    ∀ i j, i ≠ j → dot (pk.poly i).center (pk.poly j).center = -1 / 3 := by sorry
/-- **Four `n`-gons, `3 ∣ n`: uniqueness.** Any two optimal packings are congruent. -/
theorem four_ngon_unique {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (P Q : NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) : P.Congruent Q := by sorry
/-- **Five `n`-gons: bound** (every `n ≥ 3`). -/
theorem five_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 5 R) : R ≤ Real.arctan (1 / Real.cos (π / n)) := by sorry
/-- **Five `n`-gons, `4 ∣ n`: attainment** (five faces of the cube). -/
theorem five_ngon_attained {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    Nonempty (NGonPacking n 5 (Real.arctan (1 / Real.cos (π / n)))) := by sorry
/-- **Six `n`-gons: bound** (every `n ≥ 3`). -/
theorem six_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 6 R) : R ≤ Real.arctan (1 / Real.cos (π / n)) := by sorry
/-- **Six `n`-gons, `4 ∣ n`: attainment** (the faces of the cube). -/
theorem six_ngon_attained {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    Nonempty (NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) := by sorry
/-- **Six `n`-gons: optimal centers.** At the bound the centers are `±` an orthonormal frame. -/
theorem six_ngon_optimal_centers {n : ℕ} (hn : 3 ≤ n)
    (pk : NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) :
    ∀ i j, i ≠ j → dot (pk.poly i).center (pk.poly j).center = 0 ∨
      dot (pk.poly i).center (pk.poly j).center = -1 := by sorry
/-- **Six `n`-gons, `4 ∣ n`: uniqueness.** Any two optimal packings are congruent. -/
theorem six_ngon_unique {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n)
    (P Q : NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) : P.Congruent Q := by sorry

/-! ### Polygons of different sizes -/
/-- A packing of `N` regular spherical `n`-gons of possibly different sizes: `n`-gon `i` has circumradius `radius i`, and the open interiors are pairwise disjoint. -/
structure MixedNGonPacking (n N : ℕ) where
  radius : Fin N → ℝ
  poly : ∀ i, RegularNGon n (radius i)
  disjoint : ∀ i j, i ≠ j → Disjoint (poly i).openInterior (poly j).openInterior
/-- **Congruent = mixed.** The circumradii `R ∈ (0, π/2)` of packings of `N` congruent regular `n`-gons are exactly the smallest circumradii of packings of `N` regular `n`-gons of arbitrary sizes in `(0, π/2)`. So maximizing the common circumradius and maximizing the smallest circumradius are the same problem. -/
theorem congruent_radii_eq_mixed_min_radii {n : ℕ} (hn : 3 ≤ n) {N : ℕ} (hN : 0 < N) :
    {R : ℝ | 0 < R ∧ R < π / 2 ∧ Nonempty (NGonPacking n N R)} =
      {r : ℝ | ∃ m : MixedNGonPacking n N, (∀ i, 0 < m.radius i ∧ m.radius i < π / 2) ∧
        (∀ i, r ≤ m.radius i) ∧ ∃ i, m.radius i = r} := by sorry
/-- **Bounds transfer.** A bound on the circumradius of congruent packings is the same as a bound on the smallest circumradius of mixed packings. -/
theorem mixed_bound_iff {n : ℕ} (hn : 3 ≤ n) {N : ℕ} (hN : 0 < N) (B : ℝ) :
    (∀ R : ℝ, 0 < R → R < π / 2 → NGonPacking n N R → R ≤ B) ↔
      (∀ m : MixedNGonPacking n N, (∀ i, 0 < m.radius i ∧ m.radius i < π / 2) →
        ∃ i, m.radius i ≤ B) := by sorry
/-- **Four `n`-gons of different sizes.** The smallest circumradius is at most `arctan(√2 / cos(π/n))`. -/
theorem mixed_four_ngon_bound {n : ℕ} (hn : 3 ≤ n) (m : MixedNGonPacking n 4)
    (hm : ∀ i, 0 < m.radius i ∧ m.radius i < π / 2) :
    ∃ i, m.radius i ≤ Real.arctan (√2 / Real.cos (π / n)) := by sorry
/-- **Five `n`-gons of different sizes.** The smallest circumradius is at most `arctan(1 / cos(π/n))`. -/
theorem mixed_five_ngon_bound {n : ℕ} (hn : 3 ≤ n) (m : MixedNGonPacking n 5)
    (hm : ∀ i, 0 < m.radius i ∧ m.radius i < π / 2) :
    ∃ i, m.radius i ≤ Real.arctan (1 / Real.cos (π / n)) := by sorry
/-- **Six `n`-gons of different sizes.** The smallest circumradius is at most `arctan(1 / cos(π/n))`. -/
theorem mixed_six_ngon_bound {n : ℕ} (hn : 3 ≤ n) (m : MixedNGonPacking n 6)
    (hm : ∀ i, 0 < m.radius i ∧ m.radius i < π / 2) :
    ∃ i, m.radius i ≤ Real.arctan (1 / Real.cos (π / n)) := by sorry
/-- **Four `n`-gons of different sizes, equality.** If every circumradius is at least the bound (and below `π/2`), the centers form a regular tetrahedron. -/
theorem mixed_four_ngon_centers {n : ℕ} (hn : 3 ≤ n) (m : MixedNGonPacking n 4)
    (hge : ∀ i, Real.arctan (√2 / Real.cos (π / n)) ≤ m.radius i)
    (hlt : ∀ i, m.radius i < π / 2) :
    ∀ i j, i ≠ j → dot (m.poly i).center (m.poly j).center = -1 / 3 := by sorry
/-- **Six `n`-gons of different sizes, equality.** If every circumradius is at least the bound (and below `π/2`), the centers are `±` an orthonormal frame. -/
theorem mixed_six_ngon_centers {n : ℕ} (hn : 3 ≤ n) (m : MixedNGonPacking n 6)
    (hge : ∀ i, Real.arctan (1 / Real.cos (π / n)) ≤ m.radius i)
    (hlt : ∀ i, m.radius i < π / 2) :
    ∀ i j, i ≠ j → dot (m.poly i).center (m.poly j).center = 0 ∨
      dot (m.poly i).center (m.poly j).center = -1 := by sorry
end
end NGonN3
