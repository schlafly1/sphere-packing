/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Complete formalization of the sharp N = 3 equilateral spherical triangle packing theorem:
  1. Exact algebraic construction in ℚ(√3) of BOTH non-isometric global maximum classes at
     θ*(3) = 120° = arccos(-1/2) (edge cosine cos a* = -1/3):
       - Global Maximum Class I  (`n3TetrahedralPacking`, (F₀⁺, F₁⁺, F₂⁺), 3 faces of the
         regular tetrahedron sharing vertex V₀, C_{3v} symmetry);
       - Global Maximum Class II (`n3FlippedLunePacking`, (F₀⁺, F₁⁺, F₂⁻), 2 northern
         tetrahedral faces + 1 antipodal southern face in the third 120° lune, C_s symmetry).
  2. Complete division-free polynomial proof of the Dual-Cone Inequality and the Three-Triangle
     Lune Bound:
       - `cramer3_vec`: exact vector Cramer identity `det(v₀, v₁, v₂) n_i = ∑_k ⟨n, v_k⟩ e_k i`;
       - `lagrange_dot_cross`: Lagrange's identity `⟨a × b, c × d⟩ = ⟨a, c⟩⟨b, d⟩ - ⟨a, d⟩⟨b, c⟩`;
       - `equilateral_dual_cone_inner_identity`: exact expansion of `det(T)² ⟨n₁, n₂⟩` in terms of
         vertex inner products `⟨n_i, v_k⟩`;
       - `equilateral_dual_cone_inequality`: for any equilateral triangle `T` with edge cosine
         `c ∈ (-1/2, 0]` and any unit vectors `n₁, n₂ ∈ T* = {n : ∀ k, ⟨n, v_k⟩ ≥ 0}`,
         `(1 + c) ⟨n₁, n₂⟩ ≥ -c`;
       - `n3_lune_edge_cos_ge_neg_one_third`:
         for any 3 triangles with edge cosine `c ∈ (-1/2, 0]` separated cyclically by unit
         normals `u₀₁, u₁₂, u₂₀ ∈ S²`, summing the Dual-Cone Inequality over the 3 triangles yields
         `0 ≤ (1 + c) ‖u₀₁ + u₁₂ + u₂₀‖² ≤ 3(1 + 3c)`, proving `c ≥ -1/3` (`cos θ ≥ -1/2`, `θ ≤ 120°`).
-/

module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic
public import SphereTriangles.OptimalConfig
public meta import SphereTriangles.OptimalConfig
public import SphereTriangles.TrianglesN2
public meta import SphereTriangles.TrianglesN2

@[expose] public section

namespace SphereTriangles

noncomputable section

/-- Optimal interior angle cosine `cos(θ*(3)) = -1/2` (`θ*(3) = 120° = 2π/3`)
    and optimal spherical edge cosine `cos(a*(3)) = cos(θ*) / (1 - cos(θ*)) = -1/3`. -/
def n3OptimalCosTheta : ℝ := -(1 : ℝ) / (Nat.cast 2 : ℝ)
def n3OptimalCosEdge  : ℝ := -(1 : ℝ) / (Nat.cast 3 : ℝ)

/-! ### Part 1: Exact ℚ(√3) Construction of Global Maximum Class I and Class II at `cos(a*) = -1/3` -/

/-- The 4 unit vertices of the regular tetrahedron inscribed in `S²`, over `ℚ(√3)`:
    `V₀ = (√3/3)(1, 1, 1)`, `V₁ = (√3/3)(1, -1, -1)`,
    `V₂ = (√3/3)(-1, 1, -1)`, `V₃ = (√3/3)(-1, -1, 1)`. -/
def v_Tet0 : Vec3 := ![ sq3 / 3,  sq3 / 3,  sq3 / 3]
def v_Tet1 : Vec3 := ![ sq3 / 3, -sq3 / 3, -sq3 / 3]
def v_Tet2 : Vec3 := ![-sq3 / 3,  sq3 / 3, -sq3 / 3]
def v_Tet3 : Vec3 := ![-sq3 / 3, -sq3 / 3,  sq3 / 3]

/-- The 3 unit vertices of the antipodal southern face `F₂⁻ = (W₀, W₁, W₂)` inside the third
    120° spherical lune `W₂`:
    `W₀ = -V₀ = (-√3/3, -√3/3, -√3/3)`,
    `W₁ = V₁ + (2/3)V₀ = (5√3/9, -√3/9, -√3/9)`,
    `W₂ = V₃ + (2/3)V₀ = (-√3/9, -√3/9, 5√3/9)`. -/
def v_W0 : Vec3 := ![-sq3 / 3, -sq3 / 3, -sq3 / 3]
def v_W1 : Vec3 := ![ 5 * sq3 / 9, -sq3 / 9, -sq3 / 9]
def v_W2 : Vec3 := ![-sq3 / 9, -sq3 / 9,  5 * sq3 / 9]

/-- Vertex maps for `F₀⁺ = (V₀, V₁, V₂)`, `F₁⁺ = (V₀, V₂, V₃)`, `F₂⁺ = (V₀, V₃, V₁)`,
    and `F₂⁻ = (W₀, W₁, W₂)`. -/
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

theorem sq3_cubed : sq3 ^ 3 = 3 * sq3 := by
  calc sq3 ^ 3 = sq3 ^ 2 * sq3 := by ring
  _ = 3 * sq3 := by rw [sq3_sq]

def F0_plus : SphericalTriangle where
  v := v_F0_plus
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_F0_plus v_Tet0 v_Tet1 v_Tet2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (1 / 3) * sq3_sq
    }
  pos_oriented := by
    have h : det3 (v_F0_plus 0) (v_F0_plus 1) (v_F0_plus 2) = 4 * sq3 / 9 := by
      unfold v_F0_plus v_Tet0 v_Tet1 v_Tet2 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (4 / 27) * sq3_cubed
    rw [h]
    linarith [sq3_pos]

def F1_plus : SphericalTriangle where
  v := v_F1_plus
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_F1_plus v_Tet0 v_Tet2 v_Tet3 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (1 / 3) * sq3_sq
    }
  pos_oriented := by
    have h : det3 (v_F1_plus 0) (v_F1_plus 1) (v_F1_plus 2) = 4 * sq3 / 9 := by
      unfold v_F1_plus v_Tet0 v_Tet2 v_Tet3 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (4 / 27) * sq3_cubed
    rw [h]
    linarith [sq3_pos]

def F2_plus : SphericalTriangle where
  v := v_F2_plus
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_F2_plus v_Tet0 v_Tet3 v_Tet1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (1 / 3) * sq3_sq
    }
  pos_oriented := by
    have h : det3 (v_F2_plus 0) (v_F2_plus 1) (v_F2_plus 2) = 4 * sq3 / 9 := by
      unfold v_F2_plus v_Tet0 v_Tet3 v_Tet1 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (4 / 27) * sq3_cubed
    rw [h]
    linarith [sq3_pos]

def F2_minus : SphericalTriangle where
  v := v_F2_minus
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_F2_minus v_W0 v_W1 v_W2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (1 / 3) * sq3_sq
    }
  pos_oriented := by
    have h : det3 (v_F2_minus 0) (v_F2_minus 1) (v_F2_minus 2) = 4 * sq3 / 9 := by
      unfold v_F2_minus v_W0 v_W1 v_W2 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (4 / 27) * sq3_cubed
    rw [h]
    linarith [sq3_pos]

theorem F0_plus_equilateral : F0_plus.IsEquilateralWithEdgeCos n3OptimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos F0_plus v_F0_plus v_Tet0 v_Tet1 v_Tet2 n3OptimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq⟩

theorem F1_plus_equilateral : F1_plus.IsEquilateralWithEdgeCos n3OptimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos F1_plus v_F1_plus v_Tet0 v_Tet2 v_Tet3 n3OptimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq⟩

theorem F2_plus_equilateral : F2_plus.IsEquilateralWithEdgeCos n3OptimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos F2_plus v_F2_plus v_Tet0 v_Tet3 v_Tet1 n3OptimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq⟩

theorem F2_minus_equilateral : F2_minus.IsEquilateralWithEdgeCos n3OptimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos F2_minus v_F2_minus v_W0 v_W1 v_W2 n3OptimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq⟩

theorem disjoint_F0p_F1p : DisjointInteriors F0_plus F1_plus := by
  apply disjoint_of_edge_separates F0_plus F1_plus 1
  intro j
  fin_cases j
  · change dot (F0_plus.edgeNormal 1) (F1_plus.v 0) ≤ 0
    have h : dot (F0_plus.edgeNormal 1) (F1_plus.v 0) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F1_plus v_F0_plus v_F1_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F0_plus.edgeNormal 1) (F1_plus.v 1) ≤ 0
    have h : dot (F0_plus.edgeNormal 1) (F1_plus.v 1) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F1_plus v_F0_plus v_F1_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F0_plus.edgeNormal 1) (F1_plus.v 2) ≤ 0
    have h : dot (F0_plus.edgeNormal 1) (F1_plus.v 2) = -4 * sq3 / 9 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F1_plus v_F0_plus v_F1_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-4 / 27) * sq3_cubed
    linarith [sq3_pos]

theorem disjoint_F1p_F2p : DisjointInteriors F1_plus F2_plus := by
  apply disjoint_of_edge_separates F1_plus F2_plus 1
  intro j
  fin_cases j
  · change dot (F1_plus.edgeNormal 1) (F2_plus.v 0) ≤ 0
    have h : dot (F1_plus.edgeNormal 1) (F2_plus.v 0) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F2_plus v_F1_plus v_F2_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F1_plus.edgeNormal 1) (F2_plus.v 1) ≤ 0
    have h : dot (F1_plus.edgeNormal 1) (F2_plus.v 1) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F2_plus v_F1_plus v_F2_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F1_plus.edgeNormal 1) (F2_plus.v 2) ≤ 0
    have h : dot (F1_plus.edgeNormal 1) (F2_plus.v 2) = -4 * sq3 / 9 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F2_plus v_F1_plus v_F2_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-4 / 27) * sq3_cubed
    linarith [sq3_pos]

theorem disjoint_F2p_F0p : DisjointInteriors F2_plus F0_plus := by
  apply disjoint_of_edge_separates F2_plus F0_plus 1
  intro j
  fin_cases j
  · change dot (F2_plus.edgeNormal 1) (F0_plus.v 0) ≤ 0
    have h : dot (F2_plus.edgeNormal 1) (F0_plus.v 0) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F2_plus F0_plus v_F2_plus v_F0_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F2_plus.edgeNormal 1) (F0_plus.v 1) ≤ 0
    have h : dot (F2_plus.edgeNormal 1) (F0_plus.v 1) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F2_plus F0_plus v_F2_plus v_F0_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F2_plus.edgeNormal 1) (F0_plus.v 2) ≤ 0
    have h : dot (F2_plus.edgeNormal 1) (F0_plus.v 2) = -4 * sq3 / 9 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F2_plus F0_plus v_F2_plus v_F0_plus v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-4 / 27) * sq3_cubed
    linarith [sq3_pos]

theorem disjoint_F1p_F2m : DisjointInteriors F1_plus F2_minus := by
  apply disjoint_of_edge_separates F1_plus F2_minus 1
  intro j
  fin_cases j
  · change dot (F1_plus.edgeNormal 1) (F2_minus.v 0) ≤ 0
    have h : dot (F1_plus.edgeNormal 1) (F2_minus.v 0) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F2_minus v_F1_plus v_F2_minus v_Tet0 v_Tet2 v_Tet3 v_W0 v_W1 v_W2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F1_plus.edgeNormal 1) (F2_minus.v 1) ≤ 0
    have h : dot (F1_plus.edgeNormal 1) (F2_minus.v 1) = -4 * sq3 / 9 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F2_minus v_F1_plus v_F2_minus v_Tet0 v_Tet2 v_Tet3 v_W0 v_W1 v_W2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-4 / 27) * sq3_cubed
    linarith [sq3_pos]
  · change dot (F1_plus.edgeNormal 1) (F2_minus.v 2) ≤ 0
    have h : dot (F1_plus.edgeNormal 1) (F2_minus.v 2) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F2_minus v_F1_plus v_F2_minus v_Tet0 v_Tet2 v_Tet3 v_W0 v_W1 v_W2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith

theorem disjoint_F0p_F2m : DisjointInteriors F0_plus F2_minus := by
  apply DisjointInteriors.symm
  apply disjoint_of_edge_separates F2_minus F0_plus 2
  intro j
  fin_cases j
  · change dot (F2_minus.edgeNormal 2) (F0_plus.v 0) ≤ 0
    have h : dot (F2_minus.edgeNormal 2) (F0_plus.v 0) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F2_minus v_F0_plus v_F2_minus v_Tet0 v_Tet1 v_Tet2 v_W0 v_W1 v_W2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F2_minus.edgeNormal 2) (F0_plus.v 1) ≤ 0
    have h : dot (F2_minus.edgeNormal 2) (F0_plus.v 1) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F2_minus v_F0_plus v_F2_minus v_Tet0 v_Tet1 v_Tet2 v_W0 v_W1 v_W2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F2_minus.edgeNormal 2) (F0_plus.v 2) ≤ 0
    have h : dot (F2_minus.edgeNormal 2) (F0_plus.v 2) = -4 * sq3 / 9 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F2_minus v_F0_plus v_F2_minus v_Tet0 v_Tet1 v_Tet2 v_W0 v_W1 v_W2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-4 / 27) * sq3_cubed
    linarith [sq3_pos]

def n3ClassITriangles : Fin 3 → SphericalTriangle
  | ⟨0, _⟩ => F0_plus
  | ⟨1, _⟩ => F1_plus
  | ⟨2, _⟩ => F2_plus

def n3ClassIITriangles : Fin 3 → SphericalTriangle
  | ⟨0, _⟩ => F0_plus
  | ⟨1, _⟩ => F1_plus
  | ⟨2, _⟩ => F2_minus

/-- **Global Maximum Class I (`(F₀⁺, F₁⁺, F₂⁺)` — 3 Faces of the Regular Tetrahedron)**:
    Valid 3-triangle packing at `cos(a*) = -1/3` (`θ* = 120°`) with `C_{3v}` symmetry. -/
def n3TetrahedralPacking : ThreeTrianglePacking n3OptimalCosEdge where
  triangles := n3ClassITriangles
  equilateral := by
    intro i
    fin_cases i
    · exact F0_plus_equilateral
    · exact F1_plus_equilateral
    · exact F2_plus_equilateral
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact disjoint_F0p_F1p
    · exact disjoint_F2p_F0p.symm
    · exact disjoint_F0p_F1p.symm
    · contradiction
    · exact disjoint_F1p_F2p
    · exact disjoint_F2p_F0p
    · exact disjoint_F1p_F2p.symm
    · contradiction

/-- **Global Maximum Class II (`(F₀⁺, F₁⁺, F₂⁻)` — Antipodal-Lune / Flipped-Face Packing)**:
    Second non-isometric valid 3-triangle packing at `cos(a*) = -1/3` (`θ* = 120°`) with `C_s`
    symmetry and pairwise centre dot products `(-1/3, -5/9, -5/9)`. -/
def n3FlippedLunePacking : ThreeTrianglePacking n3OptimalCosEdge where
  triangles := n3ClassIITriangles
  equilateral := by
    intro i
    fin_cases i
    · exact F0_plus_equilateral
    · exact F1_plus_equilateral
    · exact F2_minus_equilateral
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact disjoint_F0p_F1p
    · exact disjoint_F0p_F2m
    · exact disjoint_F0p_F1p.symm
    · contradiction
    · exact disjoint_F1p_F2m
    · exact disjoint_F0p_F2m.symm
    · exact disjoint_F1p_F2m.symm
    · contradiction

/-- **Existence Theorem at the Optimal Angle `θ*(3) = 120° = arccos(-1/2)` (`cos a* = -1/3`)**:
    There exist valid packings of 3 congruent equilateral spherical triangles on `S²` at
    `cos(a*) = -1/3` (realized by both `n3TetrahedralPacking` and `n3FlippedLunePacking`). -/
theorem n3_existence_at_optimal_angle :
    Nonempty (ThreeTrianglePacking n3OptimalCosEdge) :=
  ⟨n3TetrahedralPacking⟩

/-! ### Part 2: Exact Division-Free Polynomial Proof of the Dual-Cone Inequality & `θ*(3) ≤ 120°` -/

/-- **Vector Cramer Identity**:
    For any `v₀, v₁, v₂, n ∈ ℝ³` and each coordinate `i : Fin 3`,
      `det(v₀, v₁, v₂) * n i = ⟨n, v₀⟩ (v₁ × v₂) i + ⟨n, v₁⟩ (v₂ × v₀) i + ⟨n, v₂⟩ (v₀ × v₁) i`. -/
theorem cramer3_vec (v₀ v₁ v₂ n : Vec3) (i : Fin 3) :
    det3 v₀ v₁ v₂ * n i =
      dot n v₀ * cross v₁ v₂ i +
      dot n v₁ * cross v₂ v₀ i +
      dot n v₂ * cross v₀ v₁ i := by
  fin_cases i <;> {
    unfold det3 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  }

/-- **Lagrange's Identity (`⟨a × b, c × d⟩ = ⟨a, c⟩⟨b, d⟩ - ⟨a, d⟩⟨b, c⟩`)**: -/
theorem lagrange_dot_cross (a b c d : Vec3) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  unfold dot cross
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- Bilinear expansion of `⟨α₀ e₀ + α₁ e₁ + α₂ e₂, β₀ e₀ + β₁ e₁ + β₂ e₂⟩`. -/
theorem dot_lincomb3 (α₀ α₁ α₂ β₀ β₁ β₂ : ℝ) (e₀ e₁ e₂ : Vec3) :
    (α₀ * e₀ 0 + α₁ * e₁ 0 + α₂ * e₂ 0) * (β₀ * e₀ 0 + β₁ * e₁ 0 + β₂ * e₂ 0) +
    (α₀ * e₀ 1 + α₁ * e₁ 1 + α₂ * e₂ 1) * (β₀ * e₀ 1 + β₁ * e₁ 1 + β₂ * e₂ 1) +
    (α₀ * e₀ 2 + α₁ * e₁ 2 + α₂ * e₂ 2) * (β₀ * e₀ 2 + β₁ * e₁ 2 + β₂ * e₂ 2) =
      α₀ * β₀ * dot e₀ e₀ + α₁ * β₁ * dot e₁ e₁ + α₂ * β₂ * dot e₂ e₂ +
      (α₀ * β₁ + α₁ * β₀) * dot e₀ e₁ +
      (α₁ * β₂ + α₂ * β₁) * dot e₁ e₂ +
      (α₂ * β₀ + α₀ * β₂) * dot e₂ e₀ := by
  unfold dot; ring

/-- **Equilateral Dual-Cone Inner Product Identity**:
    For any equilateral spherical triangle `T` with unit vertices and pairwise edge cosine `c`,
    and any two vectors `n₁, n₂ ∈ ℝ³`, expanding `det(T) n₁` and `det(T) n₂` in the dual
    cross-product basis `(v₁ × v₂, v₂ × v₀, v₀ × v₁)` via `cramer3_vec` and applying
    `lagrange_dot_cross` yields:
      `det(T)² ⟨n₁, n₂⟩ = (1 - c) [ (1 + 2c) ∑_k ⟨n₁, v_k⟩⟨n₂, v_k⟩ - c (∑_k ⟨n₁, v_k⟩)(∑_m ⟨n₂, v_m⟩) ]`. -/
theorem equilateral_dual_cone_inner_identity
    (T : SphericalTriangle) (c : ℝ)
    (heq : T.IsEquilateralWithEdgeCos c)
    (n₁ n₂ : Vec3) :
    (det3 (T.v 0) (T.v 1) (T.v 2)) ^ 2 * dot n₁ n₂ =
      (1 - c) * (
        (1 + 2 * c) * (dot n₁ (T.v 0) * dot n₂ (T.v 0) +
                       dot n₁ (T.v 1) * dot n₂ (T.v 1) +
                       dot n₁ (T.v 2) * dot n₂ (T.v 2)) -
        c * (dot n₁ (T.v 0) + dot n₁ (T.v 1) + dot n₁ (T.v 2)) *
            (dot n₂ (T.v 0) + dot n₂ (T.v 1) + dot n₂ (T.v 2))) := by
  have hu0 : dot (T.v 0) (T.v 0) = 1 := T.unit_vertices 0
  have hu1 : dot (T.v 1) (T.v 1) = 1 := T.unit_vertices 1
  have hu2 : dot (T.v 2) (T.v 2) = 1 := T.unit_vertices 2
  rcases heq with ⟨h01, h12, h20⟩
  have h10 : dot (T.v 1) (T.v 0) = c := by rw [dot_comm, h01]
  have h21 : dot (T.v 2) (T.v 1) = c := by rw [dot_comm, h12]
  have h02 : dot (T.v 0) (T.v 2) = c := by rw [dot_comm, h20]
  set D := det3 (T.v 0) (T.v 1) (T.v 2)
  set e₀ := cross (T.v 1) (T.v 2)
  set e₁ := cross (T.v 2) (T.v 0)
  set e₂ := cross (T.v 0) (T.v 1)
  have he00 : dot e₀ e₀ = 1 - c ^ 2 := by
    rw [lagrange_dot_cross, hu1, hu2, h12, h21]; ring
  have he11 : dot e₁ e₁ = 1 - c ^ 2 := by
    rw [lagrange_dot_cross, hu2, hu0, h20, h02]; ring
  have he22 : dot e₂ e₂ = 1 - c ^ 2 := by
    rw [lagrange_dot_cross, hu0, hu1, h01, h10]; ring
  have he01 : dot e₀ e₁ = c ^ 2 - c := by
    rw [lagrange_dot_cross, h12, h10, hu2, h20]; ring
  have he12 : dot e₁ e₂ = c ^ 2 - c := by
    rw [lagrange_dot_cross, h20, h21, hu0, h01]; ring
  have he20 : dot e₂ e₀ = c ^ 2 - c := by
    rw [lagrange_dot_cross, h01, h02, hu1, h12]; ring
  have hc10 := cramer3_vec (T.v 0) (T.v 1) (T.v 2) n₁ 0
  have hc11 := cramer3_vec (T.v 0) (T.v 1) (T.v 2) n₁ 1
  have hc12 := cramer3_vec (T.v 0) (T.v 1) (T.v 2) n₁ 2
  have hc20 := cramer3_vec (T.v 0) (T.v 1) (T.v 2) n₂ 0
  have hc21 := cramer3_vec (T.v 0) (T.v 1) (T.v 2) n₂ 1
  have hc22 := cramer3_vec (T.v 0) (T.v 1) (T.v 2) n₂ 2
  have hstep1 : D ^ 2 * dot n₁ n₂ =
      (D * n₁ 0) * (D * n₂ 0) + (D * n₁ 1) * (D * n₂ 1) + (D * n₁ 2) * (D * n₂ 2) := by
    unfold dot; ring
  rw [hstep1, hc10, hc11, hc12, hc20, hc21, hc22]
  rw [dot_lincomb3]
  rw [he00, he11, he22, he01, he12, he20]
  ring

/-- **Equilateral Dual-Cone Norm Identity**:
    For any equilateral spherical triangle `T` with edge cosine `c` and any unit vector `n`,
      `(1 - c²) (⟨n, v₀⟩ + ⟨n, v₁⟩ + ⟨n, v₂⟩)² - det(T)² = 2(1 - c)(1 + 2c) ∑_{k<m} ⟨n, v_k⟩⟨n, v_m⟩`. -/
theorem equilateral_dual_cone_norm_identity
    (T : SphericalTriangle) (c : ℝ)
    (heq : T.IsEquilateralWithEdgeCos c)
    (n : Vec3) (hn : dot n n = 1) :
    (1 - c ^ 2) * (dot n (T.v 0) + dot n (T.v 1) + dot n (T.v 2)) ^ 2 -
      (det3 (T.v 0) (T.v 1) (T.v 2)) ^ 2 =
      2 * (1 - c) * (1 + 2 * c) *
        (dot n (T.v 0) * dot n (T.v 1) +
         dot n (T.v 1) * dot n (T.v 2) +
         dot n (T.v 2) * dot n (T.v 0)) := by
  have hid := equilateral_dual_cone_inner_identity T c heq n n
  rw [hn] at hid
  linear_combination -hid

/-- If `0 ≤ x`, `0 ≤ y`, and `x ^ 2 ≤ y ^ 2`, then `x ≤ y`. -/
theorem le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hlt
  push_neg at hlt
  have hsum : 0 < x + y := by linarith
  have hdiff : 0 < x - y := by linarith
  have hprod : 0 < (x - y) * (x + y) := mul_pos hdiff hsum
  have heq : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  linarith

/-- Purely algebraic helper lemma for `equilateral_dual_cone_inequality`. -/
theorem dual_cone_algebraic_step
    (D c α₀ α₁ α₂ β₀ β₁ β₂ ip : ℝ)
    (hD : 0 < D)
    (hc_gt : -1 / 2 < c) (hc_le : c ≤ 0)
    (hα0 : 0 ≤ α₀) (hα1 : 0 ≤ α₁) (hα2 : 0 ≤ α₂)
    (hβ0 : 0 ≤ β₀) (hβ1 : 0 ≤ β₁) (hβ2 : 0 ≤ β₂)
    (hnorm1 : (1 - c ^ 2) * (α₀ + α₁ + α₂) ^ 2 - D ^ 2 =
      2 * (1 - c) * (1 + 2 * c) * (α₀ * α₁ + α₁ * α₂ + α₂ * α₀))
    (hnorm2 : (1 - c ^ 2) * (β₀ + β₁ + β₂) ^ 2 - D ^ 2 =
      2 * (1 - c) * (1 + 2 * c) * (β₀ * β₁ + β₁ * β₂ + β₂ * β₀))
    (hid : D ^ 2 * ip =
      (1 - c) * ((1 + 2 * c) * (α₀ * β₀ + α₁ * β₁ + α₂ * β₂) -
                 c * (α₀ + α₁ + α₂) * (β₀ + β₁ + β₂))) :
    -c ≤ (1 + c) * ip := by
  have h1mc : 0 ≤ 1 - c := by linarith
  have h1pc : 0 ≤ 1 + c := by linarith
  have h1p2c : 0 ≤ 1 + 2 * c := by linarith
  have h1mc2_eq : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  have h1mc2 : 0 ≤ 1 - c ^ 2 := by rw [h1mc2_eq]; exact mul_nonneg h1mc h1pc
  have hSa : 0 ≤ α₀ + α₁ + α₂ := by linarith
  have hSb : 0 ≤ β₀ + β₁ + β₂ := by linarith
  have hp1 : 0 ≤ α₀ * α₁ + α₁ * α₂ + α₂ * α₀ :=
    add_nonneg (add_nonneg (mul_nonneg hα0 hα1) (mul_nonneg hα1 hα2)) (mul_nonneg hα2 hα0)
  have hp2 : 0 ≤ β₀ * β₁ + β₁ * β₂ + β₂ * β₀ :=
    add_nonneg (add_nonneg (mul_nonneg hβ0 hβ1) (mul_nonneg hβ1 hβ2)) (mul_nonneg hβ2 hβ0)
  have hD2_le1 : D ^ 2 ≤ (1 - c ^ 2) * (α₀ + α₁ + α₂) ^ 2 := by
    have : 0 ≤ 2 * (1 - c) * (1 + 2 * c) * (α₀ * α₁ + α₁ * α₂ + α₂ * α₀) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1mc) h1p2c) hp1
    linarith
  have hD2_le2 : D ^ 2 ≤ (1 - c ^ 2) * (β₀ + β₁ + β₂) ^ 2 := by
    have : 0 ≤ 2 * (1 - c) * (1 + 2 * c) * (β₀ * β₁ + β₁ * β₂ + β₂ * β₀) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1mc) h1p2c) hp2
    linarith
  set P := (1 - c ^ 2) * (α₀ + α₁ + α₂) * (β₀ + β₁ + β₂)
  have hP_nonneg : 0 ≤ P := mul_nonneg (mul_nonneg h1mc2 hSa) hSb
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD
  have hD2_le_P : D ^ 2 ≤ P := by
    apply le_of_sq_le_sq_nonneg hP_nonneg
    have h_lhs : (D ^ 2) ^ 2 = D ^ 2 * D ^ 2 := sq (D ^ 2)
    have h_rhs : P ^ 2 = ((1 - c ^ 2) * (α₀ + α₁ + α₂) ^ 2) * ((1 - c ^ 2) * (β₀ + β₁ + β₂) ^ 2) := by
      dsimp [P]; ring
    rw [h_lhs, h_rhs]
    exact mul_le_mul hD2_le1 hD2_le2 (le_of_lt hD2_pos) (by linarith)
  have h_diag : 0 ≤ α₀ * β₀ + α₁ * β₁ + α₂ * β₂ :=
    add_nonneg (add_nonneg (mul_nonneg hα0 hβ0) (mul_nonneg hα1 hβ1)) (mul_nonneg hα2 hβ2)
  have h_diag_full : 0 ≤ (1 - c ^ 2) * (1 + 2 * c) * (α₀ * β₀ + α₁ * β₁ + α₂ * β₂) :=
    mul_nonneg (mul_nonneg h1mc2 h1p2c) h_diag
  have h_id2 : D ^ 2 * ((1 + c) * ip) - (-c) * P =
      (1 - c ^ 2) * (1 + 2 * c) * (α₀ * β₀ + α₁ * β₁ + α₂ * β₂) := by
    dsimp [P]
    linear_combination (1 + c) * hid
  have h_mc_nonneg : 0 ≤ -c := by linarith
  have h_mc_le : (-c) * D ^ 2 ≤ (-c) * P :=
    mul_le_mul_of_nonneg_left hD2_le_P h_mc_nonneg
  have h_final : D ^ 2 * (-c) ≤ D ^ 2 * ((1 + c) * ip) := by linarith
  by_contra hlt
  push_neg at hlt
  have hdiff : 0 < (-c) - (1 + c) * ip := by linarith
  have hprod : 0 < D ^ 2 * ((-c) - (1 + c) * ip) := mul_pos hD2_pos hdiff
  have hexp : D ^ 2 * ((-c) - (1 + c) * ip) = D ^ 2 * (-c) - D ^ 2 * ((1 + c) * ip) := by ring
  linarith

/-- **The Exact Polynomial Dual-Cone Inequality**:
    Let `T` be an equilateral spherical triangle with edge cosine `c ∈ (-1/2, 0]` (`θ ∈ [90°, 180°)`).
    For any two unit vectors `n₁, n₂ ∈ S²` lying in the dual cone `T*` (`⟨n_i, T.v k⟩ ≥ 0`),
      `(1 + c) ⟨n₁, n₂⟩ ≥ -c`   (equivalently `⟨n₁, n₂⟩ ≥ -c / (1 + c) = -cos θ`). -/
theorem equilateral_dual_cone_inequality
    (T : SphericalTriangle) (c : ℝ)
    (hc_gt : -1 / 2 < c) (hc_le : c ≤ 0)
    (heq : T.IsEquilateralWithEdgeCos c)
    (n₁ n₂ : Vec3)
    (hn₁ : dot n₁ n₁ = 1) (hn₂ : dot n₂ n₂ = 1)
    (h₁ : ∀ k : Fin 3, 0 ≤ dot n₁ (T.v k))
    (h₂ : ∀ k : Fin 3, 0 ≤ dot n₂ (T.v k)) :
    -c ≤ (1 + c) * dot n₁ n₂ :=
  dual_cone_algebraic_step
    (det3 (T.v 0) (T.v 1) (T.v 2)) c
    (dot n₁ (T.v 0)) (dot n₁ (T.v 1)) (dot n₁ (T.v 2))
    (dot n₂ (T.v 0)) (dot n₂ (T.v 1)) (dot n₂ (T.v 2))
    (dot n₁ n₂)
    T.pos_oriented hc_gt hc_le
    (h₁ 0) (h₁ 1) (h₁ 2)
    (h₂ 0) (h₂ 1) (h₂ 2)
    (equilateral_dual_cone_norm_identity T c heq n₁ hn₁)
    (equilateral_dual_cone_norm_identity T c heq n₂ hn₂)
    (equilateral_dual_cone_inner_identity T c heq n₁ n₂)

/-- **Sum of Three Unit Vectors Norm Identity**:
    For any `u₀₁, u₁₂, u₂₀ ∈ S²`,
      `0 ≤ ‖u₀₁ + u₁₂ + u₂₀‖² = 3 + 2 (⟨u₀₁, u₁₂⟩ + ⟨u₁₂, u₂₀⟩ + ⟨u₂₀, u₀₁⟩)`. -/
theorem sum_three_unit_vectors_dot_ge_neg_three_halves
    (u₀₁ u₁₂ u₂₀ : Vec3)
    (h01 : dot u₀₁ u₀₁ = 1) (h12 : dot u₁₂ u₁₂ = 1) (h20 : dot u₂₀ u₂₀ = 1) :
    -3 / 2 ≤ dot u₀₁ u₁₂ + dot u₁₂ u₂₀ + dot u₂₀ u₀₁ := by
  have h_sq : 0 ≤ (u₀₁ 0 + u₁₂ 0 + u₂₀ 0) ^ 2 +
                  (u₀₁ 1 + u₁₂ 1 + u₂₀ 1) ^ 2 +
                  (u₀₁ 2 + u₁₂ 2 + u₂₀ 2) ^ 2 := by positivity
  have h_id : (u₀₁ 0 + u₁₂ 0 + u₂₀ 0) ^ 2 +
              (u₀₁ 1 + u₁₂ 1 + u₂₀ 1) ^ 2 +
              (u₀₁ 2 + u₁₂ 2 + u₂₀ 2) ^ 2 =
      dot u₀₁ u₀₁ + dot u₁₂ u₁₂ + dot u₂₀ u₂₀ +
      2 * (dot u₀₁ u₁₂ + dot u₁₂ u₂₀ + dot u₂₀ u₀₁) := by
    unfold dot; ring
  linarith

theorem dot_negVec_left (u v : Vec3) : dot (negVec u) v = -dot u v := by
  unfold dot negVec; ring

theorem dot_negVec_self (u : Vec3) : dot (negVec u) (negVec u) = dot u u := by
  unfold dot negVec; ring

theorem dot_negVec_right (u v : Vec3) : dot u (negVec v) = -dot u v := by
  unfold dot negVec; ring

/-- **The Sharp Three-Triangle Lune Theorem (`cos a ≥ -1/3`, i.e., `θ*(3) ≤ 120°`)**:
    Let `T₀, T₁, T₂` be three congruent equilateral spherical triangles with edge cosine
    `c ∈ (-1/2, 0]` (`θ ∈ [90°, 180°)`) that are pairwise separated by unit normals
    `u₀₁, u₁₂, u₂₀ ∈ S²` oriented cyclically:
      - `⟨u₀₁, T₀.v k⟩ ≥ 0` and `⟨u₀₁, T₁.v k⟩ ≤ 0`,
      - `⟨u₁₂, T₁.v k⟩ ≥ 0` and `⟨u₁₂, T₂.v k⟩ ≤ 0`,
      - `⟨u₂₀, T₂.v k⟩ ≥ 0` and `⟨u₂₀, T₀.v k⟩ ≤ 0`.
    Then `c ≥ -1/3` (`n3OptimalCosEdge ≤ c`, corresponding to `cos θ ≥ -1/2` and `θ ≤ 120°`). -/
theorem n3_lune_edge_cos_ge_neg_one_third
    (T₀ T₁ T₂ : SphericalTriangle) (c : ℝ)
    (hc_gt : -1 / 2 < c) (hc_le : c ≤ 0)
    (heq₀ : T₀.IsEquilateralWithEdgeCos c)
    (heq₁ : T₁.IsEquilateralWithEdgeCos c)
    (heq₂ : T₂.IsEquilateralWithEdgeCos c)
    (u₀₁ u₁₂ u₂₀ : Vec3)
    (hu01 : dot u₀₁ u₀₁ = 1) (hu12 : dot u₁₂ u₁₂ = 1) (hu20 : dot u₂₀ u₂₀ = 1)
    (h01_0 : ∀ k : Fin 3, 0 ≤ dot u₀₁ (T₀.v k))
    (h01_1 : ∀ k : Fin 3, dot u₀₁ (T₁.v k) ≤ 0)
    (h12_1 : ∀ k : Fin 3, 0 ≤ dot u₁₂ (T₁.v k))
    (h12_2 : ∀ k : Fin 3, dot u₁₂ (T₂.v k) ≤ 0)
    (h20_2 : ∀ k : Fin 3, 0 ≤ dot u₂₀ (T₂.v k))
    (h20_0 : ∀ k : Fin 3, dot u₂₀ (T₀.v k) ≤ 0) :
    n3OptimalCosEdge ≤ c := by
  have h_T0 : -c ≤ (1 + c) * dot u₀₁ (negVec u₂₀) := by
    apply equilateral_dual_cone_inequality T₀ c hc_gt hc_le heq₀ u₀₁ (negVec u₂₀) hu01
    · rw [dot_negVec_self, hu20]
    · exact h01_0
    · intro k; rw [dot_negVec_left]; linarith [h20_0 k]
  have h_T1 : -c ≤ (1 + c) * dot u₁₂ (negVec u₀₁) := by
    apply equilateral_dual_cone_inequality T₁ c hc_gt hc_le heq₁ u₁₂ (negVec u₀₁) hu12
    · rw [dot_negVec_self, hu01]
    · exact h12_1
    · intro k; rw [dot_negVec_left]; linarith [h01_1 k]
  have h_T2 : -c ≤ (1 + c) * dot u₂₀ (negVec u₁₂) := by
    apply equilateral_dual_cone_inequality T₂ c hc_gt hc_le heq₂ u₂₀ (negVec u₁₂) hu20
    · rw [dot_negVec_self, hu12]
    · exact h20_2
    · intro k; rw [dot_negVec_left]; linarith [h12_2 k]
  rw [dot_negVec_right, dot_comm u₀₁ u₂₀] at h_T0
  rw [dot_negVec_right, dot_comm u₁₂ u₀₁] at h_T1
  rw [dot_negVec_right, dot_comm u₂₀ u₁₂] at h_T2
  have h_sum := sum_three_unit_vectors_dot_ge_neg_three_halves u₀₁ u₁₂ u₂₀ hu01 hu12 hu20
  have h1pc_pos : 0 < 1 + c := by linarith
  have h_sum_scaled : (1 + c) * (-3 / 2) ≤ (1 + c) * (dot u₀₁ u₁₂ + dot u₁₂ u₂₀ + dot u₂₀ u₀₁) :=
    mul_le_mul_of_nonneg_left h_sum (le_of_lt h1pc_pos)
  unfold n3OptimalCosEdge
  linarith


/-! ### Part 3: Elementary `N = 2` and `N = 4` Theorems & Trigonometric Parameter Identities (Section 1) -/

/-- A packing of 2 congruent equilateral spherical triangles on `S²` with edge cosine `cos_a`. -/
structure TwoTrianglePacking (cos_a : ℝ) where
  triangles : Fin 2 → SphericalTriangle
  equilateral : ∀ i : Fin 2, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 2, i ≠ j → DisjointInteriors (triangles i) (triangles j)

/-- A packing of 4 congruent equilateral spherical triangles on `S²` with edge cosine `cos_a`. -/
structure FourTrianglePacking (cos_a : ℝ) where
  triangles : Fin 4 → SphericalTriangle
  equilateral : ∀ i : Fin 4, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 4, i ≠ j → DisjointInteriors (triangles i) (triangles j)

/-- Spherical law of cosines and Napier parameter functions in terms of `c = cos θ` and `t = tan R`:
    - `cosEdgeParam c = c / (1 - c)` (`cos a`),
    - `cosCircumradiusSqParam c = (1 + c) / (3 * (1 - c))` (`u = cos² R`),
    - `tanCircumradiusSqParam c = (2 - 4 * c) / (1 + c)` (`t² = tan² R`),
    - `cFromTanSq t_sq = (2 - t_sq) / (t_sq + 4)` (`c = cos θ` from `t²`),
    - `cosEdgeFromTanSq t_sq = (2 - t_sq) / (2 * (t_sq + 1))` (`cos a` from `t²`). -/
def cosEdgeParam (c : ℝ) : ℝ := c / (1 - c)
def cosCircumradiusSqParam (c : ℝ) : ℝ := (1 + c) / (3 * (1 - c))
def tanCircumradiusSqParam (c : ℝ) : ℝ := (2 - 4 * c) / (1 + c)
def cFromTanSq (t_sq : ℝ) : ℝ := (2 - t_sq) / (t_sq + 4)
def cosEdgeFromTanSq (t_sq : ℝ) : ℝ := (2 - t_sq) / (2 * (t_sq + 1))

/-- Exact polynomial identity `(1 + c) * (1 + t²) = 3 * (1 - c)` for `t² = (2 - 4c)/(1 + c)`. -/
theorem one_add_tanSq_identity (c t_sq : ℝ)
    (ht : (1 + c) * t_sq = 2 - 4 * c) :
    (1 + c) * (1 + t_sq) = 3 * (1 - c) := by
  linear_combination ht

/-- Exact polynomial identity `(1 + c) * (t² - 2) = -6 * c` for `t² = (2 - 4c)/(1 + c)`. -/
theorem tanSq_sub_two_identity (c t_sq : ℝ)
    (ht : (1 + c) * t_sq = 2 - 4 * c) :
    (1 + c) * (t_sq - 2) = -6 * c := by
  linear_combination ht

/-- Exact equivalence `θ > 90°` (`c = cos θ < 0` with `c > -1`) iff `t² = tan² R > 2`. -/
theorem tanSq_gt_two_iff_cos_neg (c t_sq : ℝ)
    (hc : -1 < c) (ht : (1 + c) * t_sq = 2 - 4 * c) :
    2 < t_sq ↔ c < 0 := by
  have h1pc : 0 < 1 + c := by linarith
  have hid := tanSq_sub_two_identity c t_sq ht
  constructor
  · intro hgt
    have hpos : 0 < (1 + c) * (t_sq - 2) := mul_pos h1pc (by linarith)
    linarith
  · intro hneg
    by_contra hle
    push_neg at hle
    have hnonpos : (1 + c) * (t_sq - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1pc) (by linarith)
    linarith

/-- Inversion identity `(t² + 4) * c = 2 - t²` from `(1 + c) * t² = 2 - 4c`. -/
theorem cos_from_tanSq_identity (c t_sq : ℝ)
    (ht : (1 + c) * t_sq = 2 - 4 * c) :
    (t_sq + 4) * c = 2 - t_sq := by
  linear_combination ht

/-- Rational parameterization of `cos a` in terms of `t²`:
    `2 * (t² + 1) * c = (1 - c) * (2 - t²)`. -/
theorem cosEdge_from_tanSq_identity (c t_sq : ℝ)
    (ht : (1 + c) * t_sq = 2 - 4 * c) :
    2 * (t_sq + 1) * c = (1 - c) * (2 - t_sq) := by
  linear_combination ht

/-- Special values of `(c, cos a)` at `t² = 2` (`θ = 90°`), `t² = 4` (`t = 2`, `θ = arccos(-1/4)`),
    and `t² = 8` (`t = 2√2`, `θ = 120°`). -/
theorem special_trig_values :
    (cFromTanSq 2 = 0 ∧ cosEdgeFromTanSq 2 = 0) ∧
    (cFromTanSq 4 = -1 / 4 ∧ cosEdgeFromTanSq 4 = -1 / 5) ∧
    (cFromTanSq 8 = -1 / 2 ∧ cosEdgeFromTanSq 8 = -1 / 3) := by
  unfold cFromTanSq cosEdgeFromTanSq
  norm_num

/-- Girard's spherical area bound for `N = 2` (Proposition 1.2): `2(3θ - π) ≤ 4π ⟹ θ ≤ π`. -/
theorem girard_area_bound_n2 (θ π_val : ℝ) (harea : 2 * (3 * θ - π_val) ≤ 4 * π_val) :
    θ ≤ π_val := by
  linarith

/-- Girard's spherical area bound for `N = 3`: `3(3θ - π) ≤ 4π ⟹ θ ≤ 7π/9` (`140°`). -/
theorem girard_area_bound_n3 (θ π_val : ℝ) (harea : 3 * (3 * θ - π_val) ≤ 4 * π_val) :
    θ ≤ 7 * π_val / 9 := by
  linarith

/-- Girard's spherical area bound for `N = 4` (Proposition 1.3):
    `4(3θ - π) ≤ 4π ⟹ θ ≤ 2π/3` (`120°`). -/
theorem girard_area_bound_n4 (θ π_val : ℝ) (harea : 4 * (3 * θ - π_val) ≤ 4 * π_val) :
    θ ≤ 2 * π_val / 3 := by
  linarith

/-- If `T` lies in the open northern hemisphere (`z_k > 0`) and `T'` lies in the closed southern
    hemisphere (`z_k ≤ 0`), then `T` and `T'` have disjoint open interiors (Proposition 1.2). -/
theorem antipodal_hemisphere_disjoint (T T' : SphericalTriangle)
    (hN : ∀ i : Fin 3, T.v i 2 > 0)
    (hS : ∀ j : Fin 3, T'.v j 2 ≤ 0) :
    DisjointInteriors T T' := by
  apply disjoint_of_plane_separates T T' ![0, 0, 1]
  · intro i
    unfold dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact hN i
  · intro j
    unfold dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact hS j

def n2TrianglesAt120 : Fin 2 → SphericalTriangle
  | ⟨0, _⟩ => F0_plus
  | ⟨1, _⟩ => F1_plus

/-- Explicit 2-triangle packing at `cos a = -1/3`. -/
def n2PackingAt120 : TwoTrianglePacking n3OptimalCosEdge where
  triangles := n2TrianglesAt120
  equilateral := by
    intro i
    fin_cases i
    · exact F0_plus_equilateral
    · exact F1_plus_equilateral
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact disjoint_F0p_F1p
    · exact disjoint_F0p_F1p.symm
    · contradiction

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

def F3_tet : SphericalTriangle where
  v := v_F3_tet
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_F3_tet v_Tet1 v_Tet2 v_Tet3 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (1 / 3) * sq3_sq
    }
  pos_oriented := by
    have h : det3 (v_F3_tet 0) (v_F3_tet 1) (v_F3_tet 2) = 4 * sq3 / 9 := by
      unfold v_F3_tet v_Tet1 v_Tet2 v_Tet3 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (4 / 27) * sq3_cubed
    rw [h]
    linarith [sq3_pos]

theorem F3_tet_equilateral : F3_tet.IsEquilateralWithEdgeCos n3OptimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos F3_tet v_F3_tet v_Tet1 v_Tet2 v_Tet3 n3OptimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq,
          by linear_combination (-1 / 9) * sq3_sq⟩

theorem disjoint_F0p_F3tet : DisjointInteriors F0_plus F3_tet := by
  apply disjoint_of_edge_separates F0_plus F3_tet 0
  intro j
  fin_cases j
  · change dot (F0_plus.edgeNormal 0) (F3_tet.v 0) ≤ 0
    have h : dot (F0_plus.edgeNormal 0) (F3_tet.v 0) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F3_tet v_F0_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F0_plus.edgeNormal 0) (F3_tet.v 1) ≤ 0
    have h : dot (F0_plus.edgeNormal 0) (F3_tet.v 1) = -4 * sq3 / 9 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F3_tet v_F0_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-4 / 27) * sq3_cubed
    linarith [sq3_pos]
  · change dot (F0_plus.edgeNormal 0) (F3_tet.v 2) ≤ 0
    have h : dot (F0_plus.edgeNormal 0) (F3_tet.v 2) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F0_plus F3_tet v_F0_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith

theorem disjoint_F1p_F3tet : DisjointInteriors F1_plus F3_tet := by
  apply disjoint_of_edge_separates F1_plus F3_tet 0
  intro j
  fin_cases j
  · change dot (F1_plus.edgeNormal 0) (F3_tet.v 0) ≤ 0
    have h : dot (F1_plus.edgeNormal 0) (F3_tet.v 0) = -4 * sq3 / 9 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F3_tet v_F1_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-4 / 27) * sq3_cubed
    linarith [sq3_pos]
  · change dot (F1_plus.edgeNormal 0) (F3_tet.v 1) ≤ 0
    have h : dot (F1_plus.edgeNormal 0) (F3_tet.v 1) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F3_tet v_F1_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F1_plus.edgeNormal 0) (F3_tet.v 2) ≤ 0
    have h : dot (F1_plus.edgeNormal 0) (F3_tet.v 2) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F1_plus F3_tet v_F1_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith

theorem disjoint_F2p_F3tet : DisjointInteriors F2_plus F3_tet := by
  apply disjoint_of_edge_separates F2_plus F3_tet 0
  intro j
  fin_cases j
  · change dot (F2_plus.edgeNormal 0) (F3_tet.v 0) ≤ 0
    have h : dot (F2_plus.edgeNormal 0) (F3_tet.v 0) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F2_plus F3_tet v_F2_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F2_plus.edgeNormal 0) (F3_tet.v 1) ≤ 0
    have h : dot (F2_plus.edgeNormal 0) (F3_tet.v 1) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F2_plus F3_tet v_F2_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith
  · change dot (F2_plus.edgeNormal 0) (F3_tet.v 2) ≤ 0
    have h : dot (F2_plus.edgeNormal 0) (F3_tet.v 2) = -4 * sq3 / 9 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold F2_plus F3_tet v_F2_plus v_F3_tet v_Tet0 v_Tet1 v_Tet2 v_Tet3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-4 / 27) * sq3_cubed
    linarith [sq3_pos]

def n4TetTriangles : Fin 4 → SphericalTriangle
  | ⟨0, _⟩ => F0_plus
  | ⟨1, _⟩ => F1_plus
  | ⟨2, _⟩ => F2_plus
  | ⟨3, _⟩ => F3_tet

/-- **Proposition 1.3 (`N = 4` Regular Tetrahedral Tiling at `θ*(4) = 120°`, `cos a*(4) = -1/3`)**:
    The 4 faces `(F₀⁺, F₁⁺, F₂⁺, F₃_tet)` of the regular spherical tetrahedron over `ℚ(√3)` form
    a valid 4-triangle packing at `cos a = -1/3`. -/
def n4TetrahedralPacking : FourTrianglePacking n3OptimalCosEdge where
  triangles := n4TetTriangles
  equilateral := by
    intro i
    fin_cases i
    · exact F0_plus_equilateral
    · exact F1_plus_equilateral
    · exact F2_plus_equilateral
    · exact F3_tet_equilateral
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact disjoint_F0p_F1p
    · exact disjoint_F2p_F0p.symm
    · exact disjoint_F0p_F3tet
    · exact disjoint_F0p_F1p.symm
    · contradiction
    · exact disjoint_F1p_F2p
    · exact disjoint_F1p_F3tet
    · exact disjoint_F2p_F0p
    · exact disjoint_F1p_F2p.symm
    · contradiction
    · exact disjoint_F2p_F3tet
    · exact disjoint_F0p_F3tet.symm
    · exact disjoint_F1p_F3tet.symm
    · exact disjoint_F2p_F3tet.symm
    · contradiction

theorem n4_existence_at_optimal_angle :
    Nonempty (FourTrianglePacking n3OptimalCosEdge) :=
  ⟨n4TetrahedralPacking⟩

/-! ### Part 4: Closed-Form Characterization of the 4 Sub-Optimal Equatorial Configurations (Section 2) -/

/-- **Saddle 1 Polynomial (`4c⁴ - 8c³ + 4c² + 2c - 1`, Variant 3a at `θ₁ ≈ 118.26060233°`)**: -/
def saddle1Quartic (c : ℝ) : ℝ := 4 * c ^ 4 - 8 * c ^ 3 + 4 * c ^ 2 + 2 * c - 1

/-- Equivalent depressed form `(2c² - 2c)² + 2c - 1 = 4c⁴ - 8c³ + 4c² + 2c - 1`. -/
theorem saddle1_quartic_depressed_form (c : ℝ) :
    saddle1Quartic c = (2 * c ^ 2 - 2 * c) ^ 2 + 2 * c - 1 := by
  unfold saddle1Quartic; ring

/-- Exact polynomial derivation of the Saddle 1 quartic from `tan²(R + r) = tan²(2θ)`:
    `(1 + c)(2 - 4c)(2c² - 1)² - 16c⁴(1 - c²) = -2(1 + c)(4c⁴ - 8c³ + 4c² + 2c - 1)`. -/
theorem saddle1_trans_to_quartic_identity (c : ℝ) :
    (1 + c) * (2 - 4 * c) * (2 * c ^ 2 - 1) ^ 2 - 16 * c ^ 4 * (1 - c ^ 2) =
      -2 * (1 + c) * saddle1Quartic c := by
  unfold saddle1Quartic; ring

/-- Exact Ferrari resolvent identity for Saddle 1:
    If `A³ = 35 + 3√129` (so `(A³ - 35)² = 9 * 129 = 1161`, i.e., `A⁶ - 70 A³ + 64 = 0`) and
    `3 S² - 1 = (A + 4/A)/2` (i.e., `2 A (3 S² - 1) = A² + 4`), then `4 S⁶ - 4 S⁴ - 1 = 0`. -/
theorem saddle1_ferrari_resolvent_identity (A S : ℝ)
    (hA : (A ^ 3 - 35) ^ 2 = 9 * 129)
    (hS : 2 * A * (3 * S ^ 2 - 1) = A ^ 2 + 4) :
    27 * A ^ 3 * (4 * S ^ 6 - 4 * S ^ 4 - 1) = 0 := by
  linear_combination
    (1 / 2) * hA +
    ((4 * (A * (3 * S ^ 2 - 1)) ^ 2 + 2 * A * (A ^ 2 + 4) * (3 * S ^ 2 - 1) +
      (A ^ 2 + 4) ^ 2 - 12 * A ^ 2) / 2) * hS

/-- Exact Ferrari root certificate for Saddle 1:
    For `c = (1 - S - R_S)/2` where `S * R_S² = S - S³ + 1` (`R_S = √(1 - S² + 1/S)`) and
    `4 S⁶ - 4 S⁴ - 1 = 0`, we have `4 S² * saddle1Quartic c = 0`. -/
theorem saddle1_ferrari_root_identity (S RS : ℝ)
    (hRS : S * RS ^ 2 = S - S ^ 3 + 1)
    (hS : 4 * S ^ 6 - 4 * S ^ 4 - 1 = 0) :
    4 * S ^ 2 * saddle1Quartic ((1 - S - RS) / 2) = 0 := by
  unfold saddle1Quartic
  linear_combination (S * RS ^ 2 + 4 * S ^ 2 * RS + 5 * S ^ 3 - S + 1) * hRS - hS

/-- Tight certified rational bracket on the Saddle 1 root `c₁ ≈ -0.473482664064`:
    `saddle1Quartic (-4734826640 / 10000000000) < 0 < saddle1Quartic (-4734826641 / 10000000000)`. -/
theorem saddle1_root_rational_bounds :
    0 < saddle1Quartic (-4734826641 / 10000000000) ∧
    saddle1Quartic (-4734826640 / 10000000000) < 0 := by
  unfold saddle1Quartic
  constructor <;> norm_num

/-- **Saddle 2 (`C_{3h}` Three Tilted Equatorial Turbine, Variant 3b at `θ₂ ≈ 114.93154690°`)**:
    Exact radical definitions `√33`, `t₂ = (√3 + √11)/2`, `cos θ₂ = -(1 + √33)/16`,
    and `cos a₂ = (1 - √33)/16`. -/
def sq33 : ℝ := Real.sqrt 33

theorem sq33_sq : sq33 ^ 2 = 33 := by
  unfold sq33; norm_num

theorem sq33_pos : 0 < sq33 := by
  unfold sq33; positivity

def saddle2CosTheta : ℝ := -(1 + sq33) / 16
def saddle2CosEdge  : ℝ := (1 - sq33) / 16
def saddle2Quadratic (c : ℝ) : ℝ := 8 * c ^ 2 + c - 1

/-- Exact polynomial derivation of `8c² + c - 1 = 0` from `(2 - t²)² = 3t²` and `(1 + c)t² = 2 - 4c`:
    `(1 + c)² ((2 - t²)² - 3t²) = 6 (8c² + c - 1)`. -/
theorem saddle2_width_to_quadratic_identity (c t_sq : ℝ)
    (ht : (1 + c) * t_sq = 2 - 4 * c) :
    (1 + c) ^ 2 * ((2 - t_sq) ^ 2 - 3 * t_sq) = 6 * saddle2Quadratic c := by
  unfold saddle2Quadratic
  linear_combination ((1 + c) * t_sq - 11 * c - 5) * ht

/-- Exact verification that `cos θ₂ = -(1 + √33)/16` is a root of `8c² + c - 1 = 0`, and that
    `cos a₂ = cos θ₂ / (1 - cos θ₂) = (1 - √33)/16` satisfies `(1 - cos θ₂) cos a₂ = cos θ₂`
    and `8 cos² a₂ - cos a₂ - 1 = 0`. -/
theorem saddle2_exact_closed_form :
    saddle2Quadratic saddle2CosTheta = 0 ∧
    (1 - saddle2CosTheta) * saddle2CosEdge = saddle2CosTheta ∧
    8 * saddle2CosEdge ^ 2 - saddle2CosEdge - 1 = 0 := by
  unfold saddle2Quadratic saddle2CosTheta saddle2CosEdge
  refine ⟨by linear_combination (1 / 32) * sq33_sq,
          by linear_combination (-1 / 256) * sq33_sq,
          by linear_combination (1 / 32) * sq33_sq⟩

/-- **Anti-Optimum 3 (`C_{2v}` Polar Pair + Upright Equatorial, Variant 4a at `θ₃ ≈ 114.69498031°`)**: -/
def antiOpt3CubicU (u : ℝ) : ℝ := 9 * u ^ 3 + u ^ 2 + 7 * u - 1
def antiOpt3CubicC (c : ℝ) : ℝ := 4 * c ^ 3 - 5 * c ^ 2 + 2 * c + 2

/-- Exact polynomial equivalence between `9u³ + u² + 7u - 1 = 0` and `4c³ - 5c² + 2c + 2 = 0`
    under `3(1 - c)u = 1 + c`:
    `(3(1 - c))³ (9u³ + u² + 7u - 1) = 24 (4c³ - 5c² + 2c + 2)`. -/
theorem antiOpt3_u_c_cubic_equivalence (u c : ℝ)
    (huc : 3 * (1 - c) * u = 1 + c) :
    (3 * (1 - c)) ^ 3 * antiOpt3CubicU u = 24 * antiOpt3CubicC c := by
  unfold antiOpt3CubicU antiOpt3CubicC
  linear_combination
    (u ^ 2 * (81 * c ^ 2 - 162 * c + 81) + u * (-18 * c ^ 2 - 18 * c + 36) +
     69 * c ^ 2 - 108 * c + 75) * huc

/-- Exact derivation of `4c³ - 5c² + 2c + 2 = 0` from `tan² θ = 3t²/4`:
    `4(1 + c)(1 - c²) - 3c²(2 - 4c) = 2(4c³ - 5c² + 2c + 2)`. -/
theorem antiOpt3_trans_to_cubic_identity (c : ℝ) :
    4 * (1 + c) * (1 - c ^ 2) - 3 * c ^ 2 * (2 - 4 * c) = 2 * antiOpt3CubicC c := by
  unfold antiOpt3CubicC; ring

/-- Exact Pell-like unit norm identity `487² - 36² * 183 = 1` underlying the Cardano/hyperbolic
    closed form `(487 - 36√183) = (487 + 36√183)⁻¹`. -/
theorem antiOpt3_pell_unit_norm : (487 : ℝ) ^ 2 - 36 ^ 2 * 183 = 1 := by
  norm_num

/-- Exact Cardano root identity for Anti-Optimum 3:
    If `B = ∛(487 + 36√183)` so that `B⁶ - 974 B³ + 1 = 0` (i.e., `B³ + B⁻³ = 2 * 487 = 974`),
    then `c₃ = (5 - B - 1/B) / 12` satisfies `432 B³ * antiOpt3CubicC c₃ = 0`. -/
theorem antiOpt3_cardano_root_identity (B : ℝ) (hB_ne : B ≠ 0)
    (hB : B ^ 6 - 974 * B ^ 3 + 1 = 0) :
    antiOpt3CubicC ((5 - B - 1 / B) / 12) = 0 := by
  have h_scaled : 432 * B ^ 3 * antiOpt3CubicC ((5 - B - 1 / B) / 12) = -(B ^ 6 - 974 * B ^ 3 + 1) := by
    unfold antiOpt3CubicC
    field_simp [hB_ne]
    ring
  have h_zero : 432 * B ^ 3 * antiOpt3CubicC ((5 - B - 1 / B) / 12) = 0 := by
    rw [h_scaled, hB, neg_zero]
  have h432B3_ne : 432 * B ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hB_ne)
  exact (mul_eq_zero.mp h_zero).resolve_left h432B3_ne

/-- Tight certified rational bracket on the Anti-Optimum 3 root `c₃ ≈ -0.417787477752`:
    `antiOpt3CubicC (-4177874778 / 10000000000) < 0 < antiOpt3CubicC (-4177874777 / 10000000000)`. -/
theorem antiOpt3_root_rational_bounds :
    antiOpt3CubicC (-4177874778 / 10000000000) < 0 ∧
    0 < antiOpt3CubicC (-4177874777 / 10000000000) := by
  unfold antiOpt3CubicC
  constructor <;> norm_num

/-- **Anti-Optimum 4 (`D_{3h}` Three Upright Equatorial Belt, Variant 4b at `θ₄ = arccos(-1/4) ≈ 104.47751219°`)**:
    Exact construction over `ℚ(√3, √5)` at `t₄ = 2`, `cos θ₄ = -1/4`, `cos a₄ = -1/5`, `cos R₄ = 1/√5`. -/
def sq5 : ℝ := Real.sqrt 5
def sq15 : ℝ := sq3 * sq5

theorem sq5_sq : sq5 ^ 2 = 5 := by
  unfold sq5; norm_num

theorem sq5_pos : 0 < sq5 := by
  unfold sq5; positivity

theorem sq5_cubed : sq5 ^ 3 = 5 * sq5 := by
  calc sq5 ^ 3 = sq5 ^ 2 * sq5 := by ring
  _ = 5 * sq5 := by rw [sq5_sq]

def antiOpt4CosTheta : ℝ := -1 / 4
def antiOpt4CosEdge  : ℝ := -1 / 5

/-- Vertices of the three upright equatorial triangles `(U₀, U₁, U₂)` at `t = 2`, `cos a = -1/5`:
    - `U₀` centred at `(1, 0, 0)` with `ψ = -90°`:
      `V₀ = (1, 0, -2)/√5`, `V₁ = (1, √3, 1)/√5`, `V₂ = (1, -√3, 1)/√5`;
    - `U₁ = R_z(120°) U₀` centred at `(-1/2, √3/2, 0)`;
    - `U₂ = R_z(240°) U₀` centred at `(-1/2, -√3/2, 0)`. -/
def v_U0 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![ sq5 / 5,               0, -2 * sq5 / 5]
  | ⟨1, _⟩ => ![ sq5 / 5,  sq3 * sq5 / 5,      sq5 / 5]
  | ⟨2, _⟩ => ![ sq5 / 5, -sq3 * sq5 / 5,      sq5 / 5]

def v_U1 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![    -sq5 / 10, sq3 * sq5 / 10, -2 * sq5 / 5]
  | ⟨1, _⟩ => ![-2 * sq5 / 5,               0,      sq5 / 5]
  | ⟨2, _⟩ => ![     sq5 / 5,  sq3 * sq5 / 5,      sq5 / 5]

def v_U2 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![    -sq5 / 10, -sq3 * sq5 / 10, -2 * sq5 / 5]
  | ⟨1, _⟩ => ![     sq5 / 5,  -sq3 * sq5 / 5,      sq5 / 5]
  | ⟨2, _⟩ => ![-2 * sq5 / 5,                0,      sq5 / 5]

def U0_up : SphericalTriangle where
  v := v_U0
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_U0 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf
      simp only [sq3_sq, sq5_sq]
      norm_num
    }
  pos_oriented := by
    have h : det3 (v_U0 0) (v_U0 1) (v_U0 2) = 6 * sq3 * sq5 / 25 := by
      unfold v_U0 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf
      rw [sq5_cubed]
      ring
    rw [h]
    exact div_pos (mul_pos (mul_pos (by norm_num) sq3_pos) sq5_pos) (by norm_num)

def U1_up : SphericalTriangle where
  v := v_U1
  unit_vertices := by
    intro k
    fin_cases k
    · unfold v_U1 dot; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq3_sq, sq5_sq]; ring
    · unfold v_U1 dot; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq5_sq]; ring
    · unfold v_U1 dot; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq3_sq, sq5_sq]; ring
  pos_oriented := by
    have h : det3 (v_U1 0) (v_U1 1) (v_U1 2) = 6 * sq3 * sq5 / 25 := by
      unfold v_U1 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf
      rw [sq5_cubed]
      ring
    rw [h]
    exact div_pos (mul_pos (mul_pos (by norm_num) sq3_pos) sq5_pos) (by norm_num)

def U2_up : SphericalTriangle where
  v := v_U2
  unit_vertices := by
    intro k
    fin_cases k
    · unfold v_U2 dot; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq3_sq, sq5_sq]; ring
    · unfold v_U2 dot; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq3_sq, sq5_sq]; ring
    · unfold v_U2 dot; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq5_sq]; ring
  pos_oriented := by
    have h : det3 (v_U2 0) (v_U2 1) (v_U2 2) = 6 * sq3 * sq5 / 25 := by
      unfold v_U2 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf
      rw [sq5_cubed]
      ring
    rw [h]
    exact div_pos (mul_pos (mul_pos (by norm_num) sq3_pos) sq5_pos) (by norm_num)

theorem U0_up_equilateral : U0_up.IsEquilateralWithEdgeCos antiOpt4CosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos U0_up v_U0 antiOpt4CosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by linear_combination (-1 / 25) * sq5_sq, ?_, by linear_combination (-1 / 25) * sq5_sq⟩
  ring_nf; rw [sq3_sq, sq5_sq]; ring

theorem U1_up_equilateral : U1_up.IsEquilateralWithEdgeCos antiOpt4CosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos U1_up v_U1 antiOpt4CosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by linear_combination (-1 / 25) * sq5_sq,
          by linear_combination (-1 / 25) * sq5_sq, ?_⟩
  ring_nf; rw [sq3_sq, sq5_sq]; ring

theorem U2_up_equilateral : U2_up.IsEquilateralWithEdgeCos antiOpt4CosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos U2_up v_U2 antiOpt4CosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨?_, by linear_combination (-1 / 25) * sq5_sq, by linear_combination (-1 / 25) * sq5_sq⟩
  ring_nf; rw [sq3_sq, sq5_sq]; ring

theorem disjoint_U0_U1 : DisjointInteriors U0_up U1_up := by
  have h15_pos : 0 < sq3 * sq5 := mul_pos sq3_pos sq5_pos
  apply disjoint_of_edge_separates U0_up U1_up 2
  intro j
  fin_cases j
  · change dot (U0_up.edgeNormal 2) (U1_up.v 0) ≤ 0
    have h : dot (U0_up.edgeNormal 2) (U1_up.v 0) = -9 * (sq3 * sq5) / 50 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U0_up U1_up v_U0 v_U1 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-9 * sq3 / 250) * sq5_cubed
    linarith
  · change dot (U0_up.edgeNormal 2) (U1_up.v 1) ≤ 0
    have h : dot (U0_up.edgeNormal 2) (U1_up.v 1) = -3 * (sq3 * sq5) / 25 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U0_up U1_up v_U0 v_U1 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-3 * sq3 / 125) * sq5_cubed
    linarith
  · change dot (U0_up.edgeNormal 2) (U1_up.v 2) ≤ 0
    have h : dot (U0_up.edgeNormal 2) (U1_up.v 2) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U0_up U1_up v_U0 v_U1 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith

theorem disjoint_U1_U2 : DisjointInteriors U1_up U2_up := by
  have h15_pos : 0 < sq3 * sq5 := mul_pos sq3_pos sq5_pos
  apply disjoint_of_edge_separates U1_up U2_up 2
  intro j
  fin_cases j
  · change dot (U1_up.edgeNormal 2) (U2_up.v 0) ≤ 0
    have h : dot (U1_up.edgeNormal 2) (U2_up.v 0) = -9 * (sq3 * sq5) / 50 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U1_up U2_up v_U1 v_U2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq5_cubed]; ring
    linarith
  · change dot (U1_up.edgeNormal 2) (U2_up.v 1) ≤ 0
    have h : dot (U1_up.edgeNormal 2) (U2_up.v 1) = -3 * (sq3 * sq5) / 25 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U1_up U2_up v_U1 v_U2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq5_cubed]; ring
    linarith
  · change dot (U1_up.edgeNormal 2) (U2_up.v 2) ≤ 0
    have h : dot (U1_up.edgeNormal 2) (U2_up.v 2) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U1_up U2_up v_U1 v_U2 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith

theorem disjoint_U2_U0 : DisjointInteriors U2_up U0_up := by
  have h15_pos : 0 < sq3 * sq5 := mul_pos sq3_pos sq5_pos
  apply disjoint_of_edge_separates U2_up U0_up 2
  intro j
  fin_cases j
  · change dot (U2_up.edgeNormal 2) (U0_up.v 0) ≤ 0
    have h : dot (U2_up.edgeNormal 2) (U0_up.v 0) = -9 * (sq3 * sq5) / 50 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U2_up U0_up v_U2 v_U0 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-9 * sq3 / 250) * sq5_cubed
    linarith
  · change dot (U2_up.edgeNormal 2) (U0_up.v 1) ≤ 0
    have h : dot (U2_up.edgeNormal 2) (U0_up.v 1) = -3 * (sq3 * sq5) / 25 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U2_up U0_up v_U2 v_U0 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf; rw [sq5_cubed]; ring
    linarith
  · change dot (U2_up.edgeNormal 2) (U0_up.v 2) ≤ 0
    have h : dot (U2_up.edgeNormal 2) (U0_up.v 2) = 0 := by
      simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
      unfold U2_up U0_up v_U2 v_U0 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    linarith

def n3UprightEquatorialTriangles : Fin 3 → SphericalTriangle
  | ⟨0, _⟩ => U0_up
  | ⟨1, _⟩ => U1_up
  | ⟨2, _⟩ => U2_up

/-- **Variant 4b / Anti-Optimum 4 (`D_{3h}` Three Upright Equatorial Belt at `cos a = -1/5`, `cos θ = -1/4`)**:
    Valid 3-triangle packing over `ℚ(√3, √5)` at `θ₄ = arccos(-1/4) ≈ 104.47751219°`. -/
def n3UprightEquatorialPacking : ThreeTrianglePacking antiOpt4CosEdge where
  triangles := n3UprightEquatorialTriangles
  equilateral := by
    intro i
    fin_cases i
    · exact U0_up_equilateral
    · exact U1_up_equilateral
    · exact U2_up_equilateral
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact disjoint_U0_U1
    · exact disjoint_U2_U0.symm
    · exact disjoint_U0_U1.symm
    · contradiction
    · exact disjoint_U1_U2
    · exact disjoint_U2_U0
    · exact disjoint_U1_U2.symm
    · contradiction

/-! ### Part 5: Theorem 4.1 — Tilted Equatorial (`ψ = 0°`) Minimax Saddle Structure (Section 4) -/

/-- Numerator and denominator of `tan φ₀(δ, ψ, t)`, `tan φ₁(δ, ψ, t)`, and `tan φ₂(δ, ψ, t)`
    in terms of `(cd, sd) = (cos δ, sin δ)`, `(cp, sp) = (cos ψ, sin ψ)`, and `t = tan R`:
    - `V₀` (`α₀ = ψ`): `num₀ = t cp`, `den₀ = cd - t sd sp`;
    - `V₁` (`α₁ = ψ + 2π/3`): `num₁ = t (-cp/2 - √3 sp / 2)`, `den₁ = cd - t sd (-sp/2 + √3 cp / 2)`;
    - `V₂` (`α₂ = ψ - 2π/3`): `num₂ = t (-cp/2 + √3 sp / 2)`, `den₂ = cd - t sd (-sp/2 - √3 cp / 2)`. -/
def tiltedNum0 (cp t : ℝ) : ℝ := t * cp
def tiltedDen0 (cd sd sp t : ℝ) : ℝ := cd - t * sd * sp

def tiltedNum1 (cp sp t : ℝ) : ℝ := t * (-cp / 2 - sq3 * sp / 2)
def tiltedDen1 (cd sd cp sp t : ℝ) : ℝ := cd - t * sd * (-sp / 2 + sq3 * cp / 2)

def tiltedNum2 (cp sp t : ℝ) : ℝ := t * (-cp / 2 + sq3 * sp / 2)
def tiltedDen2 (cd sd cp sp t : ℝ) : ℝ := cd - t * sd * (-sp / 2 - sq3 * cp / 2)

/-- **Theorem 4.1(1) (Equal Branch Values at the Origin `(δ, ψ) = (0, 0)`)**:
    At `(cd, sd) = (1, 0)` and `(cp, sp) = (1, 0)`, `tan φ₀ = t` and `tan φ₁ = tan φ₂ = -t/2`. -/
theorem tilted_branches_equal_at_origin (t : ℝ) :
    tiltedNum0 1 t / tiltedDen0 1 0 0 t = t ∧
    tiltedNum1 1 0 t / tiltedDen1 1 0 1 0 t = -t / 2 ∧
    tiltedNum2 1 0 t / tiltedDen2 1 0 1 0 t = -t / 2 := by
  unfold tiltedNum0 tiltedDen0 tiltedNum1 tiltedDen1 tiltedNum2 tiltedDen2
  refine ⟨by ring, by ring, by ring⟩

/-- First-order gradient vectors `∇W₁(0, 0, t)` and `∇W₂(0, 0, t)` at `(δ, ψ) = (0, 0)`:
    `∇W₁(0, 0, t) = (√3 t² / (t² + 4), 2√3 t / (t² + 4)) = -∇W₂(0, 0, t)`. -/
def gradW1_origin (t : ℝ) : ℝ × ℝ :=
  (sq3 * t ^ 2 / (t ^ 2 + 4), 2 * sq3 * t / (t ^ 2 + 4))

def gradW2_origin (t : ℝ) : ℝ × ℝ :=
  (-sq3 * t ^ 2 / (t ^ 2 + 4), -2 * sq3 * t / (t ^ 2 + 4))

/-- **Theorem 4.1(2) (Opposite Gradients and KKT / Farkas Stationarity at `(0, 0)`)**:
    1. Chain-rule derivation of `∇W₁(0,0,t)` and `∇W₂(0,0,t)` from `∂u/∂δ(0,α) = t² cos α sin α`,
       `∂u/∂α(0,α) = -t sin α`, and `1 / (1 + (-t/2)²) = 4 / (t² + 4)`;
    2. Exact opposite gradients `∇W₁(0,0,t) + ∇W₂(0,0,t) = (0, 0)`, so `(1/2)∇W₁ + (1/2)∇W₂ = (0, 0)`. -/
theorem tilted_opposite_gradients_and_kkt (t : ℝ) :
    (0 - (4 / (t ^ 2 + 4)) * (t ^ 2 * (-1 / 2) * (sq3 / 2)) = (gradW1_origin t).1 ∧
     0 - (4 / (t ^ 2 + 4)) * (-t * (sq3 / 2)) = (gradW1_origin t).2) ∧
    (0 - (4 / (t ^ 2 + 4)) * (t ^ 2 * (-1 / 2) * (-sq3 / 2)) = (gradW2_origin t).1 ∧
     0 - (4 / (t ^ 2 + 4)) * (-t * (-sq3 / 2)) = (gradW2_origin t).2) ∧
    ((1 / 2) * (gradW1_origin t).1 + (1 / 2) * (gradW2_origin t).1 = 0 ∧
     (1 / 2) * (gradW1_origin t).2 + (1 / 2) * (gradW2_origin t).2 = 0) := by
  unfold gradW1_origin gradW2_origin
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- **Theorem 4.1(3) (Strict First-Order V-Shaped Increase Transverse to the Crease)**:
    For any `t > 0` and any perturbation `(δ, ψ)` with `t δ + 2 ψ ≠ 0`, the directional derivative
    of `W = max(W₁, W₂)` at `(0, 0)` is strictly positive:
      `max(∇W₁ · (δ, ψ), ∇W₂ · (δ, ψ)) = (√3 t / (t² + 4)) |t δ + 2 ψ| > 0`. -/
theorem tilted_first_order_V_pos (t δ ψ : ℝ) (ht : 0 < t) (htrans : t * δ + 2 * ψ ≠ 0) :
    max ((gradW1_origin t).1 * δ + (gradW1_origin t).2 * ψ)
        ((gradW2_origin t).1 * δ + (gradW2_origin t).2 * ψ) =
      (sq3 * t / (t ^ 2 + 4)) * |t * δ + 2 * ψ| ∧
    0 < (sq3 * t / (t ^ 2 + 4)) * |t * δ + 2 * ψ| := by
  unfold gradW1_origin gradW2_origin
  have h_coeff_pos : 0 < sq3 * t / (t ^ 2 + 4) := by
    have h_num : 0 < sq3 * t := mul_pos sq3_pos ht
    have h_den : 0 < t ^ 2 + 4 := by positivity
    exact div_pos h_num h_den
  have h1 : (sq3 * t ^ 2 / (t ^ 2 + 4)) * δ + (2 * sq3 * t / (t ^ 2 + 4)) * ψ =
      (sq3 * t / (t ^ 2 + 4)) * (t * δ + 2 * ψ) := by ring
  have h2 : (-sq3 * t ^ 2 / (t ^ 2 + 4)) * δ + (-2 * sq3 * t / (t ^ 2 + 4)) * ψ =
      -((sq3 * t / (t ^ 2 + 4)) * (t * δ + 2 * ψ)) := by ring
  rw [h1, h2]
  constructor
  · rw [← abs_eq_max_neg, abs_mul, abs_of_pos h_coeff_pos]
  · exact mul_pos h_coeff_pos (abs_pos.mpr htrans)

/-- **Exact Equal-Meridian Rolling Curve Identity (Equation (27) / (28))**:
    For any `(cd, sd)` and `(cp, sp)` with `cp² + sp² = 1`, the cross-multiplied branch difference
    satisfies the exact factorization:
      `tiltedNum1 * tiltedDen2 - tiltedNum2 * tiltedDen1 = -(√3 / 2) t (2 cd sp + t sd)`.
    Hence `tan φ₁ = tan φ₂` (i.e., `W₁ = W₂`) holds identically along the rolling curve
    `2 cos δ sin ψ + t sin δ = 0` (`sin ψ = -(t/2) tan δ`). -/
theorem tilted_rolling_locus_factorization (cd sd cp sp t : ℝ)
    (h_unit_psi : cp ^ 2 + sp ^ 2 = 1) :
    tiltedNum1 cp sp t * tiltedDen2 cd sd cp sp t -
      tiltedNum2 cp sp t * tiltedDen1 cd sd cp sp t =
      -(sq3 / 2) * t * (2 * cd * sp + t * sd) := by
  unfold tiltedNum1 tiltedDen1 tiltedNum2 tiltedDen2
  linear_combination -(sq3 / 2) * t ^ 2 * sd * h_unit_psi

/-- **Exact Cancellation on the Rolling Curve (`tan φ₁ = tan φ₂ = -t / (2 cos δ cos ψ)`)**:
    Along the rolling curve `2 cd sp + t sd = 0` (with `cp² + sp² = 1`), both western vertices
    `V₁` and `V₂` satisfy the exact identity
      `2 cd cp * tiltedNum1 = -t * tiltedDen1`  and  `2 cd cp * tiltedNum2 = -t * tiltedDen2`,
    cancelling the `√3` factor identically. -/
theorem tilted_rolling_tan_phi12_exact (cd sd cp sp t : ℝ)
    (h_unit_psi : cp ^ 2 + sp ^ 2 = 1)
    (h_roll : 2 * cd * sp + t * sd = 0) :
    2 * cd * cp * tiltedNum1 cp sp t + t * tiltedDen1 cd sd cp sp t = 0 ∧
    2 * cd * cp * tiltedNum2 cp sp t + t * tiltedDen2 cd sd cp sp t = 0 := by
  unfold tiltedNum1 tiltedDen1 tiltedNum2 tiltedDen2
  constructor
  · linear_combination
      -cd * t * h_unit_psi + (-sq3 * cp * t / 2 + sp * t / 2) * h_roll
  · linear_combination
      -cd * t * h_unit_psi + (sq3 * cp * t / 2 + sp * t / 2) * h_roll

/-- **Exact Global Tangent Formula Along the Rolling Curve**:
    Along the rolling curve `2 cd sp + t sd = 0` (with `cd² + sd² = 1` and `cp² + sp² = 1`),
    the tangent of the total width `W = φ₀ - φ₁` simplifies to:
      `tan W(δ, ψ_roll(δ), t) = 3 t / ((2 - t²) cos δ cos ψ)`.
    Specifically, `(tiltedNum0 * (2 cd cp) - (-t) * tiltedDen0) * cd = 3 t (1 - sd²)` and
    `((2 cd cp) * tiltedDen0 + tiltedNum0 * (-t)) * cd = (2 - t²) (1 - sd²) cd cp`. -/
theorem tilted_rolling_tan_W_global_identity (cd sd cp sp t : ℝ)
    (h_unit_delta : cd ^ 2 + sd ^ 2 = 1)
    (h_unit_psi : cp ^ 2 + sp ^ 2 = 1)
    (h_roll : 2 * cd * sp + t * sd = 0) :
    (tiltedNum0 cp t * (2 * cd * cp) - (-t) * tiltedDen0 cd sd sp t) * cd =
      3 * t * (1 - sd ^ 2) ∧
    ((2 * cd * cp) * tiltedDen0 cd sd sp t + tiltedNum0 cp t * (-t)) * cd =
      (2 - t ^ 2) * (1 - sd ^ 2) * (cd * cp) ∧
    4 * (cd * cp) ^ 2 = 4 - (t ^ 2 + 4) * sd ^ 2 := by
  unfold tiltedNum0 tiltedDen0
  refine ⟨?_, ?_, ?_⟩
  · linear_combination
      3 * t * h_unit_delta + 2 * t * cd ^ 2 * h_unit_psi - t * cd * sp * h_roll
  · linear_combination
      2 * cd * cp * h_unit_delta - cd * cp * t * sd * h_roll
  · linear_combination
      4 * h_unit_delta + 4 * cd ^ 2 * h_unit_psi - (2 * cd * sp - sd * t) * h_roll

/-- **Theorem 4.1(4) (Exact Second-Order Quadratic Decrease of `W` Along the Rolling Crease)**:
    Adding the `δ²` coefficient of `φ₀(δ, -(t/2)δ, t)` (`-t(5t² - 4) / (8(t² + 1))`) and the `δ²`
    coefficient of `-φ₁(δ, ψ_roll(δ), t)` (`+t / 4`, obtained from `(4 / (t² + 4)) * (t(t² + 4) / 16)`)
    yields the exact quadratic crease coefficient `-3 t (t² - 2) / (8 (t² + 1))`, which is strictly
    negative for all `t > √2` (`t² > 2`, `θ > 90°`). -/
theorem tilted_crease_quadratic_coeff_neg (t : ℝ) (ht_pos : 0 < t) (ht_gt : 2 < t ^ 2) :
    -t * (5 * t ^ 2 - 4) / (8 * (t ^ 2 + 1)) +
      (4 / (t ^ 2 + 4)) * (t * (t ^ 2 + 4) / 16) =
      -3 * t * (t ^ 2 - 2) / (8 * (t ^ 2 + 1)) ∧
    -3 * t * (t ^ 2 - 2) / (8 * (t ^ 2 + 1)) < 0 := by
  have h_den1 : t ^ 2 + 1 ≠ 0 := by positivity
  have h_den4 : t ^ 2 + 4 ≠ 0 := by positivity
  constructor
  · field_simp [h_den1, h_den4]
    ring
  · have h_num_pos : 0 < 3 * t * (t ^ 2 - 2) :=
      mul_pos (mul_pos (by norm_num) ht_pos) (by linarith)
    have h_den_pos : 0 < 8 * (t ^ 2 + 1) := by positivity
    have h_quot_pos : 0 < 3 * t * (t ^ 2 - 2) / (8 * (t ^ 2 + 1)) := div_pos h_num_pos h_den_pos
    have h_eq : -3 * t * (t ^ 2 - 2) / (8 * (t ^ 2 + 1)) =
        -(3 * t * (t ^ 2 - 2) / (8 * (t ^ 2 + 1))) := by ring
    linarith

/-! ### Part 6: Theorem 5.1 — Upright Equatorial (`ψ = ±90°`) Anti-Optimality & Morse Saddle (Section 5) -/

/-- Numerator and denominator of `tan φ₁(δ, Δψ, t)` and `tan φ₂(δ, Δψ, t)` near the Upright
    Equatorial orientation `ψ = -90° + Δψ` (`α₁ = π/6 + Δψ`, `α₂ = 5π/6 + Δψ`),
    in terms of `(cd, sd) = (cos δ, sin δ)` and `(cp, sp) = (cos Δψ, sin Δψ)`:
    - `V₁`: `num₁ = t (√3 cp / 2 - sp / 2)`, `den₁ = cd - t sd (cp / 2 + √3 sp / 2)`;
    - `V₂`: `num₂ = t (-√3 cp / 2 - sp / 2)`, `den₂ = cd - t sd (cp / 2 - √3 sp / 2)`. -/
def uprightNum1 (cp sp t : ℝ) : ℝ := t * (sq3 * cp / 2 - sp / 2)
def uprightDen1 (cd sd cp sp t : ℝ) : ℝ := cd - t * sd * (cp / 2 + sq3 * sp / 2)

def uprightNum2 (cp sp t : ℝ) : ℝ := t * (-sq3 * cp / 2 - sp / 2)
def uprightDen2 (cd sd cp sp t : ℝ) : ℝ := cd - t * sd * (cp / 2 - sq3 * sp / 2)

/-- **Theorem 5.1(1a) (Exact Global Equatorial Derivative Identity at `δ = 0`, Equation (37))**:
    On the equator `δ = 0` (`cd = 1, sd = 0`), the numerator of `∂W_up(0, Δψ, t) / ∂(Δψ)` over
    the positive denominator `(1 + t² cos²(π/6 + Δψ))(1 + t² cos²(π/6 - Δψ))` simplifies identically
    to `-(√3 / 4) t sin(Δψ) [ (5 - 4 sin²(Δψ)) t² + 4 ]`, where `(5 - 4 sin²(Δψ)) t² + 4 ≥ t² + 4 > 0`. -/
theorem upright_equatorial_derivative_identity (cp sp t : ℝ)
    (h_unit : cp ^ 2 + sp ^ 2 = 1) :
    -t * (cp / 2 + sq3 * sp / 2) * (1 + t ^ 2 * (sq3 * cp / 2 + sp / 2) ^ 2) +
     t * (cp / 2 - sq3 * sp / 2) * (1 + t ^ 2 * (sq3 * cp / 2 - sp / 2) ^ 2) =
      -(sq3 * t * sp / 4) * ((5 - 4 * sp ^ 2) * t ^ 2 + 4) ∧
    (sp ≤ 1 ∧ -1 ≤ sp → t ^ 2 + 4 ≤ (5 - 4 * sp ^ 2) * t ^ 2 + 4) := by
  constructor
  · calc -t * (cp / 2 + sq3 * sp / 2) * (1 + t ^ 2 * (sq3 * cp / 2 + sp / 2) ^ 2) +
           t * (cp / 2 - sq3 * sp / 2) * (1 + t ^ 2 * (sq3 * cp / 2 - sp / 2) ^ 2)
      _ = -(sq3 * t * sp / 4) * ((5 - 4 * sp ^ 2) * t ^ 2 + 4) -
          (cp ^ 2 * sp * sq3 * t ^ 3 / 4) * (sq3 ^ 2 - 3) -
          (5 * sp * sq3 * t ^ 3 / 4) * (cp ^ 2 + sp ^ 2 - 1) := by ring
      _ = -(sq3 * t * sp / 4) * ((5 - 4 * sp ^ 2) * t ^ 2 + 4) -
          (cp ^ 2 * sp * sq3 * t ^ 3 / 4) * (3 - 3) -
          (5 * sp * sq3 * t ^ 3 / 4) * (cp ^ 2 + sp ^ 2 - 1) := by rw [sq3_sq]
      _ = -(sq3 * t * sp / 4) * ((5 - 4 * sp ^ 2) * t ^ 2 + 4) := by
          linear_combination -(5 * sp * sq3 * t ^ 3 / 4) * h_unit
  · intro hsp
    have hsp2 : sp ^ 2 ≤ 1 := by nlinarith [hsp.1, hsp.2]
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith

/-- **Theorem 5.1(1b) & (2) (Gradient and Hessian of `W_up(δ, Δψ, t)` at `(δ, Δψ) = (0, 0)`)**:
    At `(δ, Δψ) = (0, 0)`:
    1. `∂W_up/∂(Δψ)(0, 0, t) = 0` and `∂²W_up/∂(Δψ)²(0, 0, t) = -4√3 t (5t² + 4) / (3t² + 4)² < 0`
       (strict maximum of `W_up` and strict minimum of `θ` over equatorial spin);
    2. `∂W_up/∂δ(0, 0, t) = 2√3 t² / (3t² + 4) > 0` (non-stationary in latitude at `δ = 0`) and
       `∂²W_up/∂δ²(0, 0, t) = +4√3 t (5t² + 4) / (3t² + 4)² = -∂²W_up/∂(Δψ)²(0, 0, t)`. -/
def dW_up_ddelta_origin (t : ℝ) : ℝ := 2 * sq3 * t ^ 2 / (3 * t ^ 2 + 4)
def d2W_up_ddpsi2_origin (t : ℝ) : ℝ := -4 * sq3 * t * (5 * t ^ 2 + 4) / (3 * t ^ 2 + 4) ^ 2
def d2W_up_ddelta2_origin (t : ℝ) : ℝ := 4 * sq3 * t * (5 * t ^ 2 + 4) / (3 * t ^ 2 + 4) ^ 2

theorem upright_origin_grad_and_hessian (t : ℝ) (ht : 0 < t) :
    -(sq3 * t * (5 * t ^ 2 + 4) / 4) / ((3 * t ^ 2 + 4) / 4) ^ 2 = d2W_up_ddpsi2_origin t ∧
    d2W_up_ddpsi2_origin t < 0 ∧
    0 < dW_up_ddelta_origin t ∧
    d2W_up_ddelta2_origin t + d2W_up_ddpsi2_origin t = 0 := by
  unfold d2W_up_ddpsi2_origin dW_up_ddelta_origin d2W_up_ddelta2_origin
  have h_den : 3 * t ^ 2 + 4 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, by ring⟩
  · field_simp [h_den]
  · have h_5t2 : 0 < 5 * t ^ 2 + 4 := by positivity
    have h_num : 0 < 4 * sq3 * t * (5 * t ^ 2 + 4) :=
      mul_pos (mul_pos (mul_pos (by norm_num) sq3_pos) ht) h_5t2
    have h_den2 : 0 < (3 * t ^ 2 + 4) ^ 2 := by positivity
    have h_quot : 0 < 4 * sq3 * t * (5 * t ^ 2 + 4) / (3 * t ^ 2 + 4) ^ 2 := div_pos h_num h_den2
    have h_eq : -4 * sq3 * t * (5 * t ^ 2 + 4) / (3 * t ^ 2 + 4) ^ 2 =
        -(4 * sq3 * t * (5 * t ^ 2 + 4) / (3 * t ^ 2 + 4) ^ 2) := by ring
    linarith
  · have h_t2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have h_num : 0 < 2 * sq3 * t ^ 2 := mul_pos (mul_pos (by norm_num) sq3_pos) h_t2
    have h_den1 : 0 < 3 * t ^ 2 + 4 := by positivity
    exact div_pos h_num h_den1

/-- **Theorem 5.1(3) (Unconstrained Morse Saddle at `δ* = -arctan(t/2)` and Polar-Overhang Infeasibility)**:
    Along `Δψ = 0`, `∂W_up/∂δ(δ, 0, t) = 2√3 t (t cos δ + 2 sin δ) / ((2 cos δ - t sin δ)² + 3t²)`,
    which vanishes iff `2 sin δ* + t cos δ* = 0` (`δ* = -arctan(t/2) = -r`).
    At `(δ*, 0)` (where `cos δ* = 2 / S_4`, `sin δ* = -t / S_4` with `S_4 = √(t² + 4)`):
    1. The wide vertices `V₁, V₂` lie directly on the equator (`z₁ = z₂ = 0`);
    2. The Hessian `∇²W_up(δ*, 0, t)` is diagonal with opposite signs:
         `H_δδ = +√3 t √(t² + 4) / (2(t² + 1)) > 0`,
         `H_ψψ = -2√3 t / ((t² + 1) √(t² + 4)) < 0`,
         `det H = H_δδ * H_ψψ = -3 t² / (t² + 1)² < 0`;
    3. The southern apex `V₀(δ*, 0, t)` has first coordinate proportional to `2 - t²`, which is
       strictly negative for all `θ > 90°` (`t² > 2`), proving that `V₀` has crossed past the
       South Pole onto the antipodal meridian `φ = π`. -/
def H_dd_delta_star (t S4 : ℝ) : ℝ := sq3 * t * S4 / (2 * (t ^ 2 + 1))
def H_pp_delta_star (t S4 : ℝ) : ℝ := -2 * sq3 * t / ((t ^ 2 + 1) * S4)

theorem upright_morse_saddle_at_delta_star (t cd sd S4 : ℝ)
    (ht : 0 < t) (hS4_pos : 0 < S4)
    (hS4_sq : S4 ^ 2 = t ^ 2 + 4)
    (hcd : S4 * cd = 2)
    (hsd : S4 * sd = -t) :
    -- (1) Stationarity: t cos δ* + 2 sin δ* = 0 and wide vertices on equator (sin δ* + (t/2) cos δ* = 0)
    (t * cd + 2 * sd = 0 ∧ sd + (t / 2) * cd = 0) ∧
    -- (2) Exact evaluation of 2 cos δ* - t sin δ* = √(t² + 4) = S4
    (2 * cd - t * sd = S4) ∧
    -- (3) Exact Hessian entries H_δδ > 0, H_ψψ < 0, and negative determinant det H = -3t²/(t²+1)² < 0
    (2 * sq3 * t * (-t * sd + 2 * cd) / ((2 * cd - t * sd) ^ 2 + 3 * t ^ 2) = H_dd_delta_star t S4 ∧
     0 < H_dd_delta_star t S4 ∧
     H_pp_delta_star t S4 < 0 ∧
     H_dd_delta_star t S4 * H_pp_delta_star t S4 = -3 * t ^ 2 / (t ^ 2 + 1) ^ 2) ∧
    -- (4) Southern apex x-coordinate proportional to 2 - t² < 0 for t² > 2 (θ > 90°)
    (S4 * (cd + t * sd) = 2 - t ^ 2 ∧ (2 < t ^ 2 → cd + t * sd < 0)) := by
  have hS4_ne : S4 ≠ 0 := ne_of_gt hS4_pos
  have h_t2p1_ne : t ^ 2 + 1 ≠ 0 := by positivity
  have h_2cd_tsd : 2 * cd - t * sd = S4 := by
    apply mul_left_cancel₀ hS4_ne
    linear_combination 2 * hcd - t * hsd - hS4_sq
  refine ⟨⟨?_, ?_⟩, h_2cd_tsd, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply mul_left_cancel₀ hS4_ne
    linear_combination t * hcd + 2 * hsd
  · apply mul_left_cancel₀ hS4_ne
    linear_combination hsd + (t / 2) * hcd
  · unfold H_dd_delta_star
    rw [show -t * sd + 2 * cd = 2 * cd - t * sd by ring, h_2cd_tsd, hS4_sq]
    field_simp [h_t2p1_ne]
    ring
  · unfold H_dd_delta_star
    have h_num : 0 < sq3 * t * S4 := mul_pos (mul_pos sq3_pos ht) hS4_pos
    have h_den : 0 < 2 * (t ^ 2 + 1) := by positivity
    exact div_pos h_num h_den
  · unfold H_pp_delta_star
    have h_num : 0 < 2 * sq3 * t := mul_pos (mul_pos (by norm_num) sq3_pos) ht
    have h_den : 0 < (t ^ 2 + 1) * S4 := mul_pos (by positivity) hS4_pos
    have h_quot : 0 < 2 * sq3 * t / ((t ^ 2 + 1) * S4) := div_pos h_num h_den
    have h_eq : -2 * sq3 * t / ((t ^ 2 + 1) * S4) = -(2 * sq3 * t / ((t ^ 2 + 1) * S4)) := by ring
    linarith
  · unfold H_dd_delta_star H_pp_delta_star
    have h_det_eq : (sq3 * t * S4 / (2 * (t ^ 2 + 1))) * (-2 * sq3 * t / ((t ^ 2 + 1) * S4)) =
        -(sq3 ^ 2) * (t ^ 2 * S4 / ((t ^ 2 + 1) ^ 2 * S4)) := by
      field_simp
    rw [h_det_eq, sq3_sq]
    field_simp [h_t2p1_ne, hS4_ne]
  · linear_combination hcd + t * hsd
  · intro ht2
    have h_prod : S4 * (cd + t * sd) = 2 - t ^ 2 := by linear_combination hcd + t * hsd
    by_contra hge
    push_neg at hge
    have h_nonneg : 0 ≤ S4 * (cd + t * sd) := mul_nonneg (le_of_lt hS4_pos) hge
    linarith

end

end SphereTriangles
