/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Exact algebraic definition and formal verification of the optimal C_{3h} / K_{2,3}
bipyramid configuration of 5 congruent equilateral spherical triangles on S² at:
  cos(θ*) = -1/7,  cos(a*) = -1/8,  R* = π/3 (cos R* = 1/2).
All 15 vertex coordinates lie in the quadratic field ℚ(√3).
-/

module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic

@[expose] public section

namespace SphereTriangles

noncomputable section

/-- The quadratic field element √3. -/
def sq3 : ℝ := Real.sqrt (Nat.cast 3)

theorem sq3_sq : sq3 ^ 2 = 3 := by
  unfold sq3
  norm_num

theorem sq3_pos : 0 < sq3 := by
  unfold sq3
  positivity

/-- At the optimal angle θ* = arccos(-1/7), the negative cosine is 1/7
    and the spherical edge cosine is cos(a*) = cos(θ*) / (1 - cos(θ*)) = -1/8. -/
def optimalNegCosTheta : ℝ := (1 : ℝ) / (Nat.cast 7 : ℝ)
def optimalCosTheta : ℝ := -(1 : ℝ) / (Nat.cast 7 : ℝ)
def optimalCosEdge : ℝ := -(1 : ℝ) / (Nat.cast 8 : ℝ)

/-- North polar triangle T_N (centred at (0, 0, 1), colatitude R = 60°). -/
def v_TN : Fin 3 → Vec3
  | ⟨0, _⟩ => ![ 3 / 4,  sq3 / 4, 1 / 2]
  | ⟨1, _⟩ => ![-3 / 4,  sq3 / 4, 1 / 2]
  | ⟨2, _⟩ => ![     0, -sq3 / 2, 1 / 2]

/-- South polar triangle T_S (centred at (0, 0, -1), mirror image of T_N across z = 0
    with positive orientation). -/
def v_TS : Fin 3 → Vec3
  | ⟨0, _⟩ => ![ 3 / 4,  sq3 / 4, -1 / 2]
  | ⟨1, _⟩ => ![     0, -sq3 / 2, -1 / 2]
  | ⟨2, _⟩ => ![-3 / 4,  sq3 / 4, -1 / 2]

/-- Equatorial triangle E₀ (centred at (1, 0, 0) with spin γ = 90°). -/
def v_E0 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![1 / 2,  sq3 / 2,      0]
  | ⟨1, _⟩ => ![1 / 2, -sq3 / 4,  3 / 4]
  | ⟨2, _⟩ => ![1 / 2, -sq3 / 4, -3 / 4]

/-- Equatorial triangle E₁ = R_z(120°) E₀ (centred at (-1/2, √3/2, 0)). -/
def v_E1 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![-1,           0,      0]
  | ⟨1, _⟩ => ![ 1 / 8,  3 * sq3 / 8,  3 / 4]
  | ⟨2, _⟩ => ![ 1 / 8,  3 * sq3 / 8, -3 / 4]

/-- Equatorial triangle E₂ = R_z(240°) E₀ (centred at (-1/2, -√3/2, 0)). -/
def v_E2 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![ 1 / 2, -sq3 / 2,      0]
  | ⟨1, _⟩ => ![-5 / 8, -sq3 / 8,  3 / 4]
  | ⟨2, _⟩ => ![-5 / 8, -sq3 / 8, -3 / 4]

/-! ### Construction of the 5 SphericalTriangles -/

def T_N : SphericalTriangle where
  v := v_TN
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_TN dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try nlinarith [sq3_sq]
    }
  pos_oriented := by
    have h : det3 (v_TN 0) (v_TN 1) (v_TN 2) = 9 * sq3 / 16 := by
      unfold v_TN det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [h]
    linarith [sq3_pos]

def T_S : SphericalTriangle where
  v := v_TS
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_TS dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try nlinarith [sq3_sq]
    }
  pos_oriented := by
    have h : det3 (v_TS 0) (v_TS 1) (v_TS 2) = 9 * sq3 / 16 := by
      unfold v_TS det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [h]
    linarith [sq3_pos]

def E_0 : SphericalTriangle where
  v := v_E0
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_E0 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try nlinarith [sq3_sq]
    }
  pos_oriented := by
    have h : det3 (v_E0 0) (v_E0 1) (v_E0 2) = 9 * sq3 / 16 := by
      unfold v_E0 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [h]
    linarith [sq3_pos]

def E_1 : SphericalTriangle where
  v := v_E1
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_E1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try nlinarith [sq3_sq]
    }
  pos_oriented := by
    have h : det3 (v_E1 0) (v_E1 1) (v_E1 2) = 9 * sq3 / 16 := by
      unfold v_E1 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [h]
    linarith [sq3_pos]

def E_2 : SphericalTriangle where
  v := v_E2
  unit_vertices := by
    intro k
    fin_cases k <;> {
      unfold v_E2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try nlinarith [sq3_sq]
    }
  pos_oriented := by
    have h : det3 (v_E2 0) (v_E2 1) (v_E2 2) = 9 * sq3 / 16 := by
      unfold v_E2 det3 dot cross
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [h]
    linarith [sq3_pos]

/-- The indexed family of 5 triangles (T_N, T_S, E_0, E_1, E_2). -/
def optimalTriangles : Fin 5 → SphericalTriangle
  | ⟨0, _⟩ => T_N
  | ⟨1, _⟩ => T_S
  | ⟨2, _⟩ => E_0
  | ⟨3, _⟩ => E_1
  | ⟨4, _⟩ => E_2

/-! ### Equilaterality with cos(a*) = -1/8 -/

theorem T_N_equilateral : T_N.IsEquilateralWithEdgeCos optimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos T_N v_TN optimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by nlinarith [sq3_sq], by nlinarith [sq3_sq], by nlinarith [sq3_sq]⟩

theorem T_S_equilateral : T_S.IsEquilateralWithEdgeCos optimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos T_S v_TS optimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by nlinarith [sq3_sq], by nlinarith [sq3_sq], by nlinarith [sq3_sq]⟩

theorem E_0_equilateral : E_0.IsEquilateralWithEdgeCos optimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos E_0 v_E0 optimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by nlinarith [sq3_sq], by nlinarith [sq3_sq], by nlinarith [sq3_sq]⟩

theorem E_1_equilateral : E_1.IsEquilateralWithEdgeCos optimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos E_1 v_E1 optimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by nlinarith [sq3_sq], by nlinarith [sq3_sq], by nlinarith [sq3_sq]⟩

theorem E_2_equilateral : E_2.IsEquilateralWithEdgeCos optimalCosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos E_2 v_E2 optimalCosEdge dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by nlinarith [sq3_sq], by nlinarith [sq3_sq], by nlinarith [sq3_sq]⟩

theorem optimalTriangles_equilateral (i : Fin 5) :
    (optimalTriangles i).IsEquilateralWithEdgeCos optimalCosEdge := by
  fin_cases i
  · exact T_N_equilateral
  · exact T_S_equilateral
  · exact E_0_equilateral
  · exact E_1_equilateral
  · exact E_2_equilateral

/-! ### Pairwise Interior Disjointness (All 10 Pairs) -/

/-- Table of separating edge indices `(i, j, owner_is_i, edge_index)` certifying that the
    9 polar-equatorial and equatorial-equatorial pairs have disjoint interiors via
    `disjoint_of_edge_separates` (while `(T_N, T_S)` is separated by the equatorial plane `z = 0`,
    proporitional to `T_N.edgeNormal 0 + T_N.edgeNormal 1 + T_N.edgeNormal 2`). -/
def optimalSeparatingEdges : List (Fin 5 × Fin 5 × Bool × Fin 3) :=
  [ (0, 2, true,  1), -- (T_N, E_0) via T_N edge 1 (active contact)
    (0, 3, true,  2), -- (T_N, E_1) via T_N edge 2 (active contact)
    (0, 4, true,  0), -- (T_N, E_2) via T_N edge 0 (active contact)
    (1, 2, true,  2), -- (T_S, E_0) via T_S edge 2 (active contact)
    (1, 3, true,  1), -- (T_S, E_1) via T_S edge 1 (active contact)
    (1, 4, true,  0), -- (T_S, E_2) via T_S edge 0 (active contact)
    (2, 3, false, 0), -- (E_0, E_1) via E_1 edge 0 (gap 19.1066°)
    (3, 4, false, 0), -- (E_1, E_2) via E_2 edge 0 (gap 19.1066°)
    (2, 4, true,  0)  -- (E_0, E_2) via E_0 edge 0 (gap 19.1066°)
  ]

theorem disjoint_TN_TS : DisjointInteriors T_N T_S := by
  apply disjoint_of_plane_separates T_N T_S ![0, 0, 1]
  · intro i
    fin_cases i <;> {
      unfold T_N v_TN dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    }
  · intro j
    fin_cases j <;> {
      unfold T_S v_TS dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      norm_num
    }

theorem disjoint_TN_E0 : DisjointInteriors T_N E_0 := by
  apply disjoint_of_edge_separates T_N E_0 1
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold T_N E_0 v_TN v_E0 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    try linarith [sq3_pos]
  }

theorem disjoint_TN_E1 : DisjointInteriors T_N E_1 := by
  apply disjoint_of_edge_separates T_N E_1 2
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold T_N E_1 v_TN v_E1 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    try linarith [sq3_pos]
  }

theorem disjoint_TN_E2 : DisjointInteriors T_N E_2 := by
  apply disjoint_of_edge_separates T_N E_2 0
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold T_N E_2 v_TN v_E2 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    try linarith [sq3_pos]
  }

theorem disjoint_TS_E0 : DisjointInteriors T_S E_0 := by
  apply disjoint_of_edge_separates T_S E_0 2
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold T_S E_0 v_TS v_E0 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    try linarith [sq3_pos]
  }

theorem disjoint_TS_E1 : DisjointInteriors T_S E_1 := by
  apply disjoint_of_edge_separates T_S E_1 1
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold T_S E_1 v_TS v_E1 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    try linarith [sq3_pos]
  }

theorem disjoint_TS_E2 : DisjointInteriors T_S E_2 := by
  apply disjoint_of_edge_separates T_S E_2 0
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold T_S E_2 v_TS v_E2 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    try linarith [sq3_pos]
  }

theorem disjoint_E0_E1 : DisjointInteriors E_0 E_1 := by
  apply DisjointInteriors.symm
  apply disjoint_of_edge_separates E_1 E_0 0
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold E_1 E_0 v_E1 v_E0 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith [sq3_pos]
  }

theorem disjoint_E0_E2 : DisjointInteriors E_0 E_2 := by
  apply disjoint_of_edge_separates E_0 E_2 0
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold E_0 E_2 v_E0 v_E2 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith [sq3_pos]
  }

theorem disjoint_E1_E2 : DisjointInteriors E_1 E_2 := by
  apply DisjointInteriors.symm
  apply disjoint_of_edge_separates E_2 E_1 0
  intro j
  fin_cases j <;> {
    simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
      SphericalTriangle.edgeNormal_two]
    unfold E_2 E_1 v_E2 v_E1 dot cross
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith [sq3_pos]
  }

theorem optimalTriangles_pairwise_disjoint (i j : Fin 5) (hij : i ≠ j) :
    DisjointInteriors (optimalTriangles i) (optimalTriangles j) := by
  fin_cases i <;> fin_cases j
  · contradiction
  · exact disjoint_TN_TS
  · exact disjoint_TN_E0
  · exact disjoint_TN_E1
  · exact disjoint_TN_E2
  · exact disjoint_TN_TS.symm
  · contradiction
  · exact disjoint_TS_E0
  · exact disjoint_TS_E1
  · exact disjoint_TS_E2
  · exact disjoint_TN_E0.symm
  · exact disjoint_TS_E0.symm
  · contradiction
  · exact disjoint_E0_E1
  · exact disjoint_E0_E2
  · exact disjoint_TN_E1.symm
  · exact disjoint_TS_E1.symm
  · exact disjoint_E0_E1.symm
  · contradiction
  · exact disjoint_E1_E2
  · exact disjoint_TN_E2.symm
  · exact disjoint_TS_E2.symm
  · exact disjoint_E0_E2.symm
  · exact disjoint_E1_E2.symm
  · contradiction

/-- **Theorem (Layer 1 — Exact Algebraic Certificate in ℚ(√3))**:
    The explicit C_{3h} / K_{2,3} bipyramid configuration `v_TN, v_TS, v_E0, v_E1, v_E2`
    forms a valid packing of 5 congruent equilateral spherical triangles on S² with
    edge cosine `cos(a*) = -1/8` and vertex angle `cos(θ*) = -1/7`. -/
def optimalK23Packing : FiveTrianglePacking optimalCosEdge where
  triangles := optimalTriangles
  equilateral := optimalTriangles_equilateral
  pairwise_disjoint := optimalTriangles_pairwise_disjoint

end

end SphereTriangles
