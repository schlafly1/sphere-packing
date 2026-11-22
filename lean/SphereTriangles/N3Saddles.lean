/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Saddle-point theorems for the two tilted-equatorial N = 3 configurations
(Saddle 1, the Cₛ mountain pass between Class I and Class II, and Saddle 2,
the C₃ₕ equatorial turbine). The packing problem is θ*(3) = max_q θ_max(q),
where q is an arrangement of three poses and θ_max(q) is the largest common
vertex angle at which the three equilateral triangles still have pairwise
disjoint open interiors. A saddle of this (nonsmooth, max-min) size function
is a first-order stationary arrangement that is neither a local maximum nor
a local minimum of θ_max.

American spelling (center, formalization) is used throughout.
-/

module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic
public import SphereTriangles.N3Optimal
public meta import SphereTriangles.N3Optimal
public import Mathlib.Analysis.Calculus.Deriv.Mul
public meta import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public meta import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public meta import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace SphereTriangles

noncomputable section

/-! ### Size, arrangements, and the meaning of a saddle -/

/-- On the interval `θ ∈ (90°, 120°]` the map `c ↦ c / (1 - c)` sending a vertex-angle
    cosine to the corresponding edge cosine is strictly increasing. Consequently a
    strictly smaller edge cosine is a strictly larger packing size. -/
theorem cosEdgeParam_strictMono {c₁ c₂ : ℝ}
    (hc₁ : c₁ < 1) (hc₂ : c₂ < 1) (h : c₁ < c₂) :
    cosEdgeParam c₁ < cosEdgeParam c₂ := by
  unfold cosEdgeParam
  have hden₁ : 0 < 1 - c₁ := sub_pos.mpr hc₁
  have hden₂ : 0 < 1 - c₂ := sub_pos.mpr hc₂
  rw [div_lt_div_iff₀ hden₁ hden₂]
  linarith

/-- A nonzero vector whose inner products with every edge normal of `T` are
    strictly positive can be rescaled to a point of `T.openInterior`. -/
def smulVec (r : ℝ) (w : Vec3) : Vec3 := fun i => r * w i

theorem dot_smulVec_right (r : ℝ) (u w : Vec3) :
    dot u (smulVec r w) = r * dot u w := by
  unfold dot smulVec
  ring

theorem dot_smulVec_self (r : ℝ) (w : Vec3) :
    dot (smulVec r w) (smulVec r w) = r ^ 2 * dot w w := by
  unfold dot smulVec
  ring

theorem dot_self_pos_of_ne_zero {w : Vec3} (hw : w ≠ 0) : 0 < dot w w := by
  unfold dot
  have : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hw
    ext i
    fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases this with h0 | h1 | h2
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (w 1), sq_nonneg (w 2)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (w 0), sq_nonneg (w 2)]
  · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (w 0), sq_nonneg (w 1)]

/-- If a single nonzero vector lies in both (unnormalized) positive cones, the
    two open interiors intersect. -/
theorem not_disjoint_of_pos_vector
    (T₁ T₂ : SphericalTriangle) (w : Vec3)
    (hw : w ≠ 0)
    (h₁ : ∀ k : Fin 3, 0 < dot (T₁.edgeNormal k) w)
    (h₂ : ∀ k : Fin 3, 0 < dot (T₂.edgeNormal k) w) :
    ¬ DisjointInteriors T₁ T₂ := by
  have hww : 0 < dot w w := dot_self_pos_of_ne_zero hw
  let r : ℝ := (Real.sqrt (dot w w))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hww)
  have hr_sq : r ^ 2 * dot w w = 1 := by
    unfold r
    have hs : 0 < Real.sqrt (dot w w) := Real.sqrt_pos.mpr hww
    field_simp [Real.sq_sqrt (le_of_lt hww)]
    exact (Real.sq_sqrt (le_of_lt hww)).symm
  let p : Vec3 := smulVec r w
  have hp_unit : dot p p = 1 := by
    simpa [p, dot_smulVec_self] using hr_sq
  have hp₁ : p ∈ T₁.openInterior := by
    refine ⟨hp_unit, ?_⟩
    intro k
    have := mul_pos hr_pos (h₁ k)
    simpa [p, dot_smulVec_right] using this
  have hp₂ : p ∈ T₂.openInterior := by
    refine ⟨hp_unit, ?_⟩
    intro k
    have := mul_pos hr_pos (h₂ k)
    simpa [p, dot_smulVec_right] using this
  intro hdisj
  exact (Set.disjoint_left.mp hdisj) hp₁ hp₂

/-! ### Saddle 2: exact `C_{3h}` turbine packing at `cos a = (1 - √33)/16` -/

/-- Radial factor of the vertical-edge vertices: `ρ = (√33 - 1)/8 = -2 cos a₂`. -/
def saddle2Rho : ℝ := (sq33 - 1) / 8

/-- Height of the vertical-edge vertices: `z = √((15 + √33)/32)`. -/
def saddle2Z : ℝ := Real.sqrt ((15 + sq33) / 32)

theorem sq33_gt_one : (1 : ℝ) < sq33 := by
  have h : Real.sqrt 1 < Real.sqrt 33 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa [sq33, Real.sqrt_one] using h

theorem saddle2Rho_pos : 0 < saddle2Rho := by
  unfold saddle2Rho
  have : 0 < sq33 - 1 := sub_pos.mpr sq33_gt_one
  exact div_pos this (by norm_num)

theorem saddle2Z_nonneg_arg : 0 ≤ (15 + sq33) / 32 := by
  have : 0 ≤ 15 + sq33 := add_nonneg (by norm_num) (le_of_lt sq33_pos)
  exact div_nonneg this (by norm_num)

theorem saddle2Z_arg_pos : 0 < (15 + sq33) / 32 :=
  div_pos (add_pos_of_nonneg_of_pos (by norm_num) sq33_pos) (by norm_num)

theorem saddle2Z_pos : 0 < saddle2Z := by
  unfold saddle2Z
  exact Real.sqrt_pos.mpr saddle2Z_arg_pos

theorem saddle2Z_sq : saddle2Z ^ 2 = (15 + sq33) / 32 := by
  unfold saddle2Z
  exact Real.sq_sqrt saddle2Z_nonneg_arg

theorem saddle2Rho_sq : saddle2Rho ^ 2 = (17 - sq33) / 32 := by
  unfold saddle2Rho
  have h8 : (8 : ℝ) ≠ 0 := by norm_num
  field_simp [h8]
  try ring_nf
  rw [sq33_sq]
  ring

theorem saddle2Rho_sq_add_Z_sq : saddle2Rho ^ 2 + saddle2Z ^ 2 = 1 := by
  rw [saddle2Rho_sq, saddle2Z_sq]
  ring

theorem saddle2Rho_eq_neg_two_cosEdge : saddle2Rho = -2 * saddle2CosEdge := by
  unfold saddle2Rho saddle2CosEdge
  ring

theorem saddle2_two_rho_sq_sub_one : 2 * saddle2Rho ^ 2 - 1 = saddle2CosEdge := by
  rw [saddle2Rho_sq]
  unfold saddle2CosEdge
  have h16 : (16 : ℝ) ≠ 0 := by norm_num
  field_simp [h16]
  try ring
  try (ring_nf; field_simp; ring)

/-- Vertices of the reference turbine triangle `T₂`: equatorial apex at `(1, 0, 0)`
    and vertical edge at azimuth `-120°`. -/
def v_S2T2 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![-saddle2Rho / 2, -saddle2Rho * sq3 / 2,  saddle2Z]
  | ⟨2, _⟩ => ![-saddle2Rho / 2, -saddle2Rho * sq3 / 2, -saddle2Z]

/-- `T₀ = R_z(120°) T₂`: equatorial apex at azimuth `120°`, vertical edge at azimuth `0°`. -/
def v_S2T0 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![-1 / 2, sq3 / 2, 0]
  | ⟨1, _⟩ => ![saddle2Rho, 0,  saddle2Z]
  | ⟨2, _⟩ => ![saddle2Rho, 0, -saddle2Z]

/-- `T₁ = R_z(240°) T₂`: equatorial apex at azimuth `240°`, vertical edge at azimuth `120°`. -/
def v_S2T1 : Fin 3 → Vec3
  | ⟨0, _⟩ => ![-1 / 2, -sq3 / 2, 0]
  | ⟨1, _⟩ => ![-saddle2Rho / 2, saddle2Rho * sq3 / 2,  saddle2Z]
  | ⟨2, _⟩ => ![-saddle2Rho / 2, saddle2Rho * sq3 / 2, -saddle2Z]

theorem s2T2_unit (k : Fin 3) : dot (v_S2T2 k) (v_S2T2 k) = 1 := by
  fin_cases k
  · unfold v_S2T2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · unfold v_S2T2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring_nf
    rw [sq3_sq]
    ring_nf
    linarith [saddle2Rho_sq_add_Z_sq]
  · unfold v_S2T2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring_nf
    rw [sq3_sq]
    ring_nf
    linarith [saddle2Rho_sq_add_Z_sq]

theorem s2T0_unit (k : Fin 3) : dot (v_S2T0 k) (v_S2T0 k) = 1 := by
  fin_cases k
  · unfold v_S2T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination (1 / 4) * sq3_sq
  · unfold v_S2T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    convert saddle2Rho_sq_add_Z_sq using 1
    ring
  · unfold v_S2T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    convert saddle2Rho_sq_add_Z_sq using 1
    ring

theorem s2T1_unit (k : Fin 3) : dot (v_S2T1 k) (v_S2T1 k) = 1 := by
  fin_cases k
  · unfold v_S2T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination (1 / 4) * sq3_sq
  · unfold v_S2T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring_nf
    rw [sq3_sq]
    ring_nf
    linarith [saddle2Rho_sq_add_Z_sq]
  · unfold v_S2T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring_nf
    rw [sq3_sq]
    ring_nf
    linarith [saddle2Rho_sq_add_Z_sq]

theorem s2T2_det : det3 (v_S2T2 0) (v_S2T2 1) (v_S2T2 2) = saddle2Rho * saddle2Z * sq3 := by
  unfold v_S2T2 det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s2T0_det : det3 (v_S2T0 0) (v_S2T0 1) (v_S2T0 2) = saddle2Rho * saddle2Z * sq3 := by
  unfold v_S2T0 det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s2T1_det : det3 (v_S2T1 0) (v_S2T1 1) (v_S2T1 2) = saddle2Rho * saddle2Z * sq3 := by
  unfold v_S2T1 det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s2_det_pos : 0 < saddle2Rho * saddle2Z * sq3 :=
  mul_pos (mul_pos saddle2Rho_pos saddle2Z_pos) sq3_pos

def S2T2 : SphericalTriangle where
  v := v_S2T2
  unit_vertices := s2T2_unit
  pos_oriented := by rw [s2T2_det]; exact s2_det_pos

def S2T0 : SphericalTriangle where
  v := v_S2T0
  unit_vertices := s2T0_unit
  pos_oriented := by rw [s2T0_det]; exact s2_det_pos

def S2T1 : SphericalTriangle where
  v := v_S2T1
  unit_vertices := s2T1_unit
  pos_oriented := by rw [s2T1_det]; exact s2_det_pos

theorem neg_half_rho : -saddle2Rho / 2 = saddle2CosEdge := by
  unfold saddle2CosEdge saddle2Rho
  ring

theorem S2T2_equilateral : S2T2.IsEquilateralWithEdgeCos saddle2CosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos S2T2 v_S2T2 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨neg_half_rho, ?_, neg_half_rho⟩
  · -- two vertical vertices: ρ² - z² = 2ρ² - 1 = cos a
    have h : saddle2Rho ^ 2 - saddle2Z ^ 2 = 2 * saddle2Rho ^ 2 - 1 := by
      linarith [saddle2Rho_sq_add_Z_sq]
    ring_nf
    rw [sq3_sq]
    ring_nf
    linarith [h, saddle2_two_rho_sq_sub_one]

theorem S2T0_equilateral : S2T0.IsEquilateralWithEdgeCos saddle2CosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos S2T0 v_S2T0 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨?_, ?_, ?_⟩
  · convert neg_half_rho using 1; ring
  · have h : saddle2Rho ^ 2 - saddle2Z ^ 2 = 2 * saddle2Rho ^ 2 - 1 := by
      linarith [saddle2Rho_sq_add_Z_sq]
    linarith [h, saddle2_two_rho_sq_sub_one]
  · convert neg_half_rho using 1; ring

theorem S2T1_equilateral : S2T1.IsEquilateralWithEdgeCos saddle2CosEdge := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos S2T1 v_S2T1 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨?_, ?_, ?_⟩
  · ring_nf
    rw [sq3_sq]
    ring_nf
    linarith [neg_half_rho]
  · have h : saddle2Rho ^ 2 * (1 / 4) + (saddle2Rho * sq3 / 2) ^ 2 - saddle2Z ^ 2 =
        saddle2Rho ^ 2 - saddle2Z ^ 2 := by
      ring_nf; rw [sq3_sq]; ring
    have h2 : saddle2Rho ^ 2 - saddle2Z ^ 2 = 2 * saddle2Rho ^ 2 - 1 := by
      linarith [saddle2Rho_sq_add_Z_sq]
    linarith [h, h2, saddle2_two_rho_sq_sub_one]
  · ring_nf
    rw [sq3_sq]
    ring_nf
    linarith [neg_half_rho]

/-- The vertical-edge normal of `T₀` is `(0, 2 ρ z, 0)`, pointing into the `y ≥ 0`
    lune. Every vertex of `T₂` has `y ≤ 0`, so this normal separates the pair. -/
theorem S2T0_verticalNormal :
    S2T0.edgeNormal 0 = ![0, 2 * saddle2Rho * saddle2Z, 0] := by
  unfold S2T0 v_S2T0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  repeat' (first | constructor | ring | rfl)

theorem disjoint_S2T0_S2T2 : DisjointInteriors S2T0 S2T2 := by
  apply disjoint_of_edge_separates S2T0 S2T2 0
  intro j
  fin_cases j
  · -- T₂ apex (1, 0, 0): y = 0
    change dot (S2T0.edgeNormal 0) (S2T2.v 0) ≤ 0
    have h : dot (S2T0.edgeNormal 0) (S2T2.v 0) = 0 := by
      rw [S2T0_verticalNormal]
      unfold S2T2 v_S2T2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith
  · -- T₂ north vertical vertex: y = -ρ √3 / 2 < 0
    change dot (S2T0.edgeNormal 0) (S2T2.v 1) ≤ 0
    have h : dot (S2T0.edgeNormal 0) (S2T2.v 1) =
        -saddle2Rho * saddle2Z * sq3 * saddle2Rho := by
      rw [S2T0_verticalNormal]
      unfold S2T2 v_S2T2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring
    have : 0 ≤ saddle2Rho * saddle2Z * sq3 * saddle2Rho :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt saddle2Rho_pos)
        (le_of_lt saddle2Z_pos)) (le_of_lt sq3_pos)) (le_of_lt saddle2Rho_pos)
    linarith
  · change dot (S2T0.edgeNormal 0) (S2T2.v 2) ≤ 0
    have h : dot (S2T0.edgeNormal 0) (S2T2.v 2) =
        -saddle2Rho * saddle2Z * sq3 * saddle2Rho := by
      rw [S2T0_verticalNormal]
      unfold S2T2 v_S2T2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring
    have : 0 ≤ saddle2Rho * saddle2Z * sq3 * saddle2Rho :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt saddle2Rho_pos)
        (le_of_lt saddle2Z_pos)) (le_of_lt sq3_pos)) (le_of_lt saddle2Rho_pos)
    linarith

/-- Vertical-edge normal of `T₁`: the 120° meridian, pointing into T₁. -/
theorem S2T1_verticalNormal :
    S2T1.edgeNormal 0 =
      ![ -saddle2Rho * saddle2Z * sq3, -saddle2Rho * saddle2Z, 0] := by
  unfold S2T1 v_S2T1
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  repeat' (first | constructor | ring | rfl)

theorem disjoint_S2T1_S2T0 : DisjointInteriors S2T1 S2T0 := by
  apply disjoint_of_edge_separates S2T1 S2T0 0
  intro j
  have hpos : 0 ≤ saddle2Rho * saddle2Z :=
    mul_nonneg (le_of_lt saddle2Rho_pos) (le_of_lt saddle2Z_pos)
  fin_cases j
  · -- T₀ apex lies on the 120° meridian (the vertical edge of T₁)
    change dot (S2T1.edgeNormal 0) (S2T0.v 0) ≤ 0
    have h : dot (S2T1.edgeNormal 0) (S2T0.v 0) = 0 := by
      rw [S2T1_verticalNormal]
      unfold S2T0 v_S2T0 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf
      try rw [sq3_sq]
      try ring
    linarith
  · change dot (S2T1.edgeNormal 0) (S2T0.v 1) ≤ 0
    have h : dot (S2T1.edgeNormal 0) (S2T0.v 1) =
        -saddle2Rho * saddle2Z * sq3 * saddle2Rho := by
      rw [S2T1_verticalNormal]
      unfold S2T0 v_S2T0 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring
    have : 0 ≤ saddle2Rho * saddle2Z * sq3 * saddle2Rho :=
      mul_nonneg (mul_nonneg hpos (le_of_lt sq3_pos)) (le_of_lt saddle2Rho_pos)
    linarith
  · change dot (S2T1.edgeNormal 0) (S2T0.v 2) ≤ 0
    have h : dot (S2T1.edgeNormal 0) (S2T0.v 2) =
        -saddle2Rho * saddle2Z * sq3 * saddle2Rho := by
      rw [S2T1_verticalNormal]
      unfold S2T0 v_S2T0 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring
    have : 0 ≤ saddle2Rho * saddle2Z * sq3 * saddle2Rho :=
      mul_nonneg (mul_nonneg hpos (le_of_lt sq3_pos)) (le_of_lt saddle2Rho_pos)
    linarith

theorem S2T2_verticalNormal :
    S2T2.edgeNormal 0 =
      ![saddle2Rho * saddle2Z * sq3, -saddle2Rho * saddle2Z, 0] := by
  unfold S2T2 v_S2T2
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  repeat' (first | constructor | ring | rfl)

theorem disjoint_S2T2_S2T1 : DisjointInteriors S2T2 S2T1 := by
  apply disjoint_of_edge_separates S2T2 S2T1 0
  intro j
  have hpos : 0 ≤ saddle2Rho * saddle2Z :=
    mul_nonneg (le_of_lt saddle2Rho_pos) (le_of_lt saddle2Z_pos)
  fin_cases j
  · change dot (S2T2.edgeNormal 0) (S2T1.v 0) ≤ 0
    have h : dot (S2T2.edgeNormal 0) (S2T1.v 0) = 0 := by
      rw [S2T2_verticalNormal]
      unfold S2T1 v_S2T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf
      try rw [sq3_sq]
      try ring
    linarith
  · change dot (S2T2.edgeNormal 0) (S2T1.v 1) ≤ 0
    have h : dot (S2T2.edgeNormal 0) (S2T1.v 1) =
        -saddle2Rho * saddle2Z * sq3 * saddle2Rho := by
      rw [S2T2_verticalNormal]
      unfold S2T1 v_S2T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf
      try rw [sq3_sq]
      try ring
    have : 0 ≤ saddle2Rho * saddle2Z * sq3 * saddle2Rho :=
      mul_nonneg (mul_nonneg hpos (le_of_lt sq3_pos)) (le_of_lt saddle2Rho_pos)
    linarith
  · change dot (S2T2.edgeNormal 0) (S2T1.v 2) ≤ 0
    have h : dot (S2T2.edgeNormal 0) (S2T1.v 2) =
        -saddle2Rho * saddle2Z * sq3 * saddle2Rho := by
      rw [S2T2_verticalNormal]
      unfold S2T1 v_S2T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring_nf
      try rw [sq3_sq]
      try ring
    have : 0 ≤ saddle2Rho * saddle2Z * sq3 * saddle2Rho :=
      mul_nonneg (mul_nonneg hpos (le_of_lt sq3_pos)) (le_of_lt saddle2Rho_pos)
    linarith

def n3Saddle2Triangles : Fin 3 → SphericalTriangle
  | ⟨0, _⟩ => S2T0
  | ⟨1, _⟩ => S2T1
  | ⟨2, _⟩ => S2T2

/-- **Saddle 2 packing.** The C₃ₕ equatorial turbine is a valid packing of three
    congruent equilateral spherical triangles at edge cosine `(1 - √33)/16`
    (vertex angle `θ₂ = arccos(-(1 + √33)/16) ≈ 114.93154690°`). -/
def n3Saddle2Packing : ThreeTrianglePacking saddle2CosEdge where
  triangles := n3Saddle2Triangles
  equilateral := by
    intro i
    fin_cases i
    · exact S2T0_equilateral
    · exact S2T1_equilateral
    · exact S2T2_equilateral
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact disjoint_S2T1_S2T0.symm
    · exact disjoint_S2T0_S2T2
    · exact disjoint_S2T1_S2T0
    · contradiction
    · exact disjoint_S2T2_S2T1.symm
    · exact disjoint_S2T0_S2T2.symm
    · exact disjoint_S2T2_S2T1
    · contradiction



/-! ### Saddle 2 is not a local minimum of `θ_max`

A positive yaw of `T₂` around the z-axis (the 13-84-85 rotation, about `8.80°`)
keeps the same edge cosine and pushes the equatorial apex of `T₂` into the
open interior of `T₀`. The explicit witness `10 A' + B' + C'` then lies in
both positive cones, so the yawed arrangement is infeasible at `θ₂`. -/

/-- Rotation of a vector around the z-axis by a cosine/sine pair. -/
def rotZVec (c s : ℝ) (v : Vec3) : Vec3 :=
  ![c * v 0 - s * v 1, s * v 0 + c * v 1, v 2]

theorem rotZVec_dot (c s : ℝ) (u v : Vec3) (hcs : c ^ 2 + s ^ 2 = 1) :
    dot (rotZVec c s u) (rotZVec c s v) = dot u v := by
  unfold rotZVec dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (u 0 * v 0 + u 1 * v 1) * hcs

theorem rotZVec_unit (c s : ℝ) (v : Vec3) (hcs : c ^ 2 + s ^ 2 = 1)
    (hv : dot v v = 1) : dot (rotZVec c s v) (rotZVec c s v) = 1 := by
  rw [rotZVec_dot c s v v hcs, hv]

/-- The 13-84-85 rotation: cosine `84/85`, sine `13/85` (about `8.80°`). -/
def s2YawC : ℝ := 84 / 85
def s2YawS : ℝ := 13 / 85

theorem s2Yaw_unit : s2YawC ^ 2 + s2YawS ^ 2 = 1 := by
  unfold s2YawC s2YawS
  norm_num

def v_S2T2_yaw : Fin 3 → Vec3 := fun k => rotZVec s2YawC s2YawS (v_S2T2 k)

theorem s2T2_yaw_det :
    det3 (v_S2T2_yaw 0) (v_S2T2_yaw 1) (v_S2T2_yaw 2) =
      saddle2Rho * saddle2Z * sq3 := by
  unfold v_S2T2_yaw rotZVec v_S2T2 det3 dot s2YawC s2YawS
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

def S2T2_yaw : SphericalTriangle where
  v := v_S2T2_yaw
  unit_vertices := by
    intro k
    exact rotZVec_unit s2YawC s2YawS (v_S2T2 k) s2Yaw_unit (s2T2_unit k)
  pos_oriented := by
    rw [s2T2_yaw_det]
    exact s2_det_pos

/-- Witness vector `w = 10 A' + B' + C'` in both unnormalized positive cones. -/
def s2OverlapWitness : Vec3 :=
  fun i => 10 * v_S2T2_yaw 0 i + v_S2T2_yaw 1 i + v_S2T2_yaw 2 i

theorem sq33_lt_six : sq33 < 6 := by
  have h : Real.sqrt 33 < Real.sqrt 36 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h36 : Real.sqrt 36 = (6 : ℝ) :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 36)
      (by norm_num : (0 : ℝ) ≤ 6)).2 (by norm_num : (36 : ℝ) = 6 ^ 2)
  simpa [sq33, h36] using h

theorem saddle2Rho_lt_five_eighths : saddle2Rho < 5 / 8 := by
  unfold saddle2Rho
  have : sq33 - 1 < 5 := by linarith [sq33_lt_six]
  have h8 : 0 < (8 : ℝ) := by norm_num
  exact (div_lt_div_iff_of_pos_right h8).mpr this

theorem s2Witness_y_pos : 0 < s2OverlapWitness 1 := by
  -- w₁ = (130 - ρ (13 + 84 √3)) / 85, and ρ < 5/8, √3 < 2 give
  -- ρ (13 + 84 √3) < (5/8) * 181 = 905/8 < 130.
  have hy : s2OverlapWitness 1 =
      (130 - saddle2Rho * (13 + 84 * sq3)) / 85 := by
    unfold s2OverlapWitness v_S2T2_yaw rotZVec v_S2T2 s2YawC s2YawS
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  have hbound : saddle2Rho * (13 + 84 * sq3) < 130 := by
    have hsq3 : sq3 < 2 := by
      have : Real.sqrt 3 < Real.sqrt 4 :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h4 : Real.sqrt 4 = (2 : ℝ) :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 4)
          (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num : (4 : ℝ) = 2 ^ 2)
      simpa [sq3, h4] using this
    have hparen : 13 + 84 * sq3 < 181 := by nlinarith
    have : saddle2Rho * (13 + 84 * sq3) < (5 / 8) * 181 :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (le_of_lt saddle2Rho_lt_five_eighths) hparen
        (by nlinarith [sq3_pos]) (by norm_num)
    have : (5 / 8 : ℝ) * 181 = 905 / 8 := by norm_num
    have : (905 / 8 : ℝ) < 130 := by norm_num
    linarith
  have hnum : 0 < 130 - saddle2Rho * (13 + 84 * sq3) := by linarith
  have hden : 0 < (85 : ℝ) := by norm_num
  rw [hy]
  exact div_pos hnum hden

theorem s2Witness_ne_zero : s2OverlapWitness ≠ 0 := by
  intro h
  have hy : s2OverlapWitness 1 = 0 := by
    rw [h]; rfl
  exact (ne_of_gt s2Witness_y_pos) hy

/-- `√11`, used only to quote the closed forms of the yawed edge-normal dots. -/
def sq11 : ℝ := Real.sqrt 11

theorem sq11_sq : sq11 ^ 2 = 11 := by
  unfold sq11
  exact Real.sq_sqrt (by norm_num)

theorem sq11_pos : 0 < sq11 := by
  unfold sq11
  exact Real.sqrt_pos.mpr (by norm_num)

theorem three_sq11_gt_sq3 : 0 < 3 * sq11 - sq3 := by
  have hdiff : (3 * sq11) ^ 2 - sq3 ^ 2 = 96 := by
    rw [sq3_sq]
    ring_nf
    rw [sq11_sq]
    norm_num
  have hfact : (3 * sq11 - sq3) * (3 * sq11 + sq3) = 96 := by
    linear_combination hdiff
  have hsum : 0 < 3 * sq11 + sq3 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (le_of_lt sq11_pos)) sq3_pos
  have h96 : (0 : ℝ) < 96 := by norm_num
  have : 0 < (3 * sq11 - sq3) * (3 * sq11 + sq3) := by
    rw [hfact]; exact h96
  exact pos_of_mul_pos_left this (le_of_lt hsum)

theorem sq3_lt_two : sq3 < 2 := by
  have : Real.sqrt 3 < Real.sqrt 4 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = (2 : ℝ) :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num : (4 : ℝ) = 2 ^ 2)
  simpa [sq3, h4] using this

theorem s2T0_n0_dot_witness :
    dot (S2T0.edgeNormal 0) s2OverlapWitness =
      2 * saddle2Rho * saddle2Z * s2OverlapWitness 1 := by
  rw [S2T0_verticalNormal]
  unfold s2OverlapWitness dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  try ring

theorem s2T0_n0_dot_witness_pos :
    0 < dot (S2T0.edgeNormal 0) s2OverlapWitness := by
  rw [s2T0_n0_dot_witness]
  exact mul_pos (mul_pos (mul_pos (by norm_num) saddle2Rho_pos) saddle2Z_pos)
    s2Witness_y_pos

theorem sq3_gt_seventeen_tenths : (17 : ℝ) / 10 < sq3 := by
  have hdiff : sq3 ^ 2 - ((17 : ℝ) / 10) ^ 2 = 11 / 100 := by
    rw [sq3_sq]; norm_num
  have hfact : (sq3 - 17 / 10) * (sq3 + 17 / 10) = 11 / 100 := by
    linear_combination hdiff
  have hsum : 0 < sq3 + 17 / 10 := add_pos_of_nonneg_of_pos (le_of_lt sq3_pos) (by norm_num)
  have : 0 < (sq3 - 17 / 10) * (sq3 + 17 / 10) := by
    rw [hfact]; norm_num
  exact lt_of_sub_pos (pos_of_mul_pos_left this (le_of_lt hsum))

theorem sq33_gt_fiftyseven_tenths : (57 : ℝ) / 10 < sq33 := by
  have hdiff : sq33 ^ 2 - ((57 : ℝ) / 10) ^ 2 = 51 / 100 := by
    rw [sq33_sq]; norm_num
  have hfact : (sq33 - 57 / 10) * (sq33 + 57 / 10) = 51 / 100 := by
    linear_combination hdiff
  have hsum : 0 < sq33 + 57 / 10 := add_pos_of_nonneg_of_pos (le_of_lt sq33_pos) (by norm_num)
  have : 0 < (sq33 - 57 / 10) * (sq33 + 57 / 10) := by
    rw [hfact]; norm_num
  exact lt_of_sub_pos (pos_of_mul_pos_left this (le_of_lt hsum))

theorem sq11_lt_four : sq11 < 4 := by
  have hdiff : (4 : ℝ) ^ 2 - sq11 ^ 2 = 5 := by
    rw [sq11_sq]; norm_num
  have hfact : (4 - sq11) * (4 + sq11) = 5 := by
    linear_combination hdiff
  have hsum : 0 < 4 + sq11 := add_pos_of_nonneg_of_pos (by norm_num) sq11_pos
  have : 0 < (4 - sq11) * (4 + sq11) := by
    rw [hfact]; norm_num
  exact lt_of_sub_pos (pos_of_mul_pos_left this (le_of_lt hsum))

theorem s2_sqrt3_wx_add_wy_pos :
    0 < sq3 * s2OverlapWitness 0 + s2OverlapWitness 1 := by
  -- The exact value is 507/340 + 861√3/85 + 13√33/340 - 63√11/85,
  -- which is positive because 507 + 3444√3 + 13√33 > 252√11.
  have hform : 340 * (sq3 * s2OverlapWitness 0 + s2OverlapWitness 1) =
      507 + 3444 * sq3 + 13 * sq33 - 252 * sq11 := by
    unfold s2OverlapWitness v_S2T2_yaw rotZVec v_S2T2 s2YawC s2YawS
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    -- ρ = (√33 - 1)/8, and we rewrite √33 after expansion if needed
    unfold saddle2Rho
    ring_nf
    -- leftover √11 may need sq33 = sq3 * sq11; introduce it after ring
    have hprod : sq33 = sq3 * sq11 := by
      have hsq : (sq3 * sq11) ^ 2 = sq33 ^ 2 := by
        rw [mul_pow, sq3_sq, sq11_sq, sq33_sq]; norm_num
      have hnn₁ : 0 ≤ sq3 * sq11 :=
        mul_nonneg (le_of_lt sq3_pos) (le_of_lt sq11_pos)
      have hnn₂ : 0 ≤ sq33 := le_of_lt sq33_pos
      exact ((sq_eq_sq₀ hnn₁ hnn₂).mp hsq).symm
    have hs3 : sq3 ^ 2 = 3 := sq3_sq
    have hpow : sq3 * (sq3 * sq11) = 3 * sq11 := by
      rw [← mul_assoc, ← pow_two, hs3]
    rw [hprod, hs3, hpow]
    ring
  have hnum : 0 < 507 + 3444 * sq3 + 13 * sq33 - 252 * sq11 := by
    have hL : 507 + 3444 * ((17 : ℝ) / 10) + 13 * ((57 : ℝ) / 10) <
        507 + 3444 * sq3 + 13 * sq33 := by
      nlinarith [sq3_gt_seventeen_tenths, sq33_gt_fiftyseven_tenths]
    have hLval : (507 : ℝ) + 3444 * (17 / 10) + 13 * (57 / 10) = 64359 / 10 := by
      norm_num
    have hR : 252 * sq11 < 252 * 4 :=
      mul_lt_mul_of_pos_left sq11_lt_four (by norm_num)
    have hRval : (252 : ℝ) * 4 = 1008 := by norm_num
    have hcmp : (64359 / 10 : ℝ) > 1008 := by norm_num
    linarith
  have h340 : 0 < (340 : ℝ) := by norm_num
  have := div_pos hnum h340
  have hdiv : sq3 * s2OverlapWitness 0 + s2OverlapWitness 1 =
      (507 + 3444 * sq3 + 13 * sq33 - 252 * sq11) / 340 := by
    have : 340 * (sq3 * s2OverlapWitness 0 + s2OverlapWitness 1) / 340 =
        (507 + 3444 * sq3 + 13 * sq33 - 252 * sq11) / 340 := by
      rw [hform]
    simpa [mul_div_cancel_left₀ (sq3 * s2OverlapWitness 0 + s2OverlapWitness 1)
      (by norm_num : (340 : ℝ) ≠ 0)] using this
  rwa [hdiv]

theorem S2T0_edgeNormal_one :
    S2T0.edgeNormal 1 =
      ![sq3 * saddle2Z / 2, saddle2Z / 2, sq3 * saddle2Rho / 2] := by
  unfold S2T0 v_S2T0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  repeat' (first | constructor | ring | rfl)

theorem S2T0_edgeNormal_two :
    S2T0.edgeNormal 2 =
      ![sq3 * saddle2Z / 2, saddle2Z / 2, -sq3 * saddle2Rho / 2] := by
  unfold S2T0 v_S2T0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  repeat' (first | constructor | ring | rfl)

theorem s2T0_n1_dot_witness :
    dot (S2T0.edgeNormal 1) s2OverlapWitness =
      (saddle2Z / 2) * (sq3 * s2OverlapWitness 0 + s2OverlapWitness 1) := by
  rw [S2T0_edgeNormal_one]
  unfold s2OverlapWitness dot v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s2T0_n2_dot_witness :
    dot (S2T0.edgeNormal 2) s2OverlapWitness =
      (saddle2Z / 2) * (sq3 * s2OverlapWitness 0 + s2OverlapWitness 1) := by
  rw [S2T0_edgeNormal_two]
  unfold s2OverlapWitness dot v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s2T0_n1_dot_witness_pos :
    0 < dot (S2T0.edgeNormal 1) s2OverlapWitness := by
  rw [s2T0_n1_dot_witness]
  exact mul_pos (div_pos saddle2Z_pos (by norm_num)) s2_sqrt3_wx_add_wy_pos

theorem s2T0_n2_dot_witness_pos :
    0 < dot (S2T0.edgeNormal 2) s2OverlapWitness := by
  rw [s2T0_n2_dot_witness]
  exact mul_pos (div_pos saddle2Z_pos (by norm_num)) s2_sqrt3_wx_add_wy_pos

theorem s2T0_witness_posCone :
    ∀ k : Fin 3, 0 < dot (S2T0.edgeNormal k) s2OverlapWitness := by
  intro k
  fin_cases k
  · exact s2T0_n0_dot_witness_pos
  · exact s2T0_n1_dot_witness_pos
  · exact s2T0_n2_dot_witness_pos

theorem sq33_eq_sq3_mul_sq11 : sq33 = sq3 * sq11 := by
  have hsq : (sq3 * sq11) ^ 2 = sq33 ^ 2 := by
    rw [mul_pow, sq3_sq, sq11_sq, sq33_sq]; norm_num
  have hnn₁ : 0 ≤ sq3 * sq11 :=
    mul_nonneg (le_of_lt sq3_pos) (le_of_lt sq11_pos)
  have hnn₂ : 0 ≤ sq33 := le_of_lt sq33_pos
  exact ((sq_eq_sq₀ hnn₁ hnn₂).mp hsq).symm

theorem v_S2T2_yaw_zero : v_S2T2_yaw 0 = ![s2YawC, s2YawS, 0] := by
  unfold v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem v_S2T2_yaw_one_0 :
    v_S2T2_yaw 1 0 = (saddle2Rho / 2) * (-s2YawC + s2YawS * sq3) := by
  unfold v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem v_S2T2_yaw_one_1 :
    v_S2T2_yaw 1 1 = (saddle2Rho / 2) * (-s2YawS - s2YawC * sq3) := by
  unfold v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem v_S2T2_yaw_one_2 : v_S2T2_yaw 1 2 = saddle2Z := by
  unfold v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem v_S2T2_yaw_two_0 : v_S2T2_yaw 2 0 = v_S2T2_yaw 1 0 := by
  unfold v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem v_S2T2_yaw_two_1 : v_S2T2_yaw 2 1 = v_S2T2_yaw 1 1 := by
  unfold v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem v_S2T2_yaw_two_2 : v_S2T2_yaw 2 2 = -saddle2Z := by
  unfold v_S2T2_yaw rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  try ring

theorem v_S2T2_yaw_one_xy :
    v_S2T2_yaw 1 0 = (saddle2Rho / 2) * (-s2YawC + s2YawS * sq3) ∧
    v_S2T2_yaw 1 1 = (saddle2Rho / 2) * (-s2YawS - s2YawC * sq3) ∧
    v_S2T2_yaw 1 2 = saddle2Z :=
  ⟨v_S2T2_yaw_one_0, v_S2T2_yaw_one_1, v_S2T2_yaw_one_2⟩

theorem v_S2T2_yaw_two_xy :
    v_S2T2_yaw 2 0 = v_S2T2_yaw 1 0 ∧
    v_S2T2_yaw 2 1 = v_S2T2_yaw 1 1 ∧
    v_S2T2_yaw 2 2 = -saddle2Z :=
  ⟨v_S2T2_yaw_two_0, v_S2T2_yaw_two_1, v_S2T2_yaw_two_2⟩

/-- `cross(B', C') = (-2 y z, 2 x z, 0)` for the yawed vertical edge. -/
theorem S2T2_yaw_verticalNormal :
    S2T2_yaw.edgeNormal 0 =
      ![-2 * v_S2T2_yaw 1 1 * saddle2Z, 2 * v_S2T2_yaw 1 0 * saddle2Z, 0] := by
  unfold S2T2_yaw
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
  have h2x := v_S2T2_yaw_two_xy
  have h1 := v_S2T2_yaw_one_xy
  -- Lean 4.35 simp already expands the ![] equality to a conjunction.
  constructor
  · try simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h2x.2.1, h2x.2.2, h1.2.2]
    ring
  constructor
  · try simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h2x.1, h2x.2.2, h1.2.2]
    ring
  · try simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h2x.1, h2x.2.1]
    ring

theorem s2OverlapWitness_xy :
    s2OverlapWitness 0 = 10 * s2YawC + 2 * v_S2T2_yaw 1 0 ∧
    s2OverlapWitness 1 = 10 * s2YawS + 2 * v_S2T2_yaw 1 1 ∧
    s2OverlapWitness 2 = 0 := by
  unfold s2OverlapWitness
  have h0 := v_S2T2_yaw_zero
  have h2 := v_S2T2_yaw_two_xy
  have hx0 : v_S2T2_yaw 0 0 = s2YawC := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hx1 : v_S2T2_yaw 0 1 = s2YawS := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hx2 : v_S2T2_yaw 0 2 = 0 := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨?_, ?_, ?_⟩
  · change 10 * v_S2T2_yaw 0 0 + v_S2T2_yaw 1 0 + v_S2T2_yaw 2 0 =
      10 * s2YawC + 2 * v_S2T2_yaw 1 0
    rw [hx0, h2.1]; ring
  · change 10 * v_S2T2_yaw 0 1 + v_S2T2_yaw 1 1 + v_S2T2_yaw 2 1 =
      10 * s2YawS + 2 * v_S2T2_yaw 1 1
    rw [hx1, h2.2.1]; ring
  · change 10 * v_S2T2_yaw 0 2 + v_S2T2_yaw 1 2 + v_S2T2_yaw 2 2 = 0
    rw [hx2, h2.2.2, v_S2T2_yaw_one_xy.2.2]; ring


theorem sq3_mul_sq11_mul_sq3 : sq3 * sq11 * sq3 = 3 * sq11 := by
  calc sq3 * sq11 * sq3 = sq3 * sq3 * sq11 := by ring
    _ = 3 * sq11 := by rw [← pow_two, sq3_sq]

theorem cancel_sq3_sq11 (z c : ℝ) :
    sq3 * sq11 * sq3 * z * c = z * sq11 * (3 * c) := by
  rw [sq3_mul_sq11_mul_sq3]
  ring

theorem s2T2yaw_n0_dot_witness :
    dot (S2T2_yaw.edgeNormal 0) s2OverlapWitness =
      5 * saddle2Z * (3 * sq11 - sq3) / 4 := by
  rw [S2T2_yaw_verticalNormal]
  unfold dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hw := s2OverlapWitness_xy
  have hxy := v_S2T2_yaw_one_xy
  -- 2 z (x w_y - y w_x)
  have h : 2 * v_S2T2_yaw 1 0 * saddle2Z * s2OverlapWitness 1 -
      2 * v_S2T2_yaw 1 1 * saddle2Z * s2OverlapWitness 0 =
      5 * saddle2Z * (3 * sq11 - sq3) / 4 := by
    rw [hw.1, hw.2.1, hxy.1, hxy.2.1]
    unfold s2YawC s2YawS saddle2Rho
    ring_nf
    rw [sq33_eq_sq3_mul_sq11]
    ring_nf
    linarith [cancel_sq3_sq11 saddle2Z (5 / 4)]
  linarith [h]

theorem S2T2_yaw_edgeNormal_one_dot :
    dot (S2T2_yaw.edgeNormal 1) s2OverlapWitness =
      saddle2Z * (3 * sq11 - sq3) / 8 := by
  -- edgeNormal 1 = cross(C', A')
  unfold S2T2_yaw dot s2OverlapWitness
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 := v_S2T2_yaw_zero
  have h1 := v_S2T2_yaw_one_xy
  have h2 := v_S2T2_yaw_two_xy
  have a0 : v_S2T2_yaw 0 0 = s2YawC := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have a1 : v_S2T2_yaw 0 1 = s2YawS := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have a2 : v_S2T2_yaw 0 2 = 0 := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [h2.1, h2.2.1, h2.2.2, h1.1, h1.2.1, h1.2.2, a0, a1, a2]
  unfold s2YawC s2YawS saddle2Rho
  ring_nf
  rw [sq33_eq_sq3_mul_sq11]
  ring_nf
  linarith [cancel_sq3_sq11 saddle2Z (1 / 8)]

theorem S2T2_yaw_edgeNormal_two_dot :
    dot (S2T2_yaw.edgeNormal 2) s2OverlapWitness =
      saddle2Z * (3 * sq11 - sq3) / 8 := by
  unfold S2T2_yaw dot s2OverlapWitness
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 := v_S2T2_yaw_zero
  have h1 := v_S2T2_yaw_one_xy
  have h2 := v_S2T2_yaw_two_xy
  have a0 : v_S2T2_yaw 0 0 = s2YawC := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have a1 : v_S2T2_yaw 0 1 = s2YawS := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have a2 : v_S2T2_yaw 0 2 = 0 := by
    rw [h0]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [h2.1, h2.2.1, h2.2.2, h1.1, h1.2.1, h1.2.2, a0, a1, a2]
  unfold s2YawC s2YawS saddle2Rho
  ring_nf
  rw [sq33_eq_sq3_mul_sq11]
  ring_nf
  linarith [cancel_sq3_sq11 saddle2Z (1 / 8)]

theorem s2T2yaw_witness_posCone :
    ∀ k : Fin 3, 0 < dot (S2T2_yaw.edgeNormal k) s2OverlapWitness := by
  intro k
  fin_cases k
  · change 0 < dot (S2T2_yaw.edgeNormal 0) s2OverlapWitness
    rw [s2T2yaw_n0_dot_witness]
    exact div_pos (mul_pos (mul_pos (by norm_num) saddle2Z_pos) three_sq11_gt_sq3)
      (by norm_num)
  · change 0 < dot (S2T2_yaw.edgeNormal 1) s2OverlapWitness
    rw [S2T2_yaw_edgeNormal_one_dot]
    exact div_pos (mul_pos saddle2Z_pos three_sq11_gt_sq3) (by norm_num)
  · change 0 < dot (S2T2_yaw.edgeNormal 2) s2OverlapWitness
    rw [S2T2_yaw_edgeNormal_two_dot]
    exact div_pos (mul_pos saddle2Z_pos three_sq11_gt_sq3) (by norm_num)

/-- **Saddle 2 is not a local minimum of `θ_max` (explicit witness).** After a yaw of
    `T₂` by the 13-84-85 rotation (about `8.80°`), the open interiors of `T₀` and
    the yawed `T₂` intersect, so the yawed arrangement is infeasible at the
    saddle angle `θ₂`. The general family below shows the same for arbitrarily
    small yaws. -/
theorem saddle2_not_local_min : ¬ DisjointInteriors S2T0 S2T2_yaw :=
  not_disjoint_of_pos_vector S2T0 S2T2_yaw s2OverlapWitness
    s2Witness_ne_zero s2T0_witness_posCone s2T2yaw_witness_posCone

/-! ### A general small-yaw family: Saddle 2 is not a local minimum -/

theorem dot_add_right (u w x : Vec3) : dot u (w + x) = dot u w + dot u x := by
  unfold dot
  simp [Pi.add_apply]
  ring

theorem det3_cycle (u v w : Vec3) : det3 v w u = det3 u v w := by
  unfold det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem det3_cycle₂ (u v w : Vec3) : det3 w u v = det3 u v w := by
  unfold det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem edgeNormal_dot_self (T : SphericalTriangle) (k : Fin 3) :
    dot (T.edgeNormal k) (T.v k) = det3 (T.v 0) (T.v 1) (T.v 2) := by
  fin_cases k
  · change dot (T.edgeNormal 0) (T.v 0) = det3 (T.v 0) (T.v 1) (T.v 2)
    change det3 (T.v 1) (T.v 2) (T.v 0) = det3 (T.v 0) (T.v 1) (T.v 2)
    exact det3_cycle (T.v 0) (T.v 1) (T.v 2)
  · change dot (T.edgeNormal 1) (T.v 1) = det3 (T.v 0) (T.v 1) (T.v 2)
    change det3 (T.v 2) (T.v 0) (T.v 1) = det3 (T.v 0) (T.v 1) (T.v 2)
    exact det3_cycle₂ (T.v 0) (T.v 1) (T.v 2)
  · change dot (T.edgeNormal 2) (T.v 2) = det3 (T.v 0) (T.v 1) (T.v 2)
    change det3 (T.v 0) (T.v 1) (T.v 2) = det3 (T.v 0) (T.v 1) (T.v 2)
    rfl

theorem edgeNormal_dot_next (T : SphericalTriangle) (k : Fin 3) :
    dot (T.edgeNormal k) (T.v (k + 1)) = 0 := by
  fin_cases k
  · change dot (cross (T.v 1) (T.v 2)) (T.v 1) = 0
    unfold dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  · change dot (cross (T.v 2) (T.v 0)) (T.v 2) = 0
    unfold dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  · change dot (cross (T.v 0) (T.v 1)) (T.v 0) = 0
    unfold dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring

theorem edgeNormal_dot_prev (T : SphericalTriangle) (k : Fin 3) :
    dot (T.edgeNormal k) (T.v (k + 2)) = 0 := by
  fin_cases k
  · change dot (cross (T.v 1) (T.v 2)) (T.v 2) = 0
    unfold dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  · change dot (cross (T.v 2) (T.v 0)) (T.v 0) = 0
    unfold dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  · change dot (cross (T.v 0) (T.v 1)) (T.v 1) = 0
    unfold dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring

/-- A large enough positive combination of the three vertices, heavily weighted
    on vertex `k`, used to slide from a vertex in the open cone of `S` into the
    open cone of `T`. -/
noncomputable def vertexPushN (S : SphericalTriangle) (A B C : Vec3) : ℝ :=
  1 + Finset.univ.sum (fun i : Fin 3 =>
    (|dot (S.edgeNormal i) B| + |dot (S.edgeNormal i) C|) / dot (S.edgeNormal i) A)

theorem vertexPushN_ge {S : SphericalTriangle} {A B C : Vec3}
    (hA : ∀ i : Fin 3, 0 < dot (S.edgeNormal i) A) (i : Fin 3) :
    1 + (|dot (S.edgeNormal i) B| + |dot (S.edgeNormal i) C|) / dot (S.edgeNormal i) A ≤
      vertexPushN S A B C := by
  unfold vertexPushN
  have hsum :
      (|dot (S.edgeNormal i) B| + |dot (S.edgeNormal i) C|) / dot (S.edgeNormal i) A ≤
        Finset.univ.sum (fun j : Fin 3 =>
          (|dot (S.edgeNormal j) B| + |dot (S.edgeNormal j) C|) / dot (S.edgeNormal j) A) :=
    Finset.single_le_sum
      (fun j _ =>
        div_nonneg
          (add_nonneg (abs_nonneg (dot (S.edgeNormal j) B))
            (abs_nonneg (dot (S.edgeNormal j) C)))
          (le_of_lt (hA j)))
      (Finset.mem_univ i)
  linarith

theorem vertexPushN_pos {S : SphericalTriangle} {A B C : Vec3}
    (hA : ∀ i : Fin 3, 0 < dot (S.edgeNormal i) A) :
    0 < vertexPushN S A B C := by
  have := vertexPushN_ge (S := S) (A := A) (B := B) (C := C) hA 0
  have : 0 ≤ (|dot (S.edgeNormal 0) B| + |dot (S.edgeNormal 0) C|) / dot (S.edgeNormal 0) A :=
    div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (le_of_lt (hA 0))
  linarith

theorem push_dots_zero (T : SphericalTriangle) (N : ℝ) :
    dot (T.edgeNormal 0) (smulVec N (T.v 0) + T.v 1 + T.v 2) =
      N * det3 (T.v 0) (T.v 1) (T.v 2) ∧
    dot (T.edgeNormal 1) (smulVec N (T.v 0) + T.v 1 + T.v 2) =
      det3 (T.v 0) (T.v 1) (T.v 2) ∧
    dot (T.edgeNormal 2) (smulVec N (T.v 0) + T.v 1 + T.v 2) =
      det3 (T.v 0) (T.v 1) (T.v 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v1 : dot (T.edgeNormal 0) (T.v 1) = 0 := by
      have : T.v 1 = T.v ((0 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 0]
    have h_v2 : dot (T.edgeNormal 0) (T.v 2) = 0 := by
      have : T.v 2 = T.v ((0 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 0]
    rw [edgeNormal_dot_self T 0, h_v1, h_v2]
    ring
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v0 : dot (T.edgeNormal 1) (T.v 0) = 0 := by
      have : T.v 0 = T.v ((1 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 1]
    have h_v2 : dot (T.edgeNormal 1) (T.v 2) = 0 := by
      have : T.v 2 = T.v ((1 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 1]
    rw [edgeNormal_dot_self T 1, h_v0, h_v2]
    ring
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v0 : dot (T.edgeNormal 2) (T.v 0) = 0 := by
      have : T.v 0 = T.v ((2 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 2]
    have h_v1 : dot (T.edgeNormal 2) (T.v 1) = 0 := by
      have : T.v 1 = T.v ((2 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 2]
    rw [edgeNormal_dot_self T 2, h_v0, h_v1]
    ring

theorem push_dots_one (T : SphericalTriangle) (N : ℝ) :
    dot (T.edgeNormal 0) (smulVec N (T.v 1) + T.v 2 + T.v 0) =
      det3 (T.v 0) (T.v 1) (T.v 2) ∧
    dot (T.edgeNormal 1) (smulVec N (T.v 1) + T.v 2 + T.v 0) =
      N * det3 (T.v 0) (T.v 1) (T.v 2) ∧
    dot (T.edgeNormal 2) (smulVec N (T.v 1) + T.v 2 + T.v 0) =
      det3 (T.v 0) (T.v 1) (T.v 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v1 : dot (T.edgeNormal 0) (T.v 1) = 0 := by
      have : T.v 1 = T.v ((0 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 0]
    have h_v2 : dot (T.edgeNormal 0) (T.v 2) = 0 := by
      have : T.v 2 = T.v ((0 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 0]
    rw [edgeNormal_dot_self T 0, h_v1, h_v2]
    ring
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v2 : dot (T.edgeNormal 1) (T.v 2) = 0 := by
      have : T.v 2 = T.v ((1 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 1]
    have h_v0 : dot (T.edgeNormal 1) (T.v 0) = 0 := by
      have : T.v 0 = T.v ((1 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 1]
    rw [edgeNormal_dot_self T 1, h_v2, h_v0]
    ring
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v2 : dot (T.edgeNormal 2) (T.v 2) = det3 (T.v 0) (T.v 1) (T.v 2) :=
      edgeNormal_dot_self T 2
    have h_v0 : dot (T.edgeNormal 2) (T.v 0) = 0 := by
      have : T.v 0 = T.v ((2 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 2]
    have h_v1 : dot (T.edgeNormal 2) (T.v 1) = 0 := by
      have : T.v 1 = T.v ((2 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 2]
    rw [h_v2, h_v0, h_v1]
    ring

theorem push_dots_two (T : SphericalTriangle) (N : ℝ) :
    dot (T.edgeNormal 0) (smulVec N (T.v 2) + T.v 0 + T.v 1) =
      det3 (T.v 0) (T.v 1) (T.v 2) ∧
    dot (T.edgeNormal 1) (smulVec N (T.v 2) + T.v 0 + T.v 1) =
      det3 (T.v 0) (T.v 1) (T.v 2) ∧
    dot (T.edgeNormal 2) (smulVec N (T.v 2) + T.v 0 + T.v 1) =
      N * det3 (T.v 0) (T.v 1) (T.v 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v0 : dot (T.edgeNormal 0) (T.v 0) = det3 (T.v 0) (T.v 1) (T.v 2) :=
      edgeNormal_dot_self T 0
    have h_v1 : dot (T.edgeNormal 0) (T.v 1) = 0 := by
      have : T.v 1 = T.v ((0 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 0]
    have h_v2 : dot (T.edgeNormal 0) (T.v 2) = 0 := by
      have : T.v 2 = T.v ((0 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 0]
    rw [h_v0, h_v1, h_v2]
    ring
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v0 : dot (T.edgeNormal 1) (T.v 0) = 0 := by
      have : T.v 0 = T.v ((1 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 1]
    have h_v1 : dot (T.edgeNormal 1) (T.v 1) = det3 (T.v 0) (T.v 1) (T.v 2) :=
      edgeNormal_dot_self T 1
    have h_v2 : dot (T.edgeNormal 1) (T.v 2) = 0 := by
      have : T.v 2 = T.v ((1 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 1]
    rw [h_v0, h_v1, h_v2]
    ring
  · simp only [dot_add_right, dot_smulVec_right]
    have h_v0 : dot (T.edgeNormal 2) (T.v 0) = 0 := by
      have : T.v 0 = T.v ((2 : Fin 3) + 1) := rfl
      rw [this, edgeNormal_dot_next T 2]
    have h_v1 : dot (T.edgeNormal 2) (T.v 1) = 0 := by
      have : T.v 1 = T.v ((2 : Fin 3) + 2) := rfl
      rw [this, edgeNormal_dot_prev T 2]
    rw [edgeNormal_dot_self T 2, h_v0, h_v1]
    ring

/-- If a vertex of `T` lies in the open cone of `S`, the open interiors meet:
    a sufficiently inward push from that vertex stays in `S` and enters `T`. -/
theorem not_disjoint_of_vertex_in_openCone
    (T S : SphericalTriangle) (k : Fin 3)
    (hA : ∀ i : Fin 3, 0 < dot (S.edgeNormal i) (T.v k)) :
    ¬ DisjointInteriors T S := by
  let A := T.v k
  let B := T.v (k + 1)
  let C := T.v (k + 2)
  let N := vertexPushN S A B C
  let w : Vec3 := smulVec N A + B + C
  have hNpos : 0 < N := vertexPushN_pos hA
  have hdet : 0 < det3 (T.v 0) (T.v 1) (T.v 2) := T.pos_oriented
  have hT : ∀ i : Fin 3, 0 < dot (T.edgeNormal i) w := by
    intro i
    fin_cases k
    · -- k = 0, so A = v 0, B = v 1, C = v 2
      have hw : w = smulVec N (T.v 0) + T.v 1 + T.v 2 := by
        dsimp [w, A, B, C]
      rw [hw]
      have hds := push_dots_zero T N
      fin_cases i
      · change 0 < dot (T.edgeNormal 0) (smulVec N (T.v 0) + T.v 1 + T.v 2)
        nlinarith [hds.1, hdet, hNpos]
      · change 0 < dot (T.edgeNormal 1) (smulVec N (T.v 0) + T.v 1 + T.v 2)
        nlinarith [hds.2.1, hdet, hNpos]
      · change 0 < dot (T.edgeNormal 2) (smulVec N (T.v 0) + T.v 1 + T.v 2)
        nlinarith [hds.2.2, hdet, hNpos]
    · have hw : w = smulVec N (T.v 1) + T.v 2 + T.v 0 := by
        dsimp [w, A, B, C]
      rw [hw]
      have hds := push_dots_one T N
      fin_cases i
      · change 0 < dot (T.edgeNormal 0) (smulVec N (T.v 1) + T.v 2 + T.v 0)
        nlinarith [hds.1, hdet, hNpos]
      · change 0 < dot (T.edgeNormal 1) (smulVec N (T.v 1) + T.v 2 + T.v 0)
        nlinarith [hds.2.1, hdet, hNpos]
      · change 0 < dot (T.edgeNormal 2) (smulVec N (T.v 1) + T.v 2 + T.v 0)
        nlinarith [hds.2.2, hdet, hNpos]
    · have hw : w = smulVec N (T.v 2) + T.v 0 + T.v 1 := by
        dsimp [w, A, B, C]
      rw [hw]
      have hds := push_dots_two T N
      fin_cases i
      · change 0 < dot (T.edgeNormal 0) (smulVec N (T.v 2) + T.v 0 + T.v 1)
        nlinarith [hds.1, hdet, hNpos]
      · change 0 < dot (T.edgeNormal 1) (smulVec N (T.v 2) + T.v 0 + T.v 1)
        nlinarith [hds.2.1, hdet, hNpos]
      · change 0 < dot (T.edgeNormal 2) (smulVec N (T.v 2) + T.v 0 + T.v 1)
        nlinarith [hds.2.2, hdet, hNpos]
  have hS : ∀ i : Fin 3, 0 < dot (S.edgeNormal i) w := by
    intro i
    have hge := vertexPushN_ge (S := S) (A := A) (B := B) (C := C) hA i
    have hAi : 0 < dot (S.edgeNormal i) A := hA i
    have hwdot : dot (S.edgeNormal i) w =
        N * dot (S.edgeNormal i) A + dot (S.edgeNormal i) B +
          dot (S.edgeNormal i) C := by
      simp [w, dot_add_right, dot_smulVec_right]
    have hle : (|dot (S.edgeNormal i) B| + |dot (S.edgeNormal i) C|) ≤
        (N - 1) * dot (S.edgeNormal i) A := by
      have : (|dot (S.edgeNormal i) B| + |dot (S.edgeNormal i) C|) /
          dot (S.edgeNormal i) A ≤ N - 1 := by linarith [hge]
      exact (div_le_iff₀ hAi).mp this
    have hbound :
        N * dot (S.edgeNormal i) A + dot (S.edgeNormal i) B +
          dot (S.edgeNormal i) C ≥ dot (S.edgeNormal i) A := by
      nlinarith [le_abs_self (dot (S.edgeNormal i) B),
        le_abs_self (dot (S.edgeNormal i) C),
        neg_le_abs (dot (S.edgeNormal i) B),
        neg_le_abs (dot (S.edgeNormal i) C)]
    linarith [hwdot, hbound, hAi]
  have hw0 : w ≠ 0 := by
    intro hwz
    have hz : dot (T.edgeNormal k) w = 0 := by
      simp [hwz, dot]
    have hp : 0 < dot (T.edgeNormal k) w := hT k
    exact (ne_of_gt hp) hz
  exact not_disjoint_of_pos_vector T S w hw0 hT hS

theorem rotZVec_det3 (c s : ℝ) (u v w : Vec3) (hcs : c ^ 2 + s ^ 2 = 1) :
    det3 (rotZVec c s u) (rotZVec c s v) (rotZVec c s w) = det3 u v w := by
  unfold rotZVec det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
      u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0) * hcs

noncomputable def S2T2_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : SphericalTriangle where
  v := fun k => rotZVec c s (v_S2T2 k)
  unit_vertices := fun k => rotZVec_unit c s (v_S2T2 k) hcs (s2T2_unit k)
  pos_oriented := by
    rw [rotZVec_det3 c s (v_S2T2 0) (v_S2T2 1) (v_S2T2 2) hcs]
    exact S2T2.pos_oriented

theorem S2T2_rot_apex (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (S2T2_rot c s hcs).v 0 = ![c, s, 0] := by
  unfold S2T2_rot rotZVec v_S2T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s2T0_n0_dot_apex (c s : ℝ) :
    dot (S2T0.edgeNormal 0) ![c, s, 0] = 2 * saddle2Rho * saddle2Z * s := by
  rw [S2T0_verticalNormal]
  unfold dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  try ring

theorem s2T0_n1_dot_apex (c s : ℝ) :
    dot (S2T0.edgeNormal 1) ![c, s, 0] = (saddle2Z / 2) * (sq3 * c + s) := by
  rw [S2T0_edgeNormal_one]
  unfold dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s2T0_n2_dot_apex (c s : ℝ) :
    dot (S2T0.edgeNormal 2) ![c, s, 0] = (saddle2Z / 2) * (sq3 * c + s) := by
  rw [S2T0_edgeNormal_two]
  unfold dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- For every yaw with positive sine whose angle is less than `120°` (equivalently
    `0 < √3 c + s`), the yawed apex of `T₂` lies in the open cone of `T₀`. -/
theorem s2T0_openCone_yawed_apex
    {c s : ℝ} (_hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) (hquad : 0 < sq3 * c + s) :
    ∀ i : Fin 3, 0 < dot (S2T0.edgeNormal i) (![c, s, 0] : Vec3) := by
  intro i
  fin_cases i
  · change 0 < dot (S2T0.edgeNormal 0) ![c, s, 0]
    rw [s2T0_n0_dot_apex]
    exact mul_pos (mul_pos (mul_pos (by norm_num) saddle2Rho_pos) saddle2Z_pos) hs
  · change 0 < dot (S2T0.edgeNormal 1) ![c, s, 0]
    rw [s2T0_n1_dot_apex]
    exact mul_pos (div_pos saddle2Z_pos (by norm_num)) hquad
  · change 0 < dot (S2T0.edgeNormal 2) ![c, s, 0]
    rw [s2T0_n2_dot_apex]
    exact mul_pos (div_pos saddle2Z_pos (by norm_num)) hquad

/-- **Saddle 2 is not a local minimum of `θ_max`.** Any positive yaw of `T₂` about
    the z-axis of angle less than `120°` makes the open interiors of `T₀` and the
    yawed `T₂` meet, so the yawed arrangement is infeasible at the saddle angle.
    The yaw can be taken arbitrarily small. -/
theorem saddle2_yaw_not_feasible
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) (hquad : 0 < sq3 * c + s) :
    ¬ DisjointInteriors S2T0 (S2T2_rot c s hcs) := by
  intro hdisj
  apply not_disjoint_of_vertex_in_openCone (S2T2_rot c s hcs) S2T0 0
  · intro i
    have := s2T0_openCone_yawed_apex hcs hs hquad i
    simpa [S2T2_rot_apex c s hcs] using this
  · exact DisjointInteriors.symm hdisj

/-- Pythagorean yaw `cos = (n²-1)/(n²+1)`, `sin = 2n/(n²+1)`, of angle
    `arctan(2n/(n²-1))` for `n ≥ 2`, which tends to `0` as `n → ∞`. -/
def saddle2YawC (n : ℕ) : ℝ := ((n : ℝ) ^ 2 - 1) / ((n : ℝ) ^ 2 + 1)

def saddle2YawS (n : ℕ) : ℝ := (2 * (n : ℝ)) / ((n : ℝ) ^ 2 + 1)

theorem saddle2Yaw_unit (n : ℕ) : saddle2YawC n ^ 2 + saddle2YawS n ^ 2 = 1 := by
  unfold saddle2YawC saddle2YawS
  field_simp
  try ring
  try (ring_nf; field_simp; ring)

theorem saddle2YawS_pos {n : ℕ} (hn : 0 < n) : 0 < saddle2YawS n := by
  unfold saddle2YawS
  exact div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn))
    (by nlinarith)

theorem saddle2Yaw_quad {n : ℕ} (hn : 0 < n) :
    0 < sq3 * saddle2YawC n + saddle2YawS n := by
  unfold saddle2YawC saddle2YawS
  have hden : 0 < (n : ℝ) ^ 2 + 1 := by nlinarith
  have hnum : 0 < sq3 * ((n : ℝ) ^ 2 - 1) + 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.succ_le_of_lt hn)
    have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
    nlinarith [sq3_pos]
  have : 0 < (sq3 * ((n : ℝ) ^ 2 - 1) + 2 * (n : ℝ)) / ((n : ℝ) ^ 2 + 1) :=
    div_pos hnum hden
  convert this using 1
  field_simp
  try ring
  try (ring_nf; field_simp; ring)

/-- Arbitrarily small yaws of `T₂` are infeasible at the saddle angle: the
    Pythagorean family of rotations tends to the identity, and each is a
    collision between `T₀` and the yawed `T₂`. -/
theorem saddle2_not_local_min_family {n : ℕ} (hn : 0 < n) :
    ¬ DisjointInteriors S2T0
      (S2T2_rot (saddle2YawC n) (saddle2YawS n) (saddle2Yaw_unit n)) :=
  saddle2_yaw_not_feasible (saddle2Yaw_unit n) (saddle2YawS_pos hn)
    (saddle2Yaw_quad hn)

/-! ### Saddle 2 is not a local maximum of `θ_max`

A one-parameter family of packings stays jammed in the same three 120° lunes
(apex of each triangle on one bounding meridian, opposite edge on the other)
and is equilateral of edge cosine `ca`. At `ca = saddle2CosEdge` this recovers
Saddle 2. For every `ca` in the half-open interval `(-1/3, saddle2CosEdge)`,
the same contact pattern remains feasible, and the strictly smaller edge
cosine is a strictly larger packing size. The convenient rational value
`ca = -3/10` (vertex cosine `-3/7`, angle about `115.38°`) lies in this
interval, and the family approaches the saddle packing as `ca` approaches
`saddle2CosEdge` from below. -/

/-- Hypotheses for a jammed packing in the 120° lunes: the edge cosine lies in
    `(-1/3, saddle2CosEdge]`. The left bound keeps both base-vertex azimuthal
    radii strictly positive; the right bound is Saddle 2 itself. -/
structure S2JammedHyp (ca : ℝ) : Prop where
  gt_neg_third : (-1 / 3 : ℝ) < ca
  le_saddle : ca ≤ saddle2CosEdge

theorem saddle2CosEdge_neg : saddle2CosEdge < 0 := by
  have : (1 - sq33) / 16 < 0 := by
    have h : 1 - sq33 < 0 := by linarith [sq33_gt_one]
    exact div_neg_of_neg_of_pos h (by norm_num)
  simpa [saddle2CosEdge] using this

theorem saddle2CosEdge_gt_neg_third : (-1 / 3 : ℝ) < saddle2CosEdge := by
  -- (1 - √33)/16 > -1/3 ⇔ 19/3 > √33 ⇔ 361/9 > 33 ⇔ 361 > 297.
  have hcmp : sq33 < (19 : ℝ) / 3 := by
    have : Real.sqrt 33 < Real.sqrt (((19 : ℝ) / 3) ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq : Real.sqrt (((19 : ℝ) / 3) ^ 2) = (19 : ℝ) / 3 :=
      Real.sqrt_sq (by norm_num)
    simpa [sq33, hsq] using this
  have : (1 - sq33) / 16 > (-1 / 3 : ℝ) := by
    have h' : 1 - sq33 > -16 / 3 := by linarith
    have : (1 - sq33) / 16 > (-16 / 3) / 16 :=
      div_lt_div_of_pos_right h' (by norm_num)
    convert this using 1
    norm_num
  simpa [saddle2CosEdge] using this

theorem neg_three_tenths_lt_saddle2CosEdge : (-3 / 10 : ℝ) < saddle2CosEdge := by
  -- -3/10 < (1 - √33)/16 ⇔ √33 < 29/5 ⇔ 33 < 841/25 ⇔ 825 < 841.
  have hcmp : sq33 < (29 : ℝ) / 5 := by
    have : Real.sqrt 33 < Real.sqrt (((29 : ℝ) / 5) ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq : Real.sqrt (((29 : ℝ) / 5) ^ 2) = (29 : ℝ) / 5 :=
      Real.sqrt_sq (by norm_num)
    simpa [sq33, hsq] using this
  have : (-3 / 10 : ℝ) < (1 - sq33) / 16 := by
    have h' : -24 / 5 < 1 - sq33 := by linarith
    have : (-24 / 5 : ℝ) / 16 < (1 - sq33) / 16 :=
      div_lt_div_of_pos_right h' (by norm_num)
    convert this using 1
    norm_num
  simpa [saddle2CosEdge] using this

theorem neg_three_tenths_gt_neg_third : (-1 / 3 : ℝ) < (-3 / 10 : ℝ) := by
  norm_num

/-- The rational edge cosine `cos a = -3/10` of the jammed packing at
    `cos θ = -3/7`. -/
def s2JamCA : ℝ := -3 / 10

theorem s2JamCA_hyp : S2JammedHyp s2JamCA where
  gt_neg_third := neg_three_tenths_gt_neg_third
  le_saddle := le_of_lt neg_three_tenths_lt_saddle2CosEdge

theorem s2Jam_ca_lt_one {ca : ℝ} (h : S2JammedHyp ca) : ca < 1 :=
  lt_trans (lt_of_le_of_lt h.le_saddle saddle2CosEdge_neg) (by norm_num)

theorem s2Jam_ca_neg {ca : ℝ} (h : S2JammedHyp ca) : ca < 0 :=
  lt_of_le_of_lt h.le_saddle saddle2CosEdge_neg

theorem s2Jam_ca_gt_neg_one {ca : ℝ} (h : S2JammedHyp ca) : -1 < ca :=
  lt_trans (by norm_num : (-1 : ℝ) < -1 / 3) h.gt_neg_third

theorem s2Jam_one_add_ca_pos {ca : ℝ} (h : S2JammedHyp ca) : 0 < 1 + ca := by
  linarith [s2Jam_ca_gt_neg_one h]

/-- The quadratic `8 ca² - ca - 1`, which vanishes at `saddle2CosEdge`. -/
def s2Q (ca : ℝ) : ℝ := 8 * ca ^ 2 - ca - 1

theorem s2Q_saddle : s2Q saddle2CosEdge = 0 :=
  saddle2_exact_closed_form.2.2

theorem s2Q_diff (ca : ℝ) :
    s2Q ca = (ca - saddle2CosEdge) * (8 * (ca + saddle2CosEdge) - 1) := by
  have h0 := s2Q_saddle
  unfold s2Q at h0 ⊢
  linear_combination h0

theorem s2Q_nonneg {ca : ℝ} (h : S2JammedHyp ca) : 0 ≤ s2Q ca := by
  have hfac := s2Q_diff ca
  have h1 : ca - saddle2CosEdge ≤ 0 := sub_nonpos.mpr h.le_saddle
  have h2 : 8 * (ca + saddle2CosEdge) - 1 < 0 := by
    have : ca + saddle2CosEdge ≤ 2 * saddle2CosEdge := by linarith [h.le_saddle]
    have : 8 * (ca + saddle2CosEdge) - 1 ≤ 16 * saddle2CosEdge - 1 := by linarith
    have h16 : 16 * saddle2CosEdge - 1 = -sq33 := by
      unfold saddle2CosEdge; ring
    have : 16 * saddle2CosEdge - 1 < 0 := by
      rw [h16]; exact neg_neg_of_pos sq33_pos
    linarith
  have : (ca - saddle2CosEdge) * (8 * (ca + saddle2CosEdge) - 1) ≥ 0 :=
    mul_nonneg_of_nonpos_of_nonpos h1 (le_of_lt h2)
  linarith [hfac]

/-- `sin²` of the apex latitude in the jammed family. Vanishes at Saddle 2. -/
def s2JammedSB2 (ca : ℝ) : ℝ := s2Q ca / (3 * (1 + ca))

theorem s2JammedSB2_nonneg {ca : ℝ} (h : S2JammedHyp ca) : 0 ≤ s2JammedSB2 ca := by
  unfold s2JammedSB2
  exact div_nonneg (s2Q_nonneg h)
    (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 3) (s2Jam_one_add_ca_pos h)))

theorem s2JammedSB2_lt_one {ca : ℝ} (h : S2JammedHyp ca) : s2JammedSB2 ca < 1 := by
  -- 1 - sb² = 4 (-2 ca² + ca + 1) / (3 (1 + ca)), and -2 ca² + ca + 1 > 0 on the interval.
  have hden : 0 < 3 * (1 + ca) := mul_pos (by norm_num) (s2Jam_one_add_ca_pos h)
  have hnum : s2Q ca < 3 * (1 + ca) := by
    unfold s2Q
    -- 8 ca² - ca - 1 < 3 + 3 ca  ⇔  8 ca² - 4 ca - 4 < 0  ⇔  2 ca² - ca - 1 < 0
    -- 2 ca² - ca - 1 = (2 ca + 1)(ca - 1)
    have : 8 * ca ^ 2 - ca - 1 - (3 * (1 + ca)) = 8 * ca ^ 2 - 4 * ca - 4 := by ring
    have hfact : 2 * ca ^ 2 - ca - 1 = (2 * ca + 1) * (ca - 1) := by ring
    have hneg : (2 * ca + 1) * (ca - 1) < 0 := by
      have ha : 0 < 2 * ca + 1 := by linarith [h.gt_neg_third]
      have hb : ca - 1 < 0 := by linarith [s2Jam_ca_lt_one h]
      exact mul_neg_of_pos_of_neg ha hb
    have : 8 * ca ^ 2 - 4 * ca - 4 = 4 * (2 * ca ^ 2 - ca - 1) := by ring
    linarith
  exact (div_lt_one hden).mpr hnum

theorem s2JammedCB2_pos {ca : ℝ} (h : S2JammedHyp ca) :
    0 < 1 - s2JammedSB2 ca :=
  sub_pos.mpr (s2JammedSB2_lt_one h)

def s2JammedSB (ca : ℝ) : ℝ := -Real.sqrt (s2JammedSB2 ca)

def s2JammedCB (ca : ℝ) : ℝ := Real.sqrt (1 - s2JammedSB2 ca)

def s2JammedSA (ca : ℝ) : ℝ := Real.sqrt (1 - ca ^ 2)

theorem s2JammedSB_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedSB ca ^ 2 = s2JammedSB2 ca := by
  unfold s2JammedSB
  rw [neg_sq, Real.sq_sqrt (s2JammedSB2_nonneg h)]

theorem s2JammedCB_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedCB ca ^ 2 = 1 - s2JammedSB2 ca := by
  unfold s2JammedCB
  exact Real.sq_sqrt (le_of_lt (s2JammedCB2_pos h))

theorem s2JammedCB_pos {ca : ℝ} (h : S2JammedHyp ca) : 0 < s2JammedCB ca :=
  Real.sqrt_pos.mpr (s2JammedCB2_pos h)

theorem s2JammedSA_pos {ca : ℝ} (h : S2JammedHyp ca) : 0 < s2JammedSA ca := by
  unfold s2JammedSA
  apply Real.sqrt_pos.mpr
  have : ca ^ 2 < 1 := by
    have habs : |ca| < 1 := abs_lt.mpr ⟨by linarith [s2Jam_ca_gt_neg_one h], s2Jam_ca_lt_one h⟩
    exact (sq_lt_one_iff_abs_lt_one (a := ca)).mpr habs
  linarith

theorem s2JammedSA_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedSA ca ^ 2 = 1 - ca ^ 2 := by
  unfold s2JammedSA
  exact Real.sq_sqrt (le_of_lt (sub_pos.mpr (by
    have habs : |ca| < 1 := abs_lt.mpr ⟨by linarith [s2Jam_ca_gt_neg_one h], s2Jam_ca_lt_one h⟩
    exact (sq_lt_one_iff_abs_lt_one (a := ca)).mpr habs)))

theorem s2Jammed_unit {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedCB ca ^ 2 + s2JammedSB ca ^ 2 = 1 := by
  rw [s2JammedCB_sq h, s2JammedSB_sq h]
  ring

/-- Combined azimuthal radius of the two base vertices. -/
def s2JammedP (ca : ℝ) : ℝ :=
  -s2JammedCB ca * (1 + ca) / (2 * ca)

/-- Difference of the two base azimuthal radii. -/
def s2JammedQ (ca : ℝ) : ℝ :=
  s2JammedSB ca * s2JammedSA ca / (-ca)

/-- Sum of the two base heights (sines of latitude). -/
def s2JammedR (ca : ℝ) : ℝ :=
  s2JammedSB ca * (1 + ca) / ca

/-- Difference of the two base heights. -/
def s2JammedW (ca : ℝ) : ℝ :=
  s2JammedCB ca * s2JammedSA ca / (-2 * ca)

def s2JammedCG (ca : ℝ) : ℝ := (s2JammedP ca + s2JammedQ ca) / 2
def s2JammedCD (ca : ℝ) : ℝ := (s2JammedP ca - s2JammedQ ca) / 2
def s2JammedSG (ca : ℝ) : ℝ := (s2JammedR ca + s2JammedW ca) / 2
def s2JammedSD (ca : ℝ) : ℝ := (s2JammedR ca - s2JammedW ca) / 2


theorem s2Jam_ca_ne_zero {ca : ℝ} (h : S2JammedHyp ca) : ca ≠ 0 :=
  ne_of_lt (s2Jam_ca_neg h)

theorem s2JammedP_pos {ca : ℝ} (h : S2JammedHyp ca) : 0 < s2JammedP ca := by
  unfold s2JammedP
  have hnum : (-s2JammedCB ca) * (1 + ca) < 0 := by
    rw [neg_mul]
    exact neg_neg_of_pos (mul_pos (s2JammedCB_pos h) (s2Jam_one_add_ca_pos h))
  have hden : 2 * ca < 0 := by linarith [s2Jam_ca_neg h]
  exact div_pos_of_neg_of_neg hnum hden

theorem s2JammedP_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedP ca ^ 2 = s2JammedCB ca ^ 2 * (1 + ca) ^ 2 / (4 * ca ^ 2) := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  unfold s2JammedP
  field_simp [hca]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2JammedQ_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedQ ca ^ 2 = s2JammedSB ca ^ 2 * s2JammedSA ca ^ 2 / ca ^ 2 := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  unfold s2JammedQ
  field_simp [hca]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2JammedR_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedR ca ^ 2 = s2JammedSB ca ^ 2 * (1 + ca) ^ 2 / ca ^ 2 := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  unfold s2JammedR
  field_simp [hca]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2JammedW_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedW ca ^ 2 = s2JammedCB ca ^ 2 * s2JammedSA ca ^ 2 / (4 * ca ^ 2) := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  unfold s2JammedW
  field_simp [hca]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2Jammed_p2_sub_q2 {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedP ca ^ 2 - s2JammedQ ca ^ 2 =
      2 * (ca - 1) ^ 2 * (3 * ca + 1) / (3 * ca ^ 2) := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  have h3 : (3 : ℝ) * (1 + ca) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (s2Jam_one_add_ca_pos h))
  have h1ca : (1 + ca) ≠ 0 := ne_of_gt (s2Jam_one_add_ca_pos h)
  rw [s2JammedP_sq h, s2JammedQ_sq h, s2JammedCB_sq h, s2JammedSB_sq h,
    s2JammedSA_sq h]
  unfold s2JammedSB2 s2Q
  field_simp [hca, h1ca, h3]
  try ring
  try (ring_nf; field_simp; ring)


theorem s2Jammed_p2_add_r2 {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedP ca ^ 2 + s2JammedR ca ^ 2 = 2 * (1 + ca) := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  have h3 : (3 : ℝ) * (1 + ca) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (s2Jam_one_add_ca_pos h))
  have h1ca : (1 + ca) ≠ 0 := ne_of_gt (s2Jam_one_add_ca_pos h)
  rw [s2JammedP_sq h, s2JammedR_sq h, s2JammedCB_sq h, s2JammedSB_sq h]
  unfold s2JammedSB2 s2Q
  field_simp [hca, h1ca, h3]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2Jammed_q2_add_w2 {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedQ ca ^ 2 + s2JammedW ca ^ 2 = 2 * (1 - ca) := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  have h3 : (3 : ℝ) * (1 + ca) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (s2Jam_one_add_ca_pos h))
  have h1ca : (1 + ca) ≠ 0 := ne_of_gt (s2Jam_one_add_ca_pos h)
  rw [s2JammedQ_sq h, s2JammedW_sq h, s2JammedCB_sq h, s2JammedSB_sq h,
    s2JammedSA_sq h]
  unfold s2JammedSB2 s2Q
  field_simp [hca, h1ca, h3]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2Jammed_pq_add_rw {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedP ca * s2JammedQ ca + s2JammedR ca * s2JammedW ca = 0 := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  unfold s2JammedP s2JammedQ s2JammedR s2JammedW
  field_simp [hca]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2Jammed_p2_gt_q2 {ca : ℝ} (h : S2JammedHyp ca) :
    0 < s2JammedP ca ^ 2 - s2JammedQ ca ^ 2 := by
  have hrhs := s2Jammed_p2_sub_q2 h
  have hpos : 0 < 2 * (ca - 1) ^ 2 * (3 * ca + 1) / (3 * ca ^ 2) := by
    have ha : 0 < (ca - 1) ^ 2 :=
      sq_pos_of_ne_zero (by linarith [s2Jam_ca_lt_one h] : ca - 1 ≠ 0)
    have hb : 0 < 3 * ca + 1 := by linarith [h.gt_neg_third]
    have hc : 0 < ca ^ 2 := sq_pos_of_ne_zero (s2Jam_ca_ne_zero h)
    exact div_pos (mul_pos (mul_pos (by norm_num) ha) hb) (mul_pos (by norm_num) hc)
  linarith [hrhs]

theorem s2Jammed_absQ_lt_P {ca : ℝ} (h : S2JammedHyp ca) :
    |s2JammedQ ca| < s2JammedP ca := by
  have hp : 0 < s2JammedP ca := s2JammedP_pos h
  have hsq : |s2JammedQ ca| ^ 2 < s2JammedP ca ^ 2 := by
    simpa [sq_abs] using (by linarith [s2Jammed_p2_gt_q2 h] :
      s2JammedQ ca ^ 2 < s2JammedP ca ^ 2)
  have hfac : s2JammedP ca ^ 2 - |s2JammedQ ca| ^ 2 =
      (s2JammedP ca - |s2JammedQ ca|) * (s2JammedP ca + |s2JammedQ ca|) := by ring
  have hprod : 0 < (s2JammedP ca - |s2JammedQ ca|) * (s2JammedP ca + |s2JammedQ ca|) := by
    linarith [hsq, hfac]
  have hsum : 0 < s2JammedP ca + |s2JammedQ ca| :=
    add_pos_of_pos_of_nonneg hp (abs_nonneg _)
  exact lt_of_sub_pos (pos_of_mul_pos_left hprod (le_of_lt hsum))

theorem s2JammedCG_pos {ca : ℝ} (h : S2JammedHyp ca) : 0 < s2JammedCG ca := by
  have hpq : |s2JammedQ ca| < s2JammedP ca := s2Jammed_absQ_lt_P h
  have : 0 < s2JammedP ca + s2JammedQ ca := by
    have : -s2JammedP ca < s2JammedQ ca := by
      have := neg_lt_neg_iff.mpr hpq
      -- -|q| ≤ q, and -p < -|q|
      have hneg : -s2JammedP ca < -|s2JammedQ ca| := neg_lt_neg hpq
      have hq : -|s2JammedQ ca| ≤ s2JammedQ ca := neg_abs_le _
      linarith
    linarith
  have : 0 < (s2JammedP ca + s2JammedQ ca) / 2 := div_pos this (by norm_num)
  simpa [s2JammedCG] using this

theorem s2JammedCD_pos {ca : ℝ} (h : S2JammedHyp ca) : 0 < s2JammedCD ca := by
  have hpq : |s2JammedQ ca| < s2JammedP ca := s2Jammed_absQ_lt_P h
  have : 0 < s2JammedP ca - s2JammedQ ca := by
    have : s2JammedQ ca < s2JammedP ca := lt_of_le_of_lt (le_abs_self _) hpq
    linarith
  have : 0 < (s2JammedP ca - s2JammedQ ca) / 2 := div_pos this (by norm_num)
  simpa [s2JammedCD] using this



theorem s2JammedCG_sq_add_SG_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedCG ca ^ 2 + s2JammedSG ca ^ 2 = 1 := by
  have hexp : (s2JammedP ca + s2JammedQ ca) ^ 2 + (s2JammedR ca + s2JammedW ca) ^ 2 = 4 := by
    have hp := s2Jammed_p2_add_r2 h
    have hq := s2Jammed_q2_add_w2 h
    have hc := s2Jammed_pq_add_rw h
    linear_combination hp + hq + 2 * hc
  have hdiv : ((s2JammedP ca + s2JammedQ ca) / 2) ^ 2 +
      ((s2JammedR ca + s2JammedW ca) / 2) ^ 2 = 1 := by
    field_simp
    linear_combination hexp
  simpa [s2JammedCG, s2JammedSG] using hdiv

theorem s2JammedCD_sq_add_SD_sq {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedCD ca ^ 2 + s2JammedSD ca ^ 2 = 1 := by
  have hexp : (s2JammedP ca - s2JammedQ ca) ^ 2 + (s2JammedR ca - s2JammedW ca) ^ 2 = 4 := by
    have hp := s2Jammed_p2_add_r2 h
    have hq := s2Jammed_q2_add_w2 h
    have hc := s2Jammed_pq_add_rw h
    linear_combination hp + hq - 2 * hc
  have hdiv : ((s2JammedP ca - s2JammedQ ca) / 2) ^ 2 +
      ((s2JammedR ca - s2JammedW ca) / 2) ^ 2 = 1 := by
    field_simp
    linear_combination hexp
  simpa [s2JammedCD, s2JammedSD] using hdiv

-- Dots will be added after this compile if units work.


theorem s2Jammed_dot_AB {ca : ℝ} (h : S2JammedHyp ca) :
    -s2JammedCB ca * s2JammedCG ca / 2 + s2JammedSB ca * s2JammedSG ca = ca := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  have h3 : (3 : ℝ) * (1 + ca) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (s2Jam_one_add_ca_pos h))
  have h1ca : (1 + ca) ≠ 0 := ne_of_gt (s2Jam_one_add_ca_pos h)
  unfold s2JammedCG s2JammedSG s2JammedP s2JammedQ s2JammedR s2JammedW
  field_simp [hca]
  try ring_nf
  rw [s2JammedCB_sq h, s2JammedSB_sq h]
  unfold s2JammedSB2 s2Q
  field_simp [hca, h1ca, h3]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2Jammed_dot_AC {ca : ℝ} (h : S2JammedHyp ca) :
    -s2JammedCB ca * s2JammedCD ca / 2 + s2JammedSB ca * s2JammedSD ca = ca := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  have h3 : (3 : ℝ) * (1 + ca) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (s2Jam_one_add_ca_pos h))
  have h1ca : (1 + ca) ≠ 0 := ne_of_gt (s2Jam_one_add_ca_pos h)
  unfold s2JammedCD s2JammedSD s2JammedP s2JammedQ s2JammedR s2JammedW
  field_simp [hca]
  try ring_nf
  rw [s2JammedCB_sq h, s2JammedSB_sq h]
  unfold s2JammedSB2 s2Q
  field_simp [hca, h1ca, h3]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2Jammed_dot_BC {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedCG ca * s2JammedCD ca + s2JammedSG ca * s2JammedSD ca = ca := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  have h3 : (3 : ℝ) * (1 + ca) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (s2Jam_one_add_ca_pos h))
  have h1ca : (1 + ca) ≠ 0 := ne_of_gt (s2Jam_one_add_ca_pos h)
  unfold s2JammedCG s2JammedCD s2JammedSG s2JammedSD
    s2JammedP s2JammedQ s2JammedR s2JammedW
  field_simp [hca]
  try ring_nf
  rw [s2JammedCB_sq h, s2JammedSB_sq h, s2JammedSA_sq h]
  unfold s2JammedSB2 s2Q
  field_simp [hca, h1ca, h3]
  try ring
  try (ring_nf; field_simp; ring)

/-- Apex of the jammed `T₂`, on meridian `0`. -/
def v_S2JamT2 (ca : ℝ) : Fin 3 → Vec3
  | ⟨0, _⟩ => ![s2JammedCB ca, 0, s2JammedSB ca]
  | ⟨1, _⟩ => ![-s2JammedCG ca / 2, -s2JammedCG ca * sq3 / 2, s2JammedSG ca]
  | ⟨2, _⟩ => ![-s2JammedCD ca / 2, -s2JammedCD ca * sq3 / 2, s2JammedSD ca]

/-- `T₀ = R_z(120°) T₂`: apex at longitude `120°`, base on meridian `0`. -/
def v_S2JamT0 (ca : ℝ) : Fin 3 → Vec3
  | ⟨0, _⟩ => ![-s2JammedCB ca / 2, s2JammedCB ca * sq3 / 2, s2JammedSB ca]
  | ⟨1, _⟩ => ![s2JammedCG ca, 0, s2JammedSG ca]
  | ⟨2, _⟩ => ![s2JammedCD ca, 0, s2JammedSD ca]

/-- `T₁ = R_z(240°) T₂`: apex at longitude `240°`, base on meridian `120°`. -/
def v_S2JamT1 (ca : ℝ) : Fin 3 → Vec3
  | ⟨0, _⟩ => ![-s2JammedCB ca / 2, -s2JammedCB ca * sq3 / 2, s2JammedSB ca]
  | ⟨1, _⟩ => ![-s2JammedCG ca / 2, s2JammedCG ca * sq3 / 2, s2JammedSG ca]
  | ⟨2, _⟩ => ![-s2JammedCD ca / 2, s2JammedCD ca * sq3 / 2, s2JammedSD ca]

theorem s2JamT2_unit {ca : ℝ} (h : S2JammedHyp ca) (k : Fin 3) :
    dot (v_S2JamT2 ca k) (v_S2JamT2 ca k) = 1 := by
  fin_cases k
  · unfold v_S2JamT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← pow_two, ← pow_two]
    exact s2Jammed_unit h
  · unfold v_S2JamT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2JammedCG_sq_add_SG_sq h
    have hsq3 : sq3 ^ 2 = 3 := sq3_sq
    ring_nf
    rw [hsq3]
    ring_nf
    exact hu
  · unfold v_S2JamT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2JammedCD_sq_add_SD_sq h
    have hsq3 : sq3 ^ 2 = 3 := sq3_sq
    ring_nf
    rw [hsq3]
    ring_nf
    exact hu

theorem s2JamT0_unit {ca : ℝ} (h : S2JammedHyp ca) (k : Fin 3) :
    dot (v_S2JamT0 ca k) (v_S2JamT0 ca k) = 1 := by
  fin_cases k
  · unfold v_S2JamT0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2Jammed_unit h
    have hsq3 : sq3 ^ 2 = 3 := sq3_sq
    ring_nf
    rw [hsq3]
    ring_nf
    exact hu
  · unfold v_S2JamT0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← pow_two, ← pow_two]
    exact s2JammedCG_sq_add_SG_sq h
  · unfold v_S2JamT0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← pow_two, ← pow_two]
    exact s2JammedCD_sq_add_SD_sq h

theorem s2JamT1_unit {ca : ℝ} (h : S2JammedHyp ca) (k : Fin 3) :
    dot (v_S2JamT1 ca k) (v_S2JamT1 ca k) = 1 := by
  fin_cases k
  · unfold v_S2JamT1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2Jammed_unit h
    have hsq3 : sq3 ^ 2 = 3 := sq3_sq
    ring_nf
    rw [hsq3]
    ring_nf
    exact hu
  · unfold v_S2JamT1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have := s2JammedCG_sq_add_SG_sq h
    have hsq3 : sq3 ^ 2 = 3 := sq3_sq
    nlinarith
  · unfold v_S2JamT1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2JammedCD_sq_add_SD_sq h
    have hsq3 : sq3 ^ 2 = 3 := sq3_sq
    ring_nf
    rw [hsq3]
    ring_nf
    exact hu


theorem s2Jammed_WP_sub_RQ {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedW ca * s2JammedP ca - s2JammedR ca * s2JammedQ ca =
      2 * s2JammedSA ca := by
  have hca : ca ≠ 0 := s2Jam_ca_ne_zero h
  have h3 : (3 : ℝ) * (1 + ca) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (s2Jam_one_add_ca_pos h))
  have hstep :
      s2JammedW ca * s2JammedP ca - s2JammedR ca * s2JammedQ ca =
        s2JammedSA ca * (1 + ca) / ca ^ 2 *
          (s2JammedCB ca ^ 2 / 4 + s2JammedSB ca ^ 2) := by
    unfold s2JammedW s2JammedP s2JammedR s2JammedQ
    field_simp [hca]
    try ring
    try (ring_nf; field_simp; ring)
  have hcomb : s2JammedCB ca ^ 2 / 4 + s2JammedSB ca ^ 2 =
      (1 + 3 * s2JammedSB2 ca) / 4 := by
    rw [s2JammedCB_sq h, s2JammedSB_sq h]
    ring
  have h1ca : (1 + ca : ℝ) ≠ 0 := ne_of_gt (s2Jam_one_add_ca_pos h)
  have h13 : 1 + 3 * s2JammedSB2 ca = 8 * ca ^ 2 / (1 + ca) := by
    unfold s2JammedSB2 s2Q
    field_simp [h3, h1ca]
    try ring
    try (ring_nf; field_simp; ring)
  rw [hstep, hcomb, h13]
  field_simp [hca, h1ca]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2Jammed_SGcd_sub_CGsd {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedSG ca * s2JammedCD ca - s2JammedCG ca * s2JammedSD ca =
      s2JammedSA ca := by
  have h4 : s2JammedSG ca * s2JammedCD ca - s2JammedCG ca * s2JammedSD ca =
      (s2JammedW ca * s2JammedP ca - s2JammedR ca * s2JammedQ ca) / 2 := by
    unfold s2JammedSG s2JammedCD s2JammedCG s2JammedSD
    ring
  have := s2Jammed_WP_sub_RQ h
  linarith

theorem s2JamT2_det {ca : ℝ} (h : S2JammedHyp ca) :
    det3 (v_S2JamT2 ca 0) (v_S2JamT2 ca 1) (v_S2JamT2 ca 2) =
      sq3 / 2 * s2JammedCB ca * s2JammedSA ca := by
  have hform :
      det3 (v_S2JamT2 ca 0) (v_S2JamT2 ca 1) (v_S2JamT2 ca 2) =
        sq3 / 2 * s2JammedCB ca *
          (s2JammedSG ca * s2JammedCD ca - s2JammedCG ca * s2JammedSD ca) := by
    unfold v_S2JamT2 det3 dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [hform, s2Jammed_SGcd_sub_CGsd h]

theorem s2JamT2_det_pos {ca : ℝ} (h : S2JammedHyp ca) :
    0 < det3 (v_S2JamT2 ca 0) (v_S2JamT2 ca 1) (v_S2JamT2 ca 2) := by
  rw [s2JamT2_det h]
  exact mul_pos (mul_pos (div_pos sq3_pos (by norm_num)) (s2JammedCB_pos h))
    (s2JammedSA_pos h)

theorem s2JamT0_det {ca : ℝ} (h : S2JammedHyp ca) :
    det3 (v_S2JamT0 ca 0) (v_S2JamT0 ca 1) (v_S2JamT0 ca 2) =
      sq3 / 2 * s2JammedCB ca * s2JammedSA ca := by
  have hform :
      det3 (v_S2JamT0 ca 0) (v_S2JamT0 ca 1) (v_S2JamT0 ca 2) =
        sq3 / 2 * s2JammedCB ca *
          (s2JammedSG ca * s2JammedCD ca - s2JammedCG ca * s2JammedSD ca) := by
    unfold v_S2JamT0 det3 dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [hform, s2Jammed_SGcd_sub_CGsd h]

theorem s2JamT1_det {ca : ℝ} (h : S2JammedHyp ca) :
    det3 (v_S2JamT1 ca 0) (v_S2JamT1 ca 1) (v_S2JamT1 ca 2) =
      sq3 / 2 * s2JammedCB ca * s2JammedSA ca := by
  have hform :
      det3 (v_S2JamT1 ca 0) (v_S2JamT1 ca 1) (v_S2JamT1 ca 2) =
        sq3 / 2 * s2JammedCB ca *
          (s2JammedSG ca * s2JammedCD ca - s2JammedCG ca * s2JammedSD ca) := by
    unfold v_S2JamT1 det3 dot
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [hform, s2Jammed_SGcd_sub_CGsd h]

noncomputable def S2JamT2 (ca : ℝ) (h : S2JammedHyp ca) : SphericalTriangle where
  v := v_S2JamT2 ca
  unit_vertices := s2JamT2_unit h
  pos_oriented := s2JamT2_det_pos h

noncomputable def S2JamT0 (ca : ℝ) (h : S2JammedHyp ca) : SphericalTriangle where
  v := v_S2JamT0 ca
  unit_vertices := s2JamT0_unit h
  pos_oriented := by
    have := s2JamT2_det_pos h
    rw [s2JamT2_det h] at this
    have hdet := s2JamT0_det h
    linarith

noncomputable def S2JamT1 (ca : ℝ) (h : S2JammedHyp ca) : SphericalTriangle where
  v := v_S2JamT1 ca
  unit_vertices := s2JamT1_unit h
  pos_oriented := by
    have := s2JamT2_det_pos h
    rw [s2JamT2_det h] at this
    have hdet := s2JamT1_det h
    linarith

theorem S2JamT2_equilateral {ca : ℝ} (h : S2JammedHyp ca) :
    (S2JamT2 ca h).IsEquilateralWithEdgeCos ca := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos S2JamT2
  refine ⟨?_, ?_, ?_⟩
  · unfold v_S2JamT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    convert s2Jammed_dot_AB h using 1
    ring
  · unfold v_S2JamT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2Jammed_dot_BC h
    ring_nf
    rw [sq3_sq]
    ring_nf
    exact hu
  · unfold v_S2JamT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    convert s2Jammed_dot_AC h using 1
    ring

theorem S2JamT0_equilateral {ca : ℝ} (h : S2JammedHyp ca) :
    (S2JamT0 ca h).IsEquilateralWithEdgeCos ca := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos S2JamT0
  refine ⟨?_, ?_, ?_⟩
  · unfold v_S2JamT0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    convert s2Jammed_dot_AB h using 1
    ring
  · unfold v_S2JamT0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact s2Jammed_dot_BC h
  · unfold v_S2JamT0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    convert s2Jammed_dot_AC h using 1
    ring

theorem S2JamT1_equilateral {ca : ℝ} (h : S2JammedHyp ca) :
    (S2JamT1 ca h).IsEquilateralWithEdgeCos ca := by
  unfold SphericalTriangle.IsEquilateralWithEdgeCos S2JamT1
  refine ⟨?_, ?_, ?_⟩
  · unfold v_S2JamT1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2Jammed_dot_AB h
    ring_nf
    rw [sq3_sq]
    ring_nf
    convert hu using 1
    ring
  · unfold v_S2JamT1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2Jammed_dot_BC h
    ring_nf
    rw [sq3_sq]
    ring_nf
    convert hu using 1
    try ring
  · unfold v_S2JamT1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s2Jammed_dot_AC h
    ring_nf
    rw [sq3_sq]
    ring_nf
    convert hu using 1
    ring

/-- The vertical-edge normal of the jammed `T₀` is `(0, sa, 0)`, pointing into
    the `y ≥ 0` lune. Every vertex of the jammed `T₂` has `y ≤ 0`. -/
theorem S2JamT0_verticalNormal {ca : ℝ} (h : S2JammedHyp ca) :
    (S2JamT0 ca h).edgeNormal 0 = ![0, s2JammedSA ca, 0] := by
  unfold S2JamT0 v_S2JamT0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
  have hw := s2Jammed_SGcd_sub_CGsd h
  repeat' (first | constructor | rw [hw] | ring | rfl)

theorem disjoint_S2JamT0_S2JamT2 {ca : ℝ} (h : S2JammedHyp ca) :
    DisjointInteriors (S2JamT0 ca h) (S2JamT2 ca h) := by
  apply disjoint_of_edge_separates (S2JamT0 ca h) (S2JamT2 ca h) 0
  intro j
  have hSA : 0 < s2JammedSA ca := s2JammedSA_pos h
  fin_cases j
  · change dot ((S2JamT0 ca h).edgeNormal 0) ((S2JamT2 ca h).v 0) ≤ 0
    have hdot : dot ((S2JamT0 ca h).edgeNormal 0) ((S2JamT2 ca h).v 0) = 0 := by
      rw [S2JamT0_verticalNormal h]
      unfold S2JamT2 v_S2JamT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith
  · change dot ((S2JamT0 ca h).edgeNormal 0) ((S2JamT2 ca h).v 1) ≤ 0
    have hdot :
        dot ((S2JamT0 ca h).edgeNormal 0) ((S2JamT2 ca h).v 1) =
          -s2JammedSA ca * s2JammedCG ca * sq3 / 2 := by
      rw [S2JamT0_verticalNormal h]
      unfold S2JamT2 v_S2JamT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have : 0 ≤ s2JammedSA ca * s2JammedCG ca * sq3 / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hSA)
        (le_of_lt (s2JammedCG_pos h))) (le_of_lt sq3_pos)) (by norm_num)
    linarith
  · change dot ((S2JamT0 ca h).edgeNormal 0) ((S2JamT2 ca h).v 2) ≤ 0
    have hdot :
        dot ((S2JamT0 ca h).edgeNormal 0) ((S2JamT2 ca h).v 2) =
          -s2JammedSA ca * s2JammedCD ca * sq3 / 2 := by
      rw [S2JamT0_verticalNormal h]
      unfold S2JamT2 v_S2JamT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have : 0 ≤ s2JammedSA ca * s2JammedCD ca * sq3 / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hSA)
        (le_of_lt (s2JammedCD_pos h))) (le_of_lt sq3_pos)) (by norm_num)
    linarith

theorem S2JamT1_verticalNormal {ca : ℝ} (h : S2JammedHyp ca) :
    (S2JamT1 ca h).edgeNormal 0 =
      ![-(sq3 / 2) * s2JammedSA ca, -s2JammedSA ca / 2, 0] := by
  unfold S2JamT1 v_S2JamT1
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
  have hw := s2Jammed_SGcd_sub_CGsd h
  constructor
  · linear_combination -(sq3 / 2) * hw
  constructor
  · linear_combination -(1 / 2 : ℝ) * hw
  · ring

theorem disjoint_S2JamT1_S2JamT0 {ca : ℝ} (h : S2JammedHyp ca) :
    DisjointInteriors (S2JamT1 ca h) (S2JamT0 ca h) := by
  apply disjoint_of_edge_separates (S2JamT1 ca h) (S2JamT0 ca h) 0
  intro j
  have hSA : 0 < s2JammedSA ca := s2JammedSA_pos h
  have hCG : 0 < s2JammedCG ca := s2JammedCG_pos h
  have hCD : 0 < s2JammedCD ca := s2JammedCD_pos h
  fin_cases j
  · change dot ((S2JamT1 ca h).edgeNormal 0) ((S2JamT0 ca h).v 0) ≤ 0
    have hdot : dot ((S2JamT1 ca h).edgeNormal 0) ((S2JamT0 ca h).v 0) = 0 := by
      rw [S2JamT1_verticalNormal h]
      unfold S2JamT0 v_S2JamT0 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring_nf
      try rw [sq3_sq]
      try ring
    linarith
  · change dot ((S2JamT1 ca h).edgeNormal 0) ((S2JamT0 ca h).v 1) ≤ 0
    have hdot :
        dot ((S2JamT1 ca h).edgeNormal 0) ((S2JamT0 ca h).v 1) =
          -(sq3 / 2) * s2JammedSA ca * s2JammedCG ca := by
      rw [S2JamT1_verticalNormal h]
      unfold S2JamT0 v_S2JamT0 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring
    have : 0 ≤ (sq3 / 2) * s2JammedSA ca * s2JammedCG ca :=
      mul_nonneg (mul_nonneg (div_nonneg (le_of_lt sq3_pos) (by norm_num))
        (le_of_lt hSA)) (le_of_lt hCG)
    linarith
  · change dot ((S2JamT1 ca h).edgeNormal 0) ((S2JamT0 ca h).v 2) ≤ 0
    have hdot :
        dot ((S2JamT1 ca h).edgeNormal 0) ((S2JamT0 ca h).v 2) =
          -(sq3 / 2) * s2JammedSA ca * s2JammedCD ca := by
      rw [S2JamT1_verticalNormal h]
      unfold S2JamT0 v_S2JamT0 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring
    have : 0 ≤ (sq3 / 2) * s2JammedSA ca * s2JammedCD ca :=
      mul_nonneg (mul_nonneg (div_nonneg (le_of_lt sq3_pos) (by norm_num))
        (le_of_lt hSA)) (le_of_lt hCD)
    linarith

theorem S2JamT2_verticalNormal {ca : ℝ} (h : S2JammedHyp ca) :
    (S2JamT2 ca h).edgeNormal 0 =
      ![(sq3 / 2) * s2JammedSA ca, -s2JammedSA ca / 2, 0] := by
  unfold S2JamT2 v_S2JamT2
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
  have hw := s2Jammed_SGcd_sub_CGsd h
  constructor
  · linear_combination (sq3 / 2) * hw
  constructor
  · linear_combination -(1 / 2 : ℝ) * hw
  · ring

theorem disjoint_S2JamT2_S2JamT1 {ca : ℝ} (h : S2JammedHyp ca) :
    DisjointInteriors (S2JamT2 ca h) (S2JamT1 ca h) := by
  apply disjoint_of_edge_separates (S2JamT2 ca h) (S2JamT1 ca h) 0
  intro j
  have hSA : 0 < s2JammedSA ca := s2JammedSA_pos h
  have hCG : 0 < s2JammedCG ca := s2JammedCG_pos h
  have hCD : 0 < s2JammedCD ca := s2JammedCD_pos h
  fin_cases j
  · change dot ((S2JamT2 ca h).edgeNormal 0) ((S2JamT1 ca h).v 0) ≤ 0
    have hdot : dot ((S2JamT2 ca h).edgeNormal 0) ((S2JamT1 ca h).v 0) = 0 := by
      rw [S2JamT2_verticalNormal h]
      unfold S2JamT1 v_S2JamT1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring_nf
      try rw [sq3_sq]
      try ring
    linarith
  · change dot ((S2JamT2 ca h).edgeNormal 0) ((S2JamT1 ca h).v 1) ≤ 0
    have hdot :
        dot ((S2JamT2 ca h).edgeNormal 0) ((S2JamT1 ca h).v 1) =
          -(sq3 / 2) * s2JammedSA ca * s2JammedCG ca := by
      rw [S2JamT2_verticalNormal h]
      unfold S2JamT1 v_S2JamT1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring_nf
      try rw [sq3_sq]
      try ring
    have : 0 ≤ (sq3 / 2) * s2JammedSA ca * s2JammedCG ca :=
      mul_nonneg (mul_nonneg (div_nonneg (le_of_lt sq3_pos) (by norm_num))
        (le_of_lt hSA)) (le_of_lt hCG)
    linarith
  · change dot ((S2JamT2 ca h).edgeNormal 0) ((S2JamT1 ca h).v 2) ≤ 0
    have hdot :
        dot ((S2JamT2 ca h).edgeNormal 0) ((S2JamT1 ca h).v 2) =
          -(sq3 / 2) * s2JammedSA ca * s2JammedCD ca := by
      rw [S2JamT2_verticalNormal h]
      unfold S2JamT1 v_S2JamT1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring_nf
      try rw [sq3_sq]
      try ring
    have : 0 ≤ (sq3 / 2) * s2JammedSA ca * s2JammedCD ca :=
      mul_nonneg (mul_nonneg (div_nonneg (le_of_lt sq3_pos) (by norm_num))
        (le_of_lt hSA)) (le_of_lt hCD)
    linarith

def s2JammedTriangles (ca : ℝ) (h : S2JammedHyp ca) : Fin 3 → SphericalTriangle
  | ⟨0, _⟩ => S2JamT0 ca h
  | ⟨1, _⟩ => S2JamT1 ca h
  | ⟨2, _⟩ => S2JamT2 ca h

/-- **Jammed Saddle-2 family.** For every edge cosine `ca` in
    `(-1/3, saddle2CosEdge]`, the three 120°-lune triangles of edge cosine
    `ca` form a valid packing. The right endpoint is Saddle 2; every strictly
    smaller `ca` is a strictly larger packing size. -/
def s2JammedPacking (ca : ℝ) (h : S2JammedHyp ca) : ThreeTrianglePacking ca where
  triangles := s2JammedTriangles ca h
  equilateral := by
    intro i
    fin_cases i
    · exact S2JamT0_equilateral h
    · exact S2JamT1_equilateral h
    · exact S2JamT2_equilateral h
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact (disjoint_S2JamT1_S2JamT0 h).symm
    · exact disjoint_S2JamT0_S2JamT2 h
    · exact disjoint_S2JamT1_S2JamT0 h
    · contradiction
    · exact (disjoint_S2JamT2_S2JamT1 h).symm
    · exact (disjoint_S2JamT0_S2JamT2 h).symm
    · exact disjoint_S2JamT2_S2JamT1 h
    · contradiction

/-- Inverse of `cosEdgeParam` on edge cosines `ca > -1`: the corresponding
    vertex cosine is `ca / (1 + ca)`. -/
def vertexCosParam (ca : ℝ) : ℝ := ca / (1 + ca)

theorem vertexCosParam_strictMono {ca₁ ca₂ : ℝ}
    (h₁ : -1 < ca₁) (h₂ : -1 < ca₂) (hlt : ca₁ < ca₂) :
    vertexCosParam ca₁ < vertexCosParam ca₂ := by
  unfold vertexCosParam
  have d₁ : 0 < 1 + ca₁ := by have := h₁; linarith
  have d₂ : 0 < 1 + ca₂ := by have := h₂; linarith
  rw [div_lt_div_iff₀ d₁ d₂]
  linarith [hlt]

theorem cosEdgeParam_vertexCosParam {ca : ℝ} (hca : -1 < ca) :
    cosEdgeParam (vertexCosParam ca) = ca := by
  unfold cosEdgeParam vertexCosParam
  have hden : (1 + ca : ℝ) ≠ 0 := ne_of_gt (by linarith)
  field_simp [hden]
  try ring
  try (ring_nf; field_simp; ring)

theorem s2JamCA_vertexCos : vertexCosParam s2JamCA = -3 / 7 := by
  unfold vertexCosParam s2JamCA
  norm_num

/-- On the jammed interval the second factor of `s2Q` is strictly negative,
    so `s2Q` (and therefore the apex height `sb²`) vanishes only at Saddle 2. -/
theorem s2Q_second_factor_neg {ca : ℝ} (h : S2JammedHyp ca) :
    8 * (ca + saddle2CosEdge) - 1 < 0 := by
  have : ca + saddle2CosEdge ≤ 2 * saddle2CosEdge := by linarith [h.le_saddle]
  have : 8 * (ca + saddle2CosEdge) - 1 ≤ 16 * saddle2CosEdge - 1 := by linarith
  have h16 : 16 * saddle2CosEdge - 1 = -sq33 := by
    unfold saddle2CosEdge; ring
  have : 16 * saddle2CosEdge - 1 < 0 := by
    rw [h16]; exact neg_neg_of_pos sq33_pos
  linarith

theorem s2JammedSB2_eq_zero_iff {ca : ℝ} (h : S2JammedHyp ca) :
    s2JammedSB2 ca = 0 ↔ ca = saddle2CosEdge := by
  constructor
  · intro hz
    have hden : (3 : ℝ) * (1 + ca) ≠ 0 :=
      mul_ne_zero (by norm_num) (ne_of_gt (s2Jam_one_add_ca_pos h))
    have hQ : s2Q ca = 0 := by
      unfold s2JammedSB2 at hz
      exact (div_eq_zero_iff.mp hz).resolve_right hden
    have hfac := s2Q_diff ca
    have h2 := s2Q_second_factor_neg h
    have : ca - saddle2CosEdge = 0 := by
      have : (ca - saddle2CosEdge) * (8 * (ca + saddle2CosEdge) - 1) = 0 := by
        linarith [hfac, hQ]
      exact (mul_eq_zero.mp this).resolve_right (ne_of_lt h2)
    linarith
  · intro heq
    rw [heq]
    unfold s2JammedSB2
    rw [s2Q_saddle]
    ring

/-- **Saddle 2 is not a local maximum of `θ_max`.** Every jammed packing
    with edge cosine strictly below `saddle2CosEdge` is a feasible packing of
    three congruent equilateral triangles, and because `vertexCosParam` is
    strictly increasing on `(-1, ∞)` the corresponding vertex cosine (and
    therefore the packing size `θ`) is strictly larger than the Saddle 2
    size. The explicit packing is `s2JammedPacking ca h`. -/
theorem saddle2_not_local_max {ca : ℝ} (h : S2JammedHyp ca)
    (hlt : ca < saddle2CosEdge) :
    ∃ _P : ThreeTrianglePacking ca,
      ca < saddle2CosEdge ∧
        vertexCosParam ca < vertexCosParam saddle2CosEdge :=
  ⟨s2JammedPacking ca h, hlt,
    vertexCosParam_strictMono (s2Jam_ca_gt_neg_one h)
      (lt_trans (by norm_num : (-1 : ℝ) < -1 / 3) saddle2CosEdge_gt_neg_third) hlt⟩

/-- The rational witness `ca = -3/10` (vertex cosine `-3/7`, angle about
    `115.38°`) is a feasible packing strictly larger than Saddle 2. -/
theorem saddle2_not_local_max_neg_three_sevenths :
    ∃ _P : ThreeTrianglePacking s2JamCA,
      s2JamCA < saddle2CosEdge ∧ vertexCosParam s2JamCA = -3 / 7 :=
  ⟨s2JammedPacking s2JamCA s2JamCA_hyp, neg_three_tenths_lt_saddle2CosEdge,
    s2JamCA_vertexCos⟩

/-- The larger-size jammed packings approach Saddle 2: for every `ε > 0`
    there is a feasible packing whose edge cosine lies in
    `(saddle2CosEdge - ε, saddle2CosEdge)`, hence a strictly larger size
    arbitrarily close to the saddle. At the saddle itself the apex height
    `sb²` vanishes (`s2JammedSB2_eq_zero_iff`). -/
theorem saddle2_not_local_max_family {ε : ℝ} (hε : 0 < ε) :
    ∃ ca, S2JammedHyp ca ∧ 0 < saddle2CosEdge - ca ∧
      saddle2CosEdge - ca < ε ∧ ca < saddle2CosEdge := by
  have hgap : 0 < saddle2CosEdge - (-1 / 3 : ℝ) :=
    sub_pos.mpr saddle2CosEdge_gt_neg_third
  let δ := min (ε / 2) ((saddle2CosEdge - (-1 / 3 : ℝ)) / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (half_pos hgap)
  refine ⟨saddle2CosEdge - δ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hδle : δ ≤ (saddle2CosEdge - (-1 / 3 : ℝ)) / 2 := min_le_right _ _
    have : (saddle2CosEdge - (-1 / 3 : ℝ)) / 2 <
        saddle2CosEdge - (-1 / 3 : ℝ) := half_lt_self hgap
    linarith
  · linarith [le_of_lt hδpos]
  · simpa using hδpos
  · have hδε : δ ≤ ε / 2 := min_le_left _ _
    have : saddle2CosEdge - (saddle2CosEdge - δ) = δ := by ring
    linarith
  · exact sub_lt_self _ hδpos


/-! ### Saddle 1 packing

Saddle 1 is the `C_s` tilted mountain pass (Variant 3a). The vertex cosine
`c` is a root of `saddle1Quartic` in `(-1/2, 0)`. The three triangles are a
polar pair `T₀`, `T₁` sharing the North Pole and the southern `xz`-meridian
vertex, plus an equatorial triangle `T₂` whose apex lies on `T₀`'s western
meridian (azimuth `-θ`) and whose vertical edge lies on `T₁`'s eastern
meridian (azimuth `+θ`). -/

/-- A vertex cosine in the Saddle 1 open interval that satisfies the quartic. -/
structure Saddle1Hyp (c : ℝ) : Prop where
  gt_neg_half : (-1 / 2 : ℝ) < c
  lt_zero : c < 0
  root : saddle1Quartic c = 0

theorem s1_c_lt_one {c : ℝ} (h : Saddle1Hyp c) : c < 1 :=
  lt_trans h.lt_zero (by norm_num)

theorem s1_c_gt_neg_one {c : ℝ} (h : Saddle1Hyp c) : -1 < c :=
  lt_trans (by norm_num : (-1 : ℝ) < -1 / 2) h.gt_neg_half

theorem s1_one_sub_c_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < 1 - c :=
  sub_pos.mpr (s1_c_lt_one h)

theorem s1_c_ne_zero {c : ℝ} (h : Saddle1Hyp c) : c ≠ 0 :=
  ne_of_lt h.lt_zero

theorem s1_c_sq_lt_quarter {c : ℝ} (h : Saddle1Hyp c) : c ^ 2 < 1 / 4 := by
  have hdiff : c ^ 2 - (1 / 4 : ℝ) = (c - 1 / 2) * (c + 1 / 2) := by ring
  have hneg : (c - 1 / 2) * (c + 1 / 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [h.lt_zero]) (by linarith [h.gt_neg_half])
  linarith [hdiff]

theorem s1_one_sub_c_sq_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < 1 - c ^ 2 := by
  linarith [s1_c_sq_lt_quarter h]

theorem s1_two_c_sq_sub_one_neg {c : ℝ} (h : Saddle1Hyp c) : 2 * c ^ 2 - 1 < 0 := by
  linarith [s1_c_sq_lt_quarter h]

theorem s1_two_c_sq_sub_one_ne {c : ℝ} (h : Saddle1Hyp c) : 2 * c ^ 2 - 1 ≠ 0 :=
  ne_of_lt (s1_two_c_sq_sub_one_neg h)

/-- Polynomial identity underlying equilateral `T₂`: the vertical-vertex
    unit and base-edge conditions both reduce to this relation, which is a
    multiple of the Saddle 1 quartic. -/
theorem saddle1_equilateral_poly (c : ℝ) :
    2 * c ^ 2 - (1 - c) * (2 * c ^ 2 - 1) ^ 2 =
      (1 + c) * saddle1Quartic c := by
  unfold saddle1Quartic
  ring

noncomputable def saddle1S (c : ℝ) : ℝ := Real.sqrt (1 - c ^ 2)

noncomputable def saddle1CA (c : ℝ) : ℝ := cosEdgeParam c

noncomputable def saddle1SA (c : ℝ) : ℝ := Real.sqrt (1 - saddle1CA c ^ 2)

noncomputable def saddle1X (c : ℝ) : ℝ :=
  saddle1CA c * c / (2 * c ^ 2 - 1)

noncomputable def saddle1Y (c : ℝ) : ℝ :=
  saddle1CA c * saddle1S c / (2 * c ^ 2 - 1)

noncomputable def saddle1Z (c : ℝ) : ℝ :=
  Real.sqrt ((1 - saddle1CA c) / 2)

theorem s1S_sq {c : ℝ} (h : Saddle1Hyp c) : saddle1S c ^ 2 = 1 - c ^ 2 :=
  Real.sq_sqrt (le_of_lt (s1_one_sub_c_sq_pos h))

theorem s1S_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < saddle1S c :=
  Real.sqrt_pos.mpr (s1_one_sub_c_sq_pos h)

theorem s1CA_eq (c : ℝ) : saddle1CA c = c / (1 - c) := rfl

theorem s1CA_neg {c : ℝ} (h : Saddle1Hyp c) : saddle1CA c < 0 := by
  rw [s1CA_eq]
  exact div_neg_of_neg_of_pos h.lt_zero (s1_one_sub_c_pos h)

theorem s1CA_gt_neg_third {c : ℝ} (h : Saddle1Hyp c) :
    (-1 / 3 : ℝ) < saddle1CA c := by
  have hden : 0 < 1 - c := s1_one_sub_c_pos h
  have hnum : 0 < 2 * c + 1 := by linarith [h.gt_neg_half]
  have hsum : saddle1CA c + 1 / 3 = (2 * c + 1) / (3 * (1 - c)) := by
    rw [s1CA_eq]; field_simp [ne_of_gt hden]; ring
  have : 0 < saddle1CA c + 1 / 3 := by
    rw [hsum]
    exact div_pos hnum (mul_pos (by norm_num) hden)
  linarith

theorem s1CA_gt_neg_one {c : ℝ} (h : Saddle1Hyp c) : -1 < saddle1CA c :=
  lt_trans (by norm_num : (-1 : ℝ) < -1 / 3) (s1CA_gt_neg_third h)

theorem s1CA_lt_one {c : ℝ} (h : Saddle1Hyp c) : saddle1CA c < 1 :=
  lt_trans (s1CA_neg h) (by norm_num)

theorem s1_one_sub_CA_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < 1 - saddle1CA c :=
  sub_pos.mpr (s1CA_lt_one h)

theorem s1_CA_sq_lt_one {c : ℝ} (h : Saddle1Hyp c) : saddle1CA c ^ 2 < 1 := by
  have habs : |saddle1CA c| < 1 :=
    abs_lt.mpr ⟨s1CA_gt_neg_one h, s1CA_lt_one h⟩
  have := (sq_lt_one_iff₀ (abs_nonneg (saddle1CA c))).mpr habs
  simpa [sq_abs] using this

theorem s1SA_sq {c : ℝ} (h : Saddle1Hyp c) :
    saddle1SA c ^ 2 = 1 - saddle1CA c ^ 2 :=
  Real.sq_sqrt (le_of_lt (sub_pos.mpr (s1_CA_sq_lt_one h)))

theorem s1SA_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < saddle1SA c :=
  Real.sqrt_pos.mpr (sub_pos.mpr (s1_CA_sq_lt_one h))

theorem s1Z_sq {c : ℝ} (h : Saddle1Hyp c) :
    saddle1Z c ^ 2 = (1 - saddle1CA c) / 2 :=
  Real.sq_sqrt (div_nonneg (le_of_lt (s1_one_sub_CA_pos h)) (by norm_num))

theorem s1Z_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < saddle1Z c :=
  Real.sqrt_pos.mpr (div_pos (s1_one_sub_CA_pos h) (by norm_num))

def v_S1T0 (c : ℝ) : Fin 3 → Vec3
  | ⟨0, _⟩ => ![0, 0, 1]
  | ⟨1, _⟩ => ![saddle1SA c * c, -saddle1SA c * saddle1S c, saddle1CA c]
  | ⟨2, _⟩ => ![saddle1SA c, 0, saddle1CA c]

def v_S1T1 (c : ℝ) : Fin 3 → Vec3
  | ⟨0, _⟩ => ![0, 0, 1]
  | ⟨1, _⟩ => ![saddle1SA c, 0, saddle1CA c]
  | ⟨2, _⟩ => ![saddle1SA c * c, saddle1SA c * saddle1S c, saddle1CA c]

def v_S1T2 (c : ℝ) : Fin 3 → Vec3
  | ⟨0, _⟩ => ![c, -saddle1S c, 0]
  | ⟨1, _⟩ => ![saddle1X c, saddle1Y c, saddle1Z c]
  | ⟨2, _⟩ => ![saddle1X c, saddle1Y c, -saddle1Z c]

theorem s1T0_unit {c : ℝ} (h : Saddle1Hyp c) (k : Fin 3) :
    dot (v_S1T0 c k) (v_S1T0 c k) = 1 := by
  fin_cases k
  · unfold v_S1T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · unfold v_S1T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsa := s1SA_sq h
    have hs := s1S_sq h
    ring_nf
    rw [hs, hsa]
    ring
  · unfold v_S1T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsa := s1SA_sq h
    ring_nf
    rw [hsa]
    ring

theorem s1T1_unit {c : ℝ} (h : Saddle1Hyp c) (k : Fin 3) :
    dot (v_S1T1 c k) (v_S1T1 c k) = 1 := by
  fin_cases k
  · unfold v_S1T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · unfold v_S1T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsa := s1SA_sq h
    ring_nf
    rw [hsa]
    ring
  · unfold v_S1T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsa := s1SA_sq h
    have hs := s1S_sq h
    ring_nf
    rw [hs, hsa]
    ring

theorem s1T2_unit_apex {c : ℝ} (h : Saddle1Hyp c) :
    dot (v_S1T2 c 0) (v_S1T2 c 0) = 1 := by
  unfold v_S1T2 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [← pow_two c, ← pow_two (saddle1S c), s1S_sq h]
  ring

theorem saddle1_xy_sq {c : ℝ} (h : Saddle1Hyp c) :
    saddle1X c ^ 2 + saddle1Y c ^ 2 = saddle1CA c ^ 2 / (2 * c ^ 2 - 1) ^ 2 := by
  have hd := s1_two_c_sq_sub_one_ne h
  unfold saddle1X saddle1Y
  have hs := s1S_sq h
  field_simp [hd]
  rw [hs]
  ring_nf at hd ⊢
  try field_simp [hd]
  try ring

theorem saddle1_vertical_identity {c : ℝ} (h : Saddle1Hyp c) :
    saddle1CA c ^ 2 / (2 * c ^ 2 - 1) ^ 2 = (1 + saddle1CA c) / 2 := by
  have hd := s1_two_c_sq_sub_one_ne h
  have h1c := ne_of_gt (s1_one_sub_c_pos h)
  have hstep : 2 * c ^ 2 = (1 - c) * (2 * c ^ 2 - 1) ^ 2 := by
    have hpoly := saddle1_equilateral_poly c
    rw [h.root, mul_zero] at hpoly
    linarith
  have hone : 1 + c / (1 - c) = 1 / (1 - c) := by field_simp [h1c]; ring
  have hdiv : (2 * c ^ 2) / (1 - c) ^ 2 =
      ((1 - c) * (2 * c ^ 2 - 1) ^ 2) / (1 - c) ^ 2 :=
    congrArg (fun n => n / (1 - c) ^ 2) hstep
  have hmul : 2 * saddle1CA c ^ 2 = (1 + saddle1CA c) * (2 * c ^ 2 - 1) ^ 2 := by
    rw [s1CA_eq]
    have hleft : 2 * (c / (1 - c)) ^ 2 = 2 * c ^ 2 / (1 - c) ^ 2 := by
      field_simp [h1c]; try ring
    have hmid : ((1 - c) * (2 * c ^ 2 - 1) ^ 2) / (1 - c) ^ 2 =
        (2 * c ^ 2 - 1) ^ 2 / (1 - c) := by
      field_simp [h1c]; try ring
    have hright : (2 * c ^ 2 - 1) ^ 2 / (1 - c) =
        (1 + c / (1 - c)) * (2 * c ^ 2 - 1) ^ 2 := by
      rw [hone]
      ring
    linarith [hleft, hdiv, hmid, hright]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hden2 : (2 * c ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  field_simp [hden2, h2]
  linarith [hmul]

theorem s1T2_unit_vertical {c : ℝ} (h : Saddle1Hyp c) {hz : ℝ}
    (hsq : hz ^ 2 = saddle1Z c ^ 2) :
    saddle1X c ^ 2 + saddle1Y c ^ 2 + hz ^ 2 = 1 := by
  have hxy := saddle1_xy_sq h
  have hid := saddle1_vertical_identity h
  have hz' : hz ^ 2 = (1 - saddle1CA c) / 2 := by rw [hsq, s1Z_sq h]
  calc
    saddle1X c ^ 2 + saddle1Y c ^ 2 + hz ^ 2
        = saddle1CA c ^ 2 / (2 * c ^ 2 - 1) ^ 2 + (1 - saddle1CA c) / 2 := by
          rw [hxy, hz']
      _ = (1 + saddle1CA c) / 2 + (1 - saddle1CA c) / 2 := by rw [hid]
      _ = 1 := by ring

theorem s1T2_unit {c : ℝ} (h : Saddle1Hyp c) (k : Fin 3) :
    dot (v_S1T2 c k) (v_S1T2 c k) = 1 := by
  fin_cases k
  · exact s1T2_unit_apex h
  · unfold v_S1T2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    convert s1T2_unit_vertical h rfl using 1
    ring
  · unfold v_S1T2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have : (-saddle1Z c) ^ 2 = saddle1Z c ^ 2 := by ring
    convert s1T2_unit_vertical h this using 1
    ring

theorem s1T0_dot_01 {c : ℝ} (_h : Saddle1Hyp c) :
    dot (v_S1T0 c 0) (v_S1T0 c 1) = saddle1CA c := by
  unfold v_S1T0 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1T0_dot_02 {c : ℝ} (_h : Saddle1Hyp c) :
    dot (v_S1T0 c 0) (v_S1T0 c 2) = saddle1CA c := by
  unfold v_S1T0 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1T0_dot_12 {c : ℝ} (h : Saddle1Hyp c) :
    dot (v_S1T0 c 1) (v_S1T0 c 2) = saddle1CA c := by
  unfold v_S1T0 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hsa := s1SA_sq h
  have : saddle1SA c * c * saddle1SA c + saddle1CA c * saddle1CA c = saddle1CA c := by
    have : (1 - saddle1CA c ^ 2) * c + saddle1CA c ^ 2 = saddle1CA c := by
      have hca := s1CA_eq c
      have h1c := ne_of_gt (s1_one_sub_c_pos h)
      rw [hca]
      field_simp [h1c]
      try ring
      try (ring_nf; field_simp; ring)
    linear_combination this + c * hsa
  exact this

theorem s1T1_dot_01 {c : ℝ} (_h : Saddle1Hyp c) :
    dot (v_S1T1 c 0) (v_S1T1 c 1) = saddle1CA c := by
  unfold v_S1T1 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1T1_dot_02 {c : ℝ} (_h : Saddle1Hyp c) :
    dot (v_S1T1 c 0) (v_S1T1 c 2) = saddle1CA c := by
  unfold v_S1T1 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1T1_dot_12 {c : ℝ} (h : Saddle1Hyp c) :
    dot (v_S1T1 c 1) (v_S1T1 c 2) = saddle1CA c := by
  unfold v_S1T1 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hsa := s1SA_sq h
  have : saddle1SA c * (saddle1SA c * c) + saddle1CA c * saddle1CA c = saddle1CA c := by
    have : (1 - saddle1CA c ^ 2) * c + saddle1CA c ^ 2 = saddle1CA c := by
      have hca := s1CA_eq c
      have h1c := ne_of_gt (s1_one_sub_c_pos h)
      rw [hca]
      field_simp [h1c]
      try ring
      try (ring_nf; field_simp; ring)
    linear_combination this + c * hsa
  exact this

theorem s1T2_dot_01 {c : ℝ} (h : Saddle1Hyp c) :
    dot (v_S1T2 c 0) (v_S1T2 c 1) = saddle1CA c := by
  have hd := s1_two_c_sq_sub_one_ne h
  unfold v_S1T2 dot saddle1X saddle1Y
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hs := s1S_sq h
  field_simp [hd]
  rw [hs]
  ring_nf at hd ⊢
  try field_simp [hd]
  try ring

theorem s1T2_dot_02 {c : ℝ} (h : Saddle1Hyp c) :
    dot (v_S1T2 c 0) (v_S1T2 c 2) = saddle1CA c := by
  have hd := s1_two_c_sq_sub_one_ne h
  unfold v_S1T2 dot saddle1X saddle1Y
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hs := s1S_sq h
  field_simp [hd]
  rw [hs]
  ring_nf at hd ⊢
  try field_simp [hd]
  try ring

theorem s1T2_dot_12 {c : ℝ} (h : Saddle1Hyp c) :
    dot (v_S1T2 c 1) (v_S1T2 c 2) = saddle1CA c := by
  unfold v_S1T2 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hxy := saddle1_xy_sq h
  have hid := saddle1_vertical_identity h
  have hz := s1Z_sq h
  have hsq : saddle1X c ^ 2 + saddle1Y c ^ 2 - saddle1Z c ^ 2 = saddle1CA c := by
    rw [hxy, hz, hid]
    ring
  convert hsq using 1
  ring

theorem s1T0_det {c : ℝ} (_h : Saddle1Hyp c) :
    det3 (v_S1T0 c 0) (v_S1T0 c 1) (v_S1T0 c 2) =
      saddle1SA c ^ 2 * saddle1S c := by
  unfold v_S1T0 det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s1T1_det {c : ℝ} (_h : Saddle1Hyp c) :
    det3 (v_S1T1 c 0) (v_S1T1 c 1) (v_S1T1 c 2) =
      saddle1SA c ^ 2 * saddle1S c := by
  unfold v_S1T1 det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s1T0_det_pos {c : ℝ} (h : Saddle1Hyp c) :
    0 < det3 (v_S1T0 c 0) (v_S1T0 c 1) (v_S1T0 c 2) := by
  rw [s1T0_det h]
  exact mul_pos (sq_pos_of_pos (s1SA_pos h)) (s1S_pos h)

theorem s1T1_det_pos {c : ℝ} (h : Saddle1Hyp c) :
    0 < det3 (v_S1T1 c 0) (v_S1T1 c 1) (v_S1T1 c 2) := by
  rw [s1T1_det h]
  exact mul_pos (sq_pos_of_pos (s1SA_pos h)) (s1S_pos h)

theorem s1T2_det {c : ℝ} (h : Saddle1Hyp c) :
    det3 (v_S1T2 c 0) (v_S1T2 c 1) (v_S1T2 c 2) =
      -(4 * saddle1Z c * saddle1CA c * c * saddle1S c) / (2 * c ^ 2 - 1) := by
  have hd := s1_two_c_sq_sub_one_ne h
  unfold v_S1T2 det3 dot saddle1X saddle1Y
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  field_simp [hd]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1T2_det_pos {c : ℝ} (h : Saddle1Hyp c) :
    0 < det3 (v_S1T2 c 0) (v_S1T2 c 1) (v_S1T2 c 2) := by
  rw [s1T2_det h]
  have hnum : 0 < 4 * saddle1Z c * saddle1CA c * c * saddle1S c := by
    have hexp : 4 * saddle1Z c * saddle1CA c * c * saddle1S c =
        4 * saddle1Z c * (saddle1CA c * c) * saddle1S c := by ring
    rw [hexp]
    exact mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (s1Z_pos h))
      (mul_pos_of_neg_of_neg (s1CA_neg h) h.lt_zero)) (s1S_pos h)
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hnum) (s1_two_c_sq_sub_one_neg h)

noncomputable def S1T0 (c : ℝ) (h : Saddle1Hyp c) : SphericalTriangle where
  v := v_S1T0 c
  unit_vertices := s1T0_unit h
  pos_oriented := s1T0_det_pos h

noncomputable def S1T1 (c : ℝ) (h : Saddle1Hyp c) : SphericalTriangle where
  v := v_S1T1 c
  unit_vertices := s1T1_unit h
  pos_oriented := s1T1_det_pos h

noncomputable def S1T2 (c : ℝ) (h : Saddle1Hyp c) : SphericalTriangle where
  v := v_S1T2 c
  unit_vertices := s1T2_unit h
  pos_oriented := s1T2_det_pos h

theorem S1T0_equilateral {c : ℝ} (h : Saddle1Hyp c) :
    (S1T0 c h).IsEquilateralWithEdgeCos (saddle1CA c) := by
  refine ⟨s1T0_dot_01 h, s1T0_dot_12 h, ?_⟩
  rw [dot_comm]
  exact s1T0_dot_02 h

theorem S1T1_equilateral {c : ℝ} (h : Saddle1Hyp c) :
    (S1T1 c h).IsEquilateralWithEdgeCos (saddle1CA c) := by
  refine ⟨s1T1_dot_01 h, s1T1_dot_12 h, ?_⟩
  rw [dot_comm]
  exact s1T1_dot_02 h

theorem S1T2_equilateral {c : ℝ} (h : Saddle1Hyp c) :
    (S1T2 c h).IsEquilateralWithEdgeCos (saddle1CA c) := by
  refine ⟨s1T2_dot_01 h, s1T2_dot_12 h, ?_⟩
  rw [dot_comm]
  exact s1T2_dot_02 h

theorem S1T0_sharedNormal {c : ℝ} (h : Saddle1Hyp c) :
    (S1T0 c h).edgeNormal 1 = ![0, -saddle1SA c, 0] := by
  unfold S1T0 v_S1T0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem disjoint_S1T0_S1T1 {c : ℝ} (h : Saddle1Hyp c) :
    DisjointInteriors (S1T0 c h) (S1T1 c h) := by
  apply disjoint_of_edge_separates (S1T0 c h) (S1T1 c h) 1
  intro j
  have hSA : 0 < saddle1SA c := s1SA_pos h
  fin_cases j
  · change dot ((S1T0 c h).edgeNormal 1) ((S1T1 c h).v 0) ≤ 0
    have hdot : dot ((S1T0 c h).edgeNormal 1) ((S1T1 c h).v 0) = 0 := by
      rw [S1T0_sharedNormal h]
      unfold S1T1 v_S1T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith
  · change dot ((S1T0 c h).edgeNormal 1) ((S1T1 c h).v 1) ≤ 0
    have hdot : dot ((S1T0 c h).edgeNormal 1) ((S1T1 c h).v 1) = 0 := by
      rw [S1T0_sharedNormal h]
      unfold S1T1 v_S1T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith
  · change dot ((S1T0 c h).edgeNormal 1) ((S1T1 c h).v 2) ≤ 0
    have hdot : dot ((S1T0 c h).edgeNormal 1) ((S1T1 c h).v 2) =
        -saddle1SA c * (saddle1SA c * saddle1S c) := by
      rw [S1T0_sharedNormal h]
      unfold S1T1 v_S1T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring
    have : 0 ≤ saddle1SA c * (saddle1SA c * saddle1S c) :=
      mul_nonneg (le_of_lt hSA) (mul_nonneg (le_of_lt hSA) (le_of_lt (s1S_pos h)))
    linarith

theorem S1T0_westNormal {c : ℝ} (h : Saddle1Hyp c) :
    (S1T0 c h).edgeNormal 2 =
      ![saddle1SA c * saddle1S c, saddle1SA c * c, 0] := by
  unfold S1T0 v_S1T0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem s1_west_num_pos {c : ℝ} (h : Saddle1Hyp c) :
    0 < 2 * c * saddle1S c * saddle1CA c := by
  have hexp : 2 * c * saddle1S c * saddle1CA c =
      2 * (c * saddle1CA c) * saddle1S c := by ring
  rw [hexp]
  exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (mul_pos_of_neg_of_neg h.lt_zero (s1CA_neg h))) (s1S_pos h)

theorem disjoint_S1T0_S1T2 {c : ℝ} (h : Saddle1Hyp c) :
    DisjointInteriors (S1T0 c h) (S1T2 c h) := by
  apply disjoint_of_edge_separates (S1T0 c h) (S1T2 c h) 2
  intro j
  have hd := s1_two_c_sq_sub_one_ne h
  have hSA : 0 < saddle1SA c := s1SA_pos h
  have hfrac :
      (2 * c * saddle1S c * saddle1CA c) / (2 * c ^ 2 - 1) < 0 :=
    div_neg_of_pos_of_neg (s1_west_num_pos h) (s1_two_c_sq_sub_one_neg h)
  fin_cases j
  · change dot ((S1T0 c h).edgeNormal 2) ((S1T2 c h).v 0) ≤ 0
    have hdot : dot ((S1T0 c h).edgeNormal 2) ((S1T2 c h).v 0) = 0 := by
      rw [S1T0_westNormal h]
      unfold S1T2 v_S1T2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    linarith
  · change dot ((S1T0 c h).edgeNormal 2) ((S1T2 c h).v 1) ≤ 0
    have hdot : dot ((S1T0 c h).edgeNormal 2) ((S1T2 c h).v 1) =
        saddle1SA c * ((2 * c * saddle1S c * saddle1CA c) /
          (2 * c ^ 2 - 1)) := by
      rw [S1T0_westNormal h]
      unfold S1T2 v_S1T2 dot saddle1X saddle1Y
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp [hd]
      try ring
      try (ring_nf; field_simp; ring)
    have : saddle1SA c * ((2 * c * saddle1S c * saddle1CA c) /
        (2 * c ^ 2 - 1)) < 0 :=
      mul_neg_of_pos_of_neg hSA hfrac
    linarith
  · change dot ((S1T0 c h).edgeNormal 2) ((S1T2 c h).v 2) ≤ 0
    have hdot : dot ((S1T0 c h).edgeNormal 2) ((S1T2 c h).v 2) =
        saddle1SA c * ((2 * c * saddle1S c * saddle1CA c) /
          (2 * c ^ 2 - 1)) := by
      rw [S1T0_westNormal h]
      unfold S1T2 v_S1T2 dot saddle1X saddle1Y
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp [hd]
      try ring
      try (ring_nf; field_simp; ring)
    have : saddle1SA c * ((2 * c * saddle1S c * saddle1CA c) /
        (2 * c ^ 2 - 1)) < 0 :=
      mul_neg_of_pos_of_neg hSA hfrac
    linarith

theorem S1T1_eastNormal {c : ℝ} (h : Saddle1Hyp c) :
    (S1T1 c h).edgeNormal 1 =
      ![saddle1SA c * saddle1S c, -saddle1SA c * c, 0] := by
  unfold S1T1 v_S1T1
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem disjoint_S1T1_S1T2 {c : ℝ} (h : Saddle1Hyp c) :
    DisjointInteriors (S1T1 c h) (S1T2 c h) := by
  apply disjoint_of_edge_separates (S1T1 c h) (S1T2 c h) 1
  intro j
  have hd := s1_two_c_sq_sub_one_ne h
  have hSA : 0 < saddle1SA c := s1SA_pos h
  fin_cases j
  · change dot ((S1T1 c h).edgeNormal 1) ((S1T2 c h).v 0) ≤ 0
    have hdot : dot ((S1T1 c h).edgeNormal 1) ((S1T2 c h).v 0) =
        2 * saddle1SA c * saddle1S c * c := by
      rw [S1T1_eastNormal h]
      unfold S1T2 v_S1T2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have : 2 * saddle1SA c * saddle1S c * c < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hSA) (s1S_pos h)) h.lt_zero
    linarith
  · change dot ((S1T1 c h).edgeNormal 1) ((S1T2 c h).v 1) ≤ 0
    have hdot : dot ((S1T1 c h).edgeNormal 1) ((S1T2 c h).v 1) = 0 := by
      rw [S1T1_eastNormal h]
      unfold S1T2 v_S1T2 dot saddle1X saddle1Y
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp [hd]
      try ring
      try (ring_nf; field_simp; ring)
    linarith
  · change dot ((S1T1 c h).edgeNormal 1) ((S1T2 c h).v 2) ≤ 0
    have hdot : dot ((S1T1 c h).edgeNormal 1) ((S1T2 c h).v 2) = 0 := by
      rw [S1T1_eastNormal h]
      unfold S1T2 v_S1T2 dot saddle1X saddle1Y
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp [hd]
      try ring
      try (ring_nf; field_simp; ring)
    linarith

def n3Saddle1Triangles (c : ℝ) (h : Saddle1Hyp c) : Fin 3 → SphericalTriangle
  | ⟨0, _⟩ => S1T0 c h
  | ⟨1, _⟩ => S1T1 c h
  | ⟨2, _⟩ => S1T2 c h

/-- **Saddle 1 packing.** For any root `c` of `saddle1Quartic` in `(-1/2, 0)`,
    the polar pair plus tilted equatorial triangle is a valid packing of
    three congruent equilateral spherical triangles at edge cosine
    `saddle1CA c = c / (1 - c)`. -/
def n3Saddle1Packing (c : ℝ) (h : Saddle1Hyp c) :
    ThreeTrianglePacking (saddle1CA c) where
  triangles := n3Saddle1Triangles c h
  equilateral := by
    intro i
    fin_cases i
    · exact S1T0_equilateral h
    · exact S1T1_equilateral h
    · exact S1T2_equilateral h
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · simpa [n3Saddle1Triangles] using disjoint_S1T0_S1T1 h
    · simpa [n3Saddle1Triangles] using disjoint_S1T0_S1T2 h
    · simpa [n3Saddle1Triangles] using (disjoint_S1T0_S1T1 h).symm
    · contradiction
    · simpa [n3Saddle1Triangles] using disjoint_S1T1_S1T2 h
    · simpa [n3Saddle1Triangles] using (disjoint_S1T0_S1T2 h).symm
    · simpa [n3Saddle1Triangles] using (disjoint_S1T1_S1T2 h).symm
    · contradiction

/-- There exists a Saddle 1 vertex cosine: a root of the quartic in
    `(-1/2, 0)` is guaranteed by the certified rational bracket
    `saddle1_root_rational_bounds` and the intermediate value theorem.
    Uniqueness is `saddle1_root_unique` / `saddle1_root_existsUnique`. -/
theorem saddle1_root_exists : ∃ c, Saddle1Hyp c := by
  let a : ℝ := -4734826641 / 10000000000
  let b : ℝ := -4734826640 / 10000000000
  have hab : a ≤ b := by norm_num
  have hcont : Continuous saddle1Quartic := by
    unfold saddle1Quartic
    continuity
  have hbds := saddle1_root_rational_bounds
  have hmem : (0 : ℝ) ∈ Set.Icc (saddle1Quartic b) (saddle1Quartic a) :=
    ⟨le_of_lt hbds.2, le_of_lt hbds.1⟩
  have hin := intermediate_value_Icc' hab hcont.continuousOn hmem
  rcases hin with ⟨c, hcI, hQ⟩
  refine ⟨c, ?_, ?_, hQ⟩
  · exact lt_of_lt_of_le (by norm_num : (-1 / 2 : ℝ) < a) hcI.1
  · exact lt_of_le_of_lt hcI.2 (by norm_num : b < 0)

/-! ### Saddle 1 is not a local minimum of `θ_max`

A positive yaw of `T₂` about the z-axis moves its equatorial apex, which
sits on `T₀`'s western meridian, into the open cone of `T₀`. The open
interiors therefore meet at the saddle angle, so `θ_max` of the yawed
arrangement is strictly smaller than the Saddle 1 size. The yaw may be
taken arbitrarily small (Pythagorean family). -/

noncomputable def S1T2_rot (c : ℝ) (h : Saddle1Hyp c) (cc ss : ℝ)
    (hcs : cc ^ 2 + ss ^ 2 = 1) : SphericalTriangle where
  v := fun k => rotZVec cc ss (v_S1T2 c k)
  unit_vertices := fun k =>
    rotZVec_unit cc ss (v_S1T2 c k) hcs (s1T2_unit h k)
  pos_oriented := by
    rw [rotZVec_det3 cc ss (v_S1T2 c 0) (v_S1T2 c 1) (v_S1T2 c 2) hcs]
    exact s1T2_det_pos h

theorem S1T2_rot_apex (c : ℝ) (h : Saddle1Hyp c) (cc ss : ℝ)
    (hcs : cc ^ 2 + ss ^ 2 = 1) :
    (S1T2_rot c h cc ss hcs).v 0 =
      ![cc * c + ss * saddle1S c, ss * c - cc * saddle1S c, 0] := by
  unfold S1T2_rot rotZVec v_S1T2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  try ring

theorem S1T0_southNormal {c : ℝ} (h : Saddle1Hyp c) :
    (S1T0 c h).edgeNormal 0 =
      ![-saddle1CA c * saddle1SA c * saddle1S c,
        saddle1SA c * saddle1CA c * (1 - c),
        saddle1SA c ^ 2 * saddle1S c] := by
  unfold S1T0 v_S1T0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  repeat' (first | constructor | ring | rfl)

/-- Dot of `T₀`'s shared-edge normal with the yawed apex. -/
theorem s1T0_n1_dot_yawed_apex {c : ℝ} (h : Saddle1Hyp c) (cc ss : ℝ) :
    dot ((S1T0 c h).edgeNormal 1)
      (![cc * c + ss * saddle1S c, ss * c - cc * saddle1S c, 0] : Vec3) =
      saddle1SA c * (cc * saddle1S c - ss * c) := by
  rw [S1T0_sharedNormal h]
  unfold dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- Dot of `T₀`'s western-meridian normal with the yawed apex: `sa * ss`. -/
theorem s1T0_n2_dot_yawed_apex {c : ℝ} (h : Saddle1Hyp c) (cc ss : ℝ) :
    dot ((S1T0 c h).edgeNormal 2)
      (![cc * c + ss * saddle1S c, ss * c - cc * saddle1S c, 0] : Vec3) =
      saddle1SA c * ss := by
  rw [S1T0_westNormal h]
  unfold dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hs := s1S_sq h
  ring_nf
  rw [hs]
  ring

theorem s1T0_n0_dot_yawed_apex {c : ℝ} (h : Saddle1Hyp c) (cc ss : ℝ) :
    dot ((S1T0 c h).edgeNormal 0)
      (![cc * c + ss * saddle1S c, ss * c - cc * saddle1S c, 0] : Vec3) =
      saddle1SA c * saddle1CA c *
        (-cc * saddle1S c + ss * (c - 1)) := by
  rw [S1T0_southNormal h]
  unfold dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hs := s1S_sq h
  ring_nf
  rw [hs]
  ring

/-- For every first-quadrant yaw (`0 ≤ cos`, `0 < sin`), the yawed apex of
    `T₂` lies in the open cone of `T₀`. -/
theorem s1T0_openCone_yawed_apex {c : ℝ} (h : Saddle1Hyp c)
    {cc ss : ℝ} (_hcs : cc ^ 2 + ss ^ 2 = 1) (hcc : 0 ≤ cc) (hss : 0 < ss) :
    ∀ i : Fin 3, 0 <
      dot ((S1T0 c h).edgeNormal i)
        (![cc * c + ss * saddle1S c, ss * c - cc * saddle1S c, 0] : Vec3) := by
  intro i
  have hSA : 0 < saddle1SA c := s1SA_pos h
  have hS : 0 < saddle1S c := s1S_pos h
  fin_cases i
  · change 0 <
      dot ((S1T0 c h).edgeNormal 0)
        (![cc * c + ss * saddle1S c, ss * c - cc * saddle1S c, 0] : Vec3)
    rw [s1T0_n0_dot_yawed_apex h]
    have hfac : -cc * saddle1S c + ss * (c - 1) < 0 := by
      have : ss * (c - 1) < 0 :=
        mul_neg_of_pos_of_neg hss (sub_neg.mpr (s1_c_lt_one h))
      have : 0 ≤ cc * saddle1S c := mul_nonneg hcc (le_of_lt hS)
      linarith
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hSA (s1CA_neg h)) hfac
  · change 0 <
      dot ((S1T0 c h).edgeNormal 1)
        (![cc * c + ss * saddle1S c, ss * c - cc * saddle1S c, 0] : Vec3)
    rw [s1T0_n1_dot_yawed_apex h]
    have hlin : 0 < cc * saddle1S c - ss * c := by
      have : 0 ≤ cc * saddle1S c := mul_nonneg hcc (le_of_lt hS)
      have : 0 < -ss * c := by
        have : ss * c < 0 := mul_neg_of_pos_of_neg hss h.lt_zero
        linarith
      linarith
    exact mul_pos hSA hlin
  · change 0 <
      dot ((S1T0 c h).edgeNormal 2)
        (![cc * c + ss * saddle1S c, ss * c - cc * saddle1S c, 0] : Vec3)
    rw [s1T0_n2_dot_yawed_apex h]
    exact mul_pos hSA hss

/-- **Saddle 1 is not a local minimum of `θ_max`.** Any first-quadrant yaw
    of `T₂` about the z-axis puts the yawed apex in the open cone of `T₀`,
    so the open interiors meet at the saddle angle and the yawed
    arrangement is infeasible. Hence `θ_max` along this direction is
    strictly smaller than the Saddle 1 size. -/
theorem saddle1_yaw_not_feasible {c : ℝ} (h : Saddle1Hyp c)
    {cc ss : ℝ} (hcs : cc ^ 2 + ss ^ 2 = 1) (hcc : 0 ≤ cc) (hss : 0 < ss) :
    ¬ DisjointInteriors (S1T0 c h) (S1T2_rot c h cc ss hcs) := by
  intro hdisj
  apply not_disjoint_of_vertex_in_openCone (S1T2_rot c h cc ss hcs) (S1T0 c h) 0
  · intro i
    have := s1T0_openCone_yawed_apex h hcs hcc hss i
    simpa [S1T2_rot_apex c h cc ss hcs] using this
  · exact DisjointInteriors.symm hdisj

theorem saddle2YawC_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ saddle2YawC n := by
  unfold saddle2YawC
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.succ_le_of_lt hn)
  exact div_nonneg (by nlinarith) (by nlinarith)

/-- An explicit 5-12-13 yaw (about `22.62°`) of `T₂` meets `T₀`. -/
def s1YawC : ℝ := 12 / 13
def s1YawS : ℝ := 5 / 13

theorem s1Yaw_unit : s1YawC ^ 2 + s1YawS ^ 2 = 1 := by
  unfold s1YawC s1YawS
  norm_num

theorem s1YawC_nonneg : 0 ≤ s1YawC := by
  unfold s1YawC
  norm_num

theorem s1YawS_pos : 0 < s1YawS := by
  unfold s1YawS
  norm_num

theorem saddle1_not_local_min {c : ℝ} (h : Saddle1Hyp c) :
    ¬ DisjointInteriors (S1T0 c h) (S1T2_rot c h s1YawC s1YawS s1Yaw_unit) :=
  saddle1_yaw_not_feasible h s1Yaw_unit s1YawC_nonneg s1YawS_pos

/-- Arbitrarily small yaws of `T₂` are infeasible at the saddle angle: the
    Pythagorean family tends to the identity, and each is a collision
    between `T₀` and the yawed `T₂`. -/
theorem saddle1_not_local_min_family {c : ℝ} (h : Saddle1Hyp c)
    {n : ℕ} (hn : 0 < n) :
    ¬ DisjointInteriors (S1T0 c h)
      (S1T2_rot c h (saddle2YawC n) (saddle2YawS n) (saddle2Yaw_unit n)) :=
  saddle1_yaw_not_feasible h (saddle2Yaw_unit n) (saddle2YawC_nonneg hn)
    (saddle2YawS_pos hn)

/-! ### Saddle 1 is not a local maximum of `θ_max`

The polar pair `T₀`, `T₁` is valid for every vertex cosine in `(-1/2, 0)`,
not only at the quartic root. Keeping the same meridian contacts, `T₂` may
roll off the equator. The roll parameter is
`μ = saddle1Quartic c / (8 c⁴ (1 - c))`, which is nonnegative precisely when
the quartic is, vanishes at a Saddle 1 root, and is strictly positive for
vertex cosines to the left of every such root. The resulting packings have
strictly smaller edge cosine (hence strictly larger size) and approach the
saddle as `μ → 0`. -/

/-- A vertex cosine in `(-1/2, 0)` at which the rolled-meridian `T₂` is real:
    the Saddle 1 quartic is nonnegative, so the roll parameter `μ` is. -/
structure S1RollHyp (c : ℝ) : Prop where
  gt_neg_half : (-1 / 2 : ℝ) < c
  lt_zero : c < 0
  quartic_nonneg : 0 ≤ saddle1Quartic c

theorem s1r_c_lt_one {c : ℝ} (h : S1RollHyp c) : c < 1 :=
  lt_trans h.lt_zero (by norm_num)

theorem s1r_c_gt_neg_one {c : ℝ} (h : S1RollHyp c) : -1 < c :=
  lt_trans (by norm_num : (-1 : ℝ) < -1 / 2) h.gt_neg_half

theorem s1r_one_sub_c_pos {c : ℝ} (h : S1RollHyp c) : 0 < 1 - c :=
  sub_pos.mpr (s1r_c_lt_one h)

theorem s1r_c_ne_zero {c : ℝ} (h : S1RollHyp c) : c ≠ 0 :=
  ne_of_lt h.lt_zero

theorem s1r_c_sq_lt_quarter {c : ℝ} (h : S1RollHyp c) : c ^ 2 < 1 / 4 := by
  have hdiff : c ^ 2 - (1 / 4 : ℝ) = (c - 1 / 2) * (c + 1 / 2) := by ring
  have hneg : (c - 1 / 2) * (c + 1 / 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [h.lt_zero]) (by linarith [h.gt_neg_half])
  linarith [hdiff]

theorem s1r_one_sub_c_sq_pos {c : ℝ} (h : S1RollHyp c) : 0 < 1 - c ^ 2 := by
  linarith [s1r_c_sq_lt_quarter h]

theorem s1r_two_c_sq_sub_one_neg {c : ℝ} (h : S1RollHyp c) : 2 * c ^ 2 - 1 < 0 := by
  linarith [s1r_c_sq_lt_quarter h]

theorem s1r_two_c_sq_sub_one_ne {c : ℝ} (h : S1RollHyp c) : 2 * c ^ 2 - 1 ≠ 0 :=
  ne_of_lt (s1r_two_c_sq_sub_one_neg h)

theorem s1rS_sq {c : ℝ} (h : S1RollHyp c) : saddle1S c ^ 2 = 1 - c ^ 2 :=
  Real.sq_sqrt (le_of_lt (s1r_one_sub_c_sq_pos h))

theorem s1rS_pos {c : ℝ} (h : S1RollHyp c) : 0 < saddle1S c :=
  Real.sqrt_pos.mpr (s1r_one_sub_c_sq_pos h)

theorem s1rCA_neg {c : ℝ} (h : S1RollHyp c) : saddle1CA c < 0 := by
  rw [s1CA_eq]
  exact div_neg_of_neg_of_pos h.lt_zero (s1r_one_sub_c_pos h)

theorem s1rCA_gt_neg_third {c : ℝ} (h : S1RollHyp c) :
    (-1 / 3 : ℝ) < saddle1CA c := by
  have hden : 0 < 1 - c := s1r_one_sub_c_pos h
  have hnum : 0 < 2 * c + 1 := by linarith [h.gt_neg_half]
  have hsum : saddle1CA c + 1 / 3 = (2 * c + 1) / (3 * (1 - c)) := by
    rw [s1CA_eq]; field_simp [ne_of_gt hden]; ring
  have : 0 < saddle1CA c + 1 / 3 := by
    rw [hsum]
    exact div_pos hnum (mul_pos (by norm_num) hden)
  linarith

theorem s1rCA_gt_neg_one {c : ℝ} (h : S1RollHyp c) : -1 < saddle1CA c :=
  lt_trans (by norm_num : (-1 : ℝ) < -1 / 3) (s1rCA_gt_neg_third h)

theorem s1rCA_lt_one {c : ℝ} (h : S1RollHyp c) : saddle1CA c < 1 :=
  lt_trans (s1rCA_neg h) (by norm_num)

theorem s1r_one_sub_CA_pos {c : ℝ} (h : S1RollHyp c) : 0 < 1 - saddle1CA c :=
  sub_pos.mpr (s1rCA_lt_one h)

theorem s1r_one_add_CA_pos {c : ℝ} (h : S1RollHyp c) : 0 < 1 + saddle1CA c :=
  by linarith [s1rCA_gt_neg_one h]

theorem s1r_CA_sq_lt_one {c : ℝ} (h : S1RollHyp c) : saddle1CA c ^ 2 < 1 := by
  have habs : |saddle1CA c| < 1 :=
    abs_lt.mpr ⟨s1rCA_gt_neg_one h, s1rCA_lt_one h⟩
  have := (sq_lt_one_iff₀ (abs_nonneg (saddle1CA c))).mpr habs
  simpa [sq_abs] using this

theorem s1rSA_sq {c : ℝ} (h : S1RollHyp c) :
    saddle1SA c ^ 2 = 1 - saddle1CA c ^ 2 :=
  Real.sq_sqrt (le_of_lt (sub_pos.mpr (s1r_CA_sq_lt_one h)))

theorem s1rSA_pos {c : ℝ} (h : S1RollHyp c) : 0 < saddle1SA c :=
  Real.sqrt_pos.mpr (sub_pos.mpr (s1r_CA_sq_lt_one h))

theorem s1rZ_sq {c : ℝ} (h : S1RollHyp c) :
    saddle1Z c ^ 2 = (1 - saddle1CA c) / 2 :=
  Real.sq_sqrt (div_nonneg (le_of_lt (s1r_one_sub_CA_pos h)) (by norm_num))

theorem s1rZ_pos {c : ℝ} (h : S1RollHyp c) : 0 < saddle1Z c :=
  Real.sqrt_pos.mpr (div_pos (s1r_one_sub_CA_pos h) (by norm_num))

/-- Roll parameter `μ = sin² m`. Nonnegative on `S1RollHyp`, and zero if and
    only if `c` is a root of the Saddle 1 quartic. -/
def s1Mu (c : ℝ) : ℝ := saddle1Quartic c / (8 * c ^ 4 * (1 - c))

/-- Cosine of half the edge angle: `cos(α/2) = √((1 + cos a)/2)`. -/
def s1CHalf (c : ℝ) : ℝ := Real.sqrt ((1 + saddle1CA c) / 2)

theorem s1CHalf_sq {c : ℝ} (h : S1RollHyp c) :
    s1CHalf c ^ 2 = (1 + saddle1CA c) / 2 :=
  Real.sq_sqrt (div_nonneg (le_of_lt (s1r_one_add_CA_pos h)) (by norm_num))

theorem s1CHalf_pos {c : ℝ} (h : S1RollHyp c) : 0 < s1CHalf c :=
  Real.sqrt_pos.mpr (div_pos (s1r_one_add_CA_pos h) (by norm_num))

theorem s1CHalf_ne {c : ℝ} (h : S1RollHyp c) : s1CHalf c ≠ 0 :=
  ne_of_gt (s1CHalf_pos h)

theorem s1_half_sq_add {c : ℝ} (h : S1RollHyp c) :
    s1CHalf c ^ 2 + saddle1Z c ^ 2 = 1 := by
  rw [s1CHalf_sq h, s1rZ_sq h]
  ring

theorem s1Mu_den_pos {c : ℝ} (h : S1RollHyp c) : 0 < 8 * c ^ 4 * (1 - c) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero (s1r_c_ne_zero h)
  have hc4 : 0 < c ^ 4 := by
    have : c ^ 4 = (c ^ 2) ^ 2 := by ring
    rw [this]
    exact sq_pos_of_pos hc2
  exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hc4) (s1r_one_sub_c_pos h)

theorem s1Mu_nonneg {c : ℝ} (h : S1RollHyp c) : 0 ≤ s1Mu c :=
  div_nonneg h.quartic_nonneg (le_of_lt (s1Mu_den_pos h))

theorem s1_one_sub_mu_num (c : ℝ) :
    (8 * c ^ 4 * (1 - c)) - saddle1Quartic c =
      (1 - 2 * c) * (2 * c ^ 2 - 1) ^ 2 := by
  unfold saddle1Quartic
  ring

theorem s1Mu_lt_one {c : ℝ} (h : S1RollHyp c) : s1Mu c < 1 := by
  have hden : 0 < 8 * c ^ 4 * (1 - c) := s1Mu_den_pos h
  have hnum : 0 < (8 * c ^ 4 * (1 - c)) - saddle1Quartic c := by
    rw [s1_one_sub_mu_num]
    exact mul_pos (by linarith [h.lt_zero] : 0 < 1 - 2 * c)
      (sq_pos_of_ne_zero (s1r_two_c_sq_sub_one_ne h))
  have : saddle1Quartic c / (8 * c ^ 4 * (1 - c)) < 1 :=
    (div_lt_one hden).mpr (lt_of_sub_pos hnum)
  simpa [s1Mu] using this

theorem s1Mu_lt_one' {c : ℝ} (h : S1RollHyp c) : 0 < 1 - s1Mu c :=
  sub_pos.mpr (s1Mu_lt_one h)

theorem s1Mu_eq_zero_iff {c : ℝ} (h : S1RollHyp c) :
    s1Mu c = 0 ↔ saddle1Quartic c = 0 := by
  unfold s1Mu
  constructor
  · intro hz
    exact (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt (s1Mu_den_pos h))
  · intro hQ
    rw [hQ, zero_div]

/-- `(1 + cos a)/2 - μ ≥ 0`, so `cos(m - α/2) ≥ 0` along the family. -/
theorem s1_CHalf_sq_sub_mu {c : ℝ} (h : S1RollHyp c) :
    s1CHalf c ^ 2 - s1Mu c =
      (2 * c - 1) ^ 2 * (2 * c + 1) / (8 * c ^ 4 * (1 - c)) := by
  have h1c := ne_of_gt (s1r_one_sub_c_pos h)
  have hden := ne_of_gt (s1Mu_den_pos h)
  rw [s1CHalf_sq h, s1CA_eq, s1Mu]
  have hid :
      (1 + c / (1 - c)) / 2 - saddle1Quartic c / (8 * c ^ 4 * (1 - c)) =
        (2 * c - 1) ^ 2 * (2 * c + 1) / (8 * c ^ 4 * (1 - c)) := by
    field_simp [h1c, hden, s1r_c_ne_zero h]
    unfold saddle1Quartic
    ring
  exact hid

theorem s1_CHalf_sq_sub_mu_nonneg {c : ℝ} (h : S1RollHyp c) :
    0 ≤ s1CHalf c ^ 2 - s1Mu c := by
  rw [s1_CHalf_sq_sub_mu h]
  exact div_nonneg
    (mul_nonneg (sq_nonneg _) (le_of_lt (by linarith [h.gt_neg_half] : 0 < 2 * c + 1)))
    (le_of_lt (s1Mu_den_pos h))

def s1SM (c : ℝ) : ℝ := -Real.sqrt (s1Mu c)

def s1CM (c : ℝ) : ℝ := Real.sqrt (1 - s1Mu c)

theorem s1SM_sq {c : ℝ} (h : S1RollHyp c) : s1SM c ^ 2 = s1Mu c := by
  unfold s1SM
  have : (-Real.sqrt (s1Mu c)) ^ 2 = Real.sqrt (s1Mu c) ^ 2 := by ring
  rw [this, Real.sq_sqrt (s1Mu_nonneg h)]

theorem s1CM_sq {c : ℝ} (h : S1RollHyp c) : s1CM c ^ 2 = 1 - s1Mu c :=
  Real.sq_sqrt (le_of_lt (s1Mu_lt_one' h))

theorem s1CM_pos {c : ℝ} (h : S1RollHyp c) : 0 < s1CM c :=
  Real.sqrt_pos.mpr (s1Mu_lt_one' h)

theorem s1_roll_unit {c : ℝ} (h : S1RollHyp c) :
    s1SM c ^ 2 + s1CM c ^ 2 = 1 := by
  rw [s1SM_sq h, s1CM_sq h]
  ring

def s1SinA (c : ℝ) : ℝ := saddle1CA c * s1SM c / s1CHalf c

def s1CosA (c : ℝ) : ℝ :=
  saddle1CA c * s1CM c / ((2 * c ^ 2 - 1) * s1CHalf c)

def s1SinB (c : ℝ) : ℝ := s1SM c * s1CHalf c + s1CM c * saddle1Z c

def s1CosB (c : ℝ) : ℝ := s1CM c * s1CHalf c - s1SM c * saddle1Z c

def s1SinG (c : ℝ) : ℝ := s1SM c * s1CHalf c - s1CM c * saddle1Z c

def s1CosG (c : ℝ) : ℝ := s1CM c * s1CHalf c + s1SM c * saddle1Z c

/-- Auxiliary identity for `sin² a + cos² a = 1`. -/
theorem s1_unitA_poly (c : ℝ) :
    2 * c ^ 2 - saddle1Quartic c * (1 + c) = (2 * c ^ 2 - 1) ^ 2 * (1 - c) := by
  unfold saddle1Quartic
  ring

/-- Cleared-denominator form of `sin² a + cos² a = 1`. -/
theorem s1_unitA_clear (c : ℝ) :
    2 * c ^ 2 *
        (saddle1Quartic c * (2 * c ^ 2 - 1) ^ 2 +
          (8 * c ^ 4 * (1 - c) - saddle1Quartic c)) =
      (1 - c) * (2 * c ^ 2 - 1) ^ 2 * (8 * c ^ 4 * (1 - c)) := by
  unfold saddle1Quartic
  ring

theorem s1SinA_sq_add_CosA_sq {c : ℝ} (h : S1RollHyp c) :
    s1SinA c ^ 2 + s1CosA c ^ 2 = 1 := by
  have hk := s1r_two_c_sq_sub_one_ne h
  have hch := s1CHalf_ne h
  have h1c := ne_of_gt (s1r_one_sub_c_pos h)
  have hc := s1r_c_ne_zero h
  have hdenμ := ne_of_gt (s1Mu_den_pos h)
  have hca : saddle1CA c ≠ 0 := ne_of_lt (s1rCA_neg h)
  unfold s1SinA s1CosA
  have hsum :
      (saddle1CA c * s1SM c / s1CHalf c) ^ 2 +
        (saddle1CA c * s1CM c / ((2 * c ^ 2 - 1) * s1CHalf c)) ^ 2 =
        saddle1CA c ^ 2 / s1CHalf c ^ 2 *
          (s1SM c ^ 2 + s1CM c ^ 2 / (2 * c ^ 2 - 1) ^ 2) := by
    field_simp [hch, hk]
    try ring
    try (ring_nf; field_simp; ring)
  rw [hsum, s1SM_sq h, s1CM_sq h]
  -- Reduce to ca² / CHalf² * (μ + (1-μ)/k²) = 1,
  -- i.e. ca² * (μ k² + 1 - μ) = CHalf² k².
  have hchsq := s1CHalf_sq h
  have hcleared := s1_unitA_clear c
  have hone : (1 + saddle1CA c) / 2 = 1 / (2 * (1 - c)) := by
    rw [s1CA_eq]
    field_simp [h1c]
    try ring
    try (ring_nf; field_simp; ring)
  have hinner :
      s1Mu c * (2 * c ^ 2 - 1) ^ 2 + (1 - s1Mu c) =
        (saddle1Quartic c * (2 * c ^ 2 - 1) ^ 2 +
          (8 * c ^ 4 * (1 - c) - saddle1Quartic c)) /
          (8 * c ^ 4 * (1 - c)) := by
    unfold s1Mu
    field_simp [hdenμ]
    try ring
    try (ring_nf; field_simp; ring)
  have htarget :
      saddle1CA c ^ 2 *
          (s1Mu c * (2 * c ^ 2 - 1) ^ 2 + (1 - s1Mu c)) =
        s1CHalf c ^ 2 * (2 * c ^ 2 - 1) ^ 2 := by
    rw [s1CA_eq, s1CHalf_sq h, hone, hinner]
    have hsq : (c / (1 - c)) ^ 2 = c ^ 2 / (1 - c) ^ 2 := by
      field_simp [h1c]; try ring
    rw [hsq, div_mul_div_comm]
    -- (c² * num) / ((1-c)² * den) = (1/(2(1-c))) * k²
    have hR : 1 / (2 * (1 - c)) * (2 * c ^ 2 - 1) ^ 2 =
        (2 * c ^ 2 - 1) ^ 2 / (2 * (1 - c)) := by
      ring
    rw [hR]
    refine (div_eq_div_iff
        (mul_ne_zero (pow_ne_zero 2 h1c) hdenμ)
        (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (s1r_one_sub_c_pos h)))).mpr ?_
    -- c² * num * 2 (1-c) = k² * (1-c)² * den
    have hmul := congrArg (fun t => t * (1 - c)) hcleared
    -- hcleared: 2 c² num = (1-c) k² den
    -- times (1-c): 2 c² num (1-c) = (1-c)² k² den
    convert hmul using 1 <;> ring
  have hden2 : s1CHalf c ^ 2 ≠ 0 := pow_ne_zero 2 hch
  have hk2 : (2 * c ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have : saddle1CA c ^ 2 / s1CHalf c ^ 2 *
      (s1Mu c + (1 - s1Mu c) / (2 * c ^ 2 - 1) ^ 2) = 1 := by
    have hre :
        s1Mu c + (1 - s1Mu c) / (2 * c ^ 2 - 1) ^ 2 =
          (s1Mu c * (2 * c ^ 2 - 1) ^ 2 + (1 - s1Mu c)) / (2 * c ^ 2 - 1) ^ 2 := by
      field_simp [hk2]
      try ring
      try (ring_nf; field_simp; ring)
    rw [hre, div_mul_div_comm]
    refine (div_eq_one_iff_eq (mul_ne_zero hden2 hk2)).mpr ?_
    exact htarget
  exact this

theorem s1SinB_sq_add_CosB_sq {c : ℝ} (h : S1RollHyp c) :
    s1SinB c ^ 2 + s1CosB c ^ 2 = 1 := by
  unfold s1SinB s1CosB
  have h1 := s1_roll_unit h
  have h2 := s1_half_sq_add h
  have hexp :
      (s1SM c * s1CHalf c + s1CM c * saddle1Z c) ^ 2 +
        (s1CM c * s1CHalf c - s1SM c * saddle1Z c) ^ 2 =
        (s1SM c ^ 2 + s1CM c ^ 2) * (s1CHalf c ^ 2 + saddle1Z c ^ 2) := by
    ring
  rw [hexp, h1, h2]
  ring

theorem s1SinG_sq_add_CosG_sq {c : ℝ} (h : S1RollHyp c) :
    s1SinG c ^ 2 + s1CosG c ^ 2 = 1 := by
  unfold s1SinG s1CosG
  have h1 := s1_roll_unit h
  have h2 := s1_half_sq_add h
  have hexp :
      (s1SM c * s1CHalf c - s1CM c * saddle1Z c) ^ 2 +
        (s1CM c * s1CHalf c + s1SM c * saddle1Z c) ^ 2 =
        (s1SM c ^ 2 + s1CM c ^ 2) * (s1CHalf c ^ 2 + saddle1Z c ^ 2) := by
    ring
  rw [hexp, h1, h2]
  ring

def v_S1RollT2 (c : ℝ) : Fin 3 → Vec3
  | ⟨0, _⟩ => ![s1CosA c * c, -s1CosA c * saddle1S c, s1SinA c]
  | ⟨1, _⟩ => ![s1CosB c * c, s1CosB c * saddle1S c, s1SinB c]
  | ⟨2, _⟩ => ![s1CosG c * c, s1CosG c * saddle1S c, s1SinG c]

theorem s1rT0_unit {c : ℝ} (h : S1RollHyp c) (k : Fin 3) :
    dot (v_S1T0 c k) (v_S1T0 c k) = 1 := by
  fin_cases k
  · unfold v_S1T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · unfold v_S1T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsa := s1rSA_sq h
    have hs := s1rS_sq h
    ring_nf
    rw [hs, hsa]
    ring
  · unfold v_S1T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsa := s1rSA_sq h
    ring_nf
    rw [hsa]
    ring

theorem s1rT1_unit {c : ℝ} (h : S1RollHyp c) (k : Fin 3) :
    dot (v_S1T1 c k) (v_S1T1 c k) = 1 := by
  fin_cases k
  · unfold v_S1T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · unfold v_S1T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsa := s1rSA_sq h
    ring_nf
    rw [hsa]
    ring
  · unfold v_S1T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsa := s1rSA_sq h
    have hs := s1rS_sq h
    ring_nf
    rw [hs, hsa]
    ring

theorem s1rT2_unit {c : ℝ} (h : S1RollHyp c) (k : Fin 3) :
    dot (v_S1RollT2 c k) (v_S1RollT2 c k) = 1 := by
  have hs := s1rS_sq h
  fin_cases k
  · unfold v_S1RollT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s1SinA_sq_add_CosA_sq h
    ring_nf
    rw [hs]
    ring_nf
    linarith [hu]
  · unfold v_S1RollT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s1SinB_sq_add_CosB_sq h
    ring_nf
    rw [hs]
    ring_nf
    linarith [hu]
  · unfold v_S1RollT2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hu := s1SinG_sq_add_CosG_sq h
    ring_nf
    rw [hs]
    ring_nf
    linarith [hu]

theorem s1rT0_dot_01 {c : ℝ} (_h : S1RollHyp c) :
    dot (v_S1T0 c 0) (v_S1T0 c 1) = saddle1CA c := by
  unfold v_S1T0 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1rT0_dot_02 {c : ℝ} (_h : S1RollHyp c) :
    dot (v_S1T0 c 0) (v_S1T0 c 2) = saddle1CA c := by
  unfold v_S1T0 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1rT0_dot_12 {c : ℝ} (h : S1RollHyp c) :
    dot (v_S1T0 c 1) (v_S1T0 c 2) = saddle1CA c := by
  unfold v_S1T0 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hsa := s1rSA_sq h
  have : saddle1SA c * c * saddle1SA c + saddle1CA c * saddle1CA c = saddle1CA c := by
    have : (1 - saddle1CA c ^ 2) * c + saddle1CA c ^ 2 = saddle1CA c := by
      have hca := s1CA_eq c
      have h1c := ne_of_gt (s1r_one_sub_c_pos h)
      rw [hca]
      field_simp [h1c]
      try ring
      try (ring_nf; field_simp; ring)
    linear_combination this + c * hsa
  exact this

theorem s1rT1_dot_01 {c : ℝ} (_h : S1RollHyp c) :
    dot (v_S1T1 c 0) (v_S1T1 c 1) = saddle1CA c := by
  unfold v_S1T1 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1rT1_dot_02 {c : ℝ} (_h : S1RollHyp c) :
    dot (v_S1T1 c 0) (v_S1T1 c 2) = saddle1CA c := by
  unfold v_S1T1 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1rT1_dot_12 {c : ℝ} (h : S1RollHyp c) :
    dot (v_S1T1 c 1) (v_S1T1 c 2) = saddle1CA c := by
  unfold v_S1T1 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hsa := s1rSA_sq h
  have : saddle1SA c * (saddle1SA c * c) + saddle1CA c * saddle1CA c = saddle1CA c := by
    have : (1 - saddle1CA c ^ 2) * c + saddle1CA c ^ 2 = saddle1CA c := by
      have hca := s1CA_eq c
      have h1c := ne_of_gt (s1r_one_sub_c_pos h)
      rw [hca]
      field_simp [h1c]
      try ring
      try (ring_nf; field_simp; ring)
    linear_combination this + c * hsa
  exact this

theorem s1r_k_mul_CosA {c : ℝ} (h : S1RollHyp c) :
    s1CosA c * (2 * c ^ 2 - 1) = saddle1CA c * s1CM c / s1CHalf c := by
  have hk := s1r_two_c_sq_sub_one_ne h
  have hch := s1CHalf_ne h
  unfold s1CosA
  field_simp [hk, hch]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1r_dot_AB {c : ℝ} (h : S1RollHyp c) :
    s1CosA c * s1CosB c * (2 * c ^ 2 - 1) + s1SinA c * s1SinB c = saddle1CA c := by
  have hch := s1CHalf_ne h
  have hre : s1CosA c * s1CosB c * (2 * c ^ 2 - 1) + s1SinA c * s1SinB c =
      (s1CosA c * (2 * c ^ 2 - 1)) * s1CosB c + s1SinA c * s1SinB c := by ring
  rw [hre, s1r_k_mul_CosA h]
  unfold s1SinA s1CosB s1SinB
  have hstep :
      (saddle1CA c * s1CM c / s1CHalf c) *
          (s1CM c * s1CHalf c - s1SM c * saddle1Z c) +
        (saddle1CA c * s1SM c / s1CHalf c) *
          (s1SM c * s1CHalf c + s1CM c * saddle1Z c) =
        saddle1CA c * (s1CM c ^ 2 + s1SM c ^ 2) := by
    field_simp [hch]
    try ring
    try (ring_nf; field_simp; ring)
  rw [hstep, add_comm (s1CM c ^ 2), s1_roll_unit h, mul_one]

theorem s1rT2_dot_01 {c : ℝ} (h : S1RollHyp c) :
    dot (v_S1RollT2 c 0) (v_S1RollT2 c 1) = saddle1CA c := by
  unfold v_S1RollT2 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hs := s1rS_sq h
  have hre :
      s1CosA c * c * (s1CosB c * c) +
          -(s1CosA c * saddle1S c * (s1CosB c * saddle1S c)) +
          s1SinA c * s1SinB c =
        s1CosA c * s1CosB c * (c ^ 2 - saddle1S c ^ 2) + s1SinA c * s1SinB c := by
    ring
  rw [hre, hs]
  have : c ^ 2 - (1 - c ^ 2) = 2 * c ^ 2 - 1 := by ring
  rw [this]
  exact s1r_dot_AB h

theorem s1r_dot_AC {c : ℝ} (h : S1RollHyp c) :
    s1CosA c * s1CosG c * (2 * c ^ 2 - 1) + s1SinA c * s1SinG c = saddle1CA c := by
  have hch := s1CHalf_ne h
  have hre : s1CosA c * s1CosG c * (2 * c ^ 2 - 1) + s1SinA c * s1SinG c =
      (s1CosA c * (2 * c ^ 2 - 1)) * s1CosG c + s1SinA c * s1SinG c := by ring
  rw [hre, s1r_k_mul_CosA h]
  unfold s1SinA s1CosG s1SinG
  have hstep :
      (saddle1CA c * s1CM c / s1CHalf c) *
          (s1CM c * s1CHalf c + s1SM c * saddle1Z c) +
        (saddle1CA c * s1SM c / s1CHalf c) *
          (s1SM c * s1CHalf c - s1CM c * saddle1Z c) =
        saddle1CA c * (s1CM c ^ 2 + s1SM c ^ 2) := by
    field_simp [hch]
    try ring
    try (ring_nf; field_simp; ring)
  rw [hstep, add_comm (s1CM c ^ 2), s1_roll_unit h, mul_one]

theorem s1rT2_dot_02 {c : ℝ} (h : S1RollHyp c) :
    dot (v_S1RollT2 c 0) (v_S1RollT2 c 2) = saddle1CA c := by
  unfold v_S1RollT2 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hs := s1rS_sq h
  have hre :
      s1CosA c * c * (s1CosG c * c) +
          -(s1CosA c * saddle1S c * (s1CosG c * saddle1S c)) +
          s1SinA c * s1SinG c =
        s1CosA c * s1CosG c * (c ^ 2 - saddle1S c ^ 2) + s1SinA c * s1SinG c := by
    ring
  rw [hre, hs]
  have : c ^ 2 - (1 - c ^ 2) = 2 * c ^ 2 - 1 := by ring
  rw [this]
  exact s1r_dot_AC h

theorem s1r_dot_BC {c : ℝ} (h : S1RollHyp c) :
    s1CosB c * s1CosG c + s1SinB c * s1SinG c = s1CHalf c ^ 2 - saddle1Z c ^ 2 := by
  unfold s1CosB s1CosG s1SinB s1SinG
  have hu := s1_roll_unit h
  have hexp :
      (s1CM c * s1CHalf c - s1SM c * saddle1Z c) *
          (s1CM c * s1CHalf c + s1SM c * saddle1Z c) +
        (s1SM c * s1CHalf c + s1CM c * saddle1Z c) *
          (s1SM c * s1CHalf c - s1CM c * saddle1Z c) =
        (s1SM c ^ 2 + s1CM c ^ 2) * s1CHalf c ^ 2 -
          (s1SM c ^ 2 + s1CM c ^ 2) * saddle1Z c ^ 2 := by
    ring
  rw [hexp, hu]
  ring

theorem s1rT2_dot_12 {c : ℝ} (h : S1RollHyp c) :
    dot (v_S1RollT2 c 1) (v_S1RollT2 c 2) = saddle1CA c := by
  unfold v_S1RollT2 dot
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hs := s1rS_sq h
  have hexp :
      s1CosB c * c * (s1CosG c * c) + s1CosB c * saddle1S c * (s1CosG c * saddle1S c) +
        s1SinB c * s1SinG c =
        s1CosB c * s1CosG c * (c ^ 2 + saddle1S c ^ 2) + s1SinB c * s1SinG c := by
    ring
  rw [hexp, hs]
  have : c ^ 2 + (1 - c ^ 2) = 1 := by ring
  rw [this, mul_one, s1r_dot_BC h, s1CHalf_sq h, s1rZ_sq h]
  ring

theorem s1rT0_det {c : ℝ} (_h : S1RollHyp c) :
    det3 (v_S1T0 c 0) (v_S1T0 c 1) (v_S1T0 c 2) =
      saddle1SA c ^ 2 * saddle1S c := by
  unfold v_S1T0 det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s1rT1_det {c : ℝ} (_h : S1RollHyp c) :
    det3 (v_S1T1 c 0) (v_S1T1 c 1) (v_S1T1 c 2) =
      saddle1SA c ^ 2 * saddle1S c := by
  unfold v_S1T1 det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s1rT0_det_pos {c : ℝ} (h : S1RollHyp c) :
    0 < det3 (v_S1T0 c 0) (v_S1T0 c 1) (v_S1T0 c 2) := by
  rw [s1rT0_det h]
  exact mul_pos (sq_pos_of_pos (s1rSA_pos h)) (s1rS_pos h)

theorem s1rT1_det_pos {c : ℝ} (h : S1RollHyp c) :
    0 < det3 (v_S1T1 c 0) (v_S1T1 c 1) (v_S1T1 c 2) := by
  rw [s1rT1_det h]
  exact mul_pos (sq_pos_of_pos (s1rSA_pos h)) (s1rS_pos h)

theorem s1r_sin_b_sub_g {c : ℝ} (h : S1RollHyp c) :
    s1SinB c * s1CosG c - s1CosB c * s1SinG c =
      2 * s1CHalf c * saddle1Z c := by
  unfold s1SinB s1CosG s1CosB s1SinG
  have hu := s1_roll_unit h
  have hexp :
      (s1SM c * s1CHalf c + s1CM c * saddle1Z c) *
          (s1CM c * s1CHalf c + s1SM c * saddle1Z c) -
        (s1CM c * s1CHalf c - s1SM c * saddle1Z c) *
          (s1SM c * s1CHalf c - s1CM c * saddle1Z c) =
        2 * s1CHalf c * saddle1Z c * (s1SM c ^ 2 + s1CM c ^ 2) := by
    ring
  rw [hexp, hu, mul_one]

theorem s1rT2_det_raw {c : ℝ} (_h : S1RollHyp c) :
    det3 (v_S1RollT2 c 0) (v_S1RollT2 c 1) (v_S1RollT2 c 2) =
      -2 * s1CosA c * c * saddle1S c *
        (s1SinB c * s1CosG c - s1CosB c * s1SinG c) := by
  unfold v_S1RollT2 det3 dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s1rT2_det {c : ℝ} (h : S1RollHyp c) :
    det3 (v_S1RollT2 c 0) (v_S1RollT2 c 1) (v_S1RollT2 c 2) =
      -(4 * saddle1S c * c * saddle1CA c * s1CM c * saddle1Z c) /
        (2 * c ^ 2 - 1) := by
  have hk := s1r_two_c_sq_sub_one_ne h
  have hch := s1CHalf_ne h
  rw [s1rT2_det_raw h, s1r_sin_b_sub_g h]
  unfold s1CosA
  field_simp [hk, hch]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1rT2_det_pos {c : ℝ} (h : S1RollHyp c) :
    0 < det3 (v_S1RollT2 c 0) (v_S1RollT2 c 1) (v_S1RollT2 c 2) := by
  rw [s1rT2_det h]
  have hnum : 0 < 4 * saddle1S c * c * saddle1CA c * s1CM c * saddle1Z c := by
    have hexp :
        4 * saddle1S c * c * saddle1CA c * s1CM c * saddle1Z c =
          4 * saddle1S c * (c * saddle1CA c) * s1CM c * saddle1Z c := by ring
    rw [hexp]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (s1rS_pos h))
      (mul_pos_of_neg_of_neg h.lt_zero (s1rCA_neg h))) (s1CM_pos h)) (s1rZ_pos h)
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hnum) (s1r_two_c_sq_sub_one_neg h)

theorem s1CosA_nonneg {c : ℝ} (h : S1RollHyp c) : 0 ≤ s1CosA c := by
  unfold s1CosA
  have hn : saddle1CA c * s1CM c < 0 :=
    mul_neg_of_neg_of_pos (s1rCA_neg h) (s1CM_pos h)
  have hd : (2 * c ^ 2 - 1) * s1CHalf c < 0 :=
    mul_neg_of_neg_of_pos (s1r_two_c_sq_sub_one_neg h) (s1CHalf_pos h)
  exact le_of_lt (div_pos_of_neg_of_neg hn hd)

theorem s1CosB_nonneg {c : ℝ} (h : S1RollHyp c) : 0 ≤ s1CosB c := by
  unfold s1CosB
  have h1 : 0 ≤ s1CM c * s1CHalf c :=
    mul_nonneg (le_of_lt (s1CM_pos h)) (le_of_lt (s1CHalf_pos h))
  have h2 : 0 ≤ -s1SM c * saddle1Z c := by
    have : s1SM c ≤ 0 := by
      unfold s1SM
      exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    exact mul_nonneg (neg_nonneg.mpr this) (le_of_lt (s1rZ_pos h))
  linarith

theorem s1CosG_nonneg {c : ℝ} (h : S1RollHyp c) : 0 ≤ s1CosG c := by
  -- CM * CHalf ≥ √μ * Z, from CHalf² - μ ≥ 0
  have hμ := s1_CHalf_sq_sub_mu_nonneg h
  have hcm : 0 ≤ s1CM c := le_of_lt (s1CM_pos h)
  have hch : 0 ≤ s1CHalf c := le_of_lt (s1CHalf_pos h)
  have hz : 0 ≤ saddle1Z c := le_of_lt (s1rZ_pos h)
  have hsm : s1SM c = -Real.sqrt (s1Mu c) := rfl
  have hsq : 0 ≤ (s1CM c * s1CHalf c) ^ 2 - (Real.sqrt (s1Mu c) * saddle1Z c) ^ 2 := by
    have : (s1CM c * s1CHalf c) ^ 2 - (Real.sqrt (s1Mu c) * saddle1Z c) ^ 2 =
        s1CM c ^ 2 * s1CHalf c ^ 2 - s1Mu c * saddle1Z c ^ 2 := by
      have : Real.sqrt (s1Mu c) ^ 2 = s1Mu c := Real.sq_sqrt (s1Mu_nonneg h)
      ring_nf
      rw [this]
      ring
    rw [this, s1CM_sq h, s1CHalf_sq h, s1rZ_sq h]
    have : (1 - s1Mu c) * ((1 + saddle1CA c) / 2) - s1Mu c * ((1 - saddle1CA c) / 2) =
        s1CHalf c ^ 2 - s1Mu c := by
      rw [s1CHalf_sq h]
      ring
    have h' := hμ
    -- rewrite target as the previous identity
    have hid :
        (1 - s1Mu c) * ((1 + saddle1CA c) / 2) - s1Mu c * ((1 - saddle1CA c) / 2) =
          ((1 + saddle1CA c) / 2) - s1Mu c := by ring
    rw [hid, ← s1CHalf_sq h]
    exact hμ
  have hdiff :
      0 ≤ s1CM c * s1CHalf c - Real.sqrt (s1Mu c) * saddle1Z c := by
    have hL : 0 ≤ s1CM c * s1CHalf c := mul_nonneg hcm hch
    have hR : 0 ≤ Real.sqrt (s1Mu c) * saddle1Z c :=
      mul_nonneg (Real.sqrt_nonneg _) hz
    nlinarith
  unfold s1CosG
  rw [hsm]
  linarith

noncomputable def S1RollT0 (c : ℝ) (h : S1RollHyp c) : SphericalTriangle where
  v := v_S1T0 c
  unit_vertices := s1rT0_unit h
  pos_oriented := s1rT0_det_pos h

noncomputable def S1RollT1 (c : ℝ) (h : S1RollHyp c) : SphericalTriangle where
  v := v_S1T1 c
  unit_vertices := s1rT1_unit h
  pos_oriented := s1rT1_det_pos h

noncomputable def S1RollT2 (c : ℝ) (h : S1RollHyp c) : SphericalTriangle where
  v := v_S1RollT2 c
  unit_vertices := s1rT2_unit h
  pos_oriented := s1rT2_det_pos h

theorem S1RollT0_equilateral {c : ℝ} (h : S1RollHyp c) :
    (S1RollT0 c h).IsEquilateralWithEdgeCos (saddle1CA c) := by
  refine ⟨s1rT0_dot_01 h, s1rT0_dot_12 h, ?_⟩
  rw [dot_comm]
  exact s1rT0_dot_02 h

theorem S1RollT1_equilateral {c : ℝ} (h : S1RollHyp c) :
    (S1RollT1 c h).IsEquilateralWithEdgeCos (saddle1CA c) := by
  refine ⟨s1rT1_dot_01 h, s1rT1_dot_12 h, ?_⟩
  rw [dot_comm]
  exact s1rT1_dot_02 h

theorem S1RollT2_equilateral {c : ℝ} (h : S1RollHyp c) :
    (S1RollT2 c h).IsEquilateralWithEdgeCos (saddle1CA c) := by
  refine ⟨s1rT2_dot_01 h, s1rT2_dot_12 h, ?_⟩
  rw [dot_comm]
  exact s1rT2_dot_02 h

theorem S1RollT0_sharedNormal {c : ℝ} (h : S1RollHyp c) :
    (S1RollT0 c h).edgeNormal 1 = ![0, -saddle1SA c, 0] := by
  unfold S1RollT0 v_S1T0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem disjoint_S1RollT0_S1RollT1 {c : ℝ} (h : S1RollHyp c) :
    DisjointInteriors (S1RollT0 c h) (S1RollT1 c h) := by
  apply disjoint_of_edge_separates (S1RollT0 c h) (S1RollT1 c h) 1
  intro j
  have hSA : 0 < saddle1SA c := s1rSA_pos h
  fin_cases j
  · change dot ((S1RollT0 c h).edgeNormal 1) ((S1RollT1 c h).v 0) ≤ 0
    have hdot : dot ((S1RollT0 c h).edgeNormal 1) ((S1RollT1 c h).v 0) = 0 := by
      rw [S1RollT0_sharedNormal h]
      unfold S1RollT1 v_S1T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith
  · change dot ((S1RollT0 c h).edgeNormal 1) ((S1RollT1 c h).v 1) ≤ 0
    have hdot : dot ((S1RollT0 c h).edgeNormal 1) ((S1RollT1 c h).v 1) = 0 := by
      rw [S1RollT0_sharedNormal h]
      unfold S1RollT1 v_S1T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith
  · change dot ((S1RollT0 c h).edgeNormal 1) ((S1RollT1 c h).v 2) ≤ 0
    have hdot : dot ((S1RollT0 c h).edgeNormal 1) ((S1RollT1 c h).v 2) =
        -saddle1SA c * (saddle1SA c * saddle1S c) := by
      rw [S1RollT0_sharedNormal h]
      unfold S1RollT1 v_S1T1 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      try ring
    have : 0 ≤ saddle1SA c * (saddle1SA c * saddle1S c) :=
      mul_nonneg (le_of_lt hSA) (mul_nonneg (le_of_lt hSA) (le_of_lt (s1rS_pos h)))
    linarith

theorem S1RollT0_westNormal {c : ℝ} (h : S1RollHyp c) :
    (S1RollT0 c h).edgeNormal 2 =
      ![saddle1SA c * saddle1S c, saddle1SA c * c, 0] := by
  unfold S1RollT0 v_S1T0
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem S1RollT1_eastNormal {c : ℝ} (h : S1RollHyp c) :
    (S1RollT1 c h).edgeNormal 1 =
      ![saddle1SA c * saddle1S c, -saddle1SA c * c, 0] := by
  unfold S1RollT1 v_S1T1
  simp [cross, SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem disjoint_S1RollT0_S1RollT2 {c : ℝ} (h : S1RollHyp c) :
    DisjointInteriors (S1RollT0 c h) (S1RollT2 c h) := by
  apply disjoint_of_edge_separates (S1RollT0 c h) (S1RollT2 c h) 2
  intro j
  have hSA : 0 < saddle1SA c := s1rSA_pos h
  have hS : 0 < saddle1S c := s1rS_pos h
  have hfac : 2 * saddle1SA c * saddle1S c * c ≤ 0 :=
    le_of_lt (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hSA) hS) h.lt_zero)
  have hfac' : 2 * saddle1SA c * c * saddle1S c ≤ 0 := by
    have : 2 * saddle1SA c * c * saddle1S c = 2 * saddle1SA c * saddle1S c * c := by ring
    rw [this]; exact hfac
  fin_cases j
  · change dot ((S1RollT0 c h).edgeNormal 2) ((S1RollT2 c h).v 0) ≤ 0
    have hdot : dot ((S1RollT0 c h).edgeNormal 2) ((S1RollT2 c h).v 0) = 0 := by
      rw [S1RollT0_westNormal h]
      unfold S1RollT2 v_S1RollT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    linarith
  · change dot ((S1RollT0 c h).edgeNormal 2) ((S1RollT2 c h).v 1) ≤ 0
    have hdot : dot ((S1RollT0 c h).edgeNormal 2) ((S1RollT2 c h).v 1) =
        2 * saddle1SA c * c * saddle1S c * s1CosB c := by
      rw [S1RollT0_westNormal h]
      unfold S1RollT2 v_S1RollT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have : 2 * saddle1SA c * c * saddle1S c * s1CosB c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfac' (s1CosB_nonneg h)
    linarith
  · change dot ((S1RollT0 c h).edgeNormal 2) ((S1RollT2 c h).v 2) ≤ 0
    have hdot : dot ((S1RollT0 c h).edgeNormal 2) ((S1RollT2 c h).v 2) =
        2 * saddle1SA c * c * saddle1S c * s1CosG c := by
      rw [S1RollT0_westNormal h]
      unfold S1RollT2 v_S1RollT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have : 2 * saddle1SA c * c * saddle1S c * s1CosG c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfac' (s1CosG_nonneg h)
    linarith

theorem disjoint_S1RollT1_S1RollT2 {c : ℝ} (h : S1RollHyp c) :
    DisjointInteriors (S1RollT1 c h) (S1RollT2 c h) := by
  apply disjoint_of_edge_separates (S1RollT1 c h) (S1RollT2 c h) 1
  intro j
  have hSA : 0 < saddle1SA c := s1rSA_pos h
  have hS : 0 < saddle1S c := s1rS_pos h
  have hfac : 2 * saddle1SA c * saddle1S c * c ≤ 0 :=
    le_of_lt (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hSA) hS) h.lt_zero)
  have hfac' : 2 * saddle1SA c * c * saddle1S c ≤ 0 := by
    have : 2 * saddle1SA c * c * saddle1S c = 2 * saddle1SA c * saddle1S c * c := by ring
    rw [this]; exact hfac
  fin_cases j
  · change dot ((S1RollT1 c h).edgeNormal 1) ((S1RollT2 c h).v 0) ≤ 0
    have hdot : dot ((S1RollT1 c h).edgeNormal 1) ((S1RollT2 c h).v 0) =
        2 * saddle1SA c * c * saddle1S c * s1CosA c := by
      rw [S1RollT1_eastNormal h]
      unfold S1RollT2 v_S1RollT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have : 2 * saddle1SA c * c * saddle1S c * s1CosA c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfac' (s1CosA_nonneg h)
    linarith
  · change dot ((S1RollT1 c h).edgeNormal 1) ((S1RollT2 c h).v 1) ≤ 0
    have hdot : dot ((S1RollT1 c h).edgeNormal 1) ((S1RollT2 c h).v 1) = 0 := by
      rw [S1RollT1_eastNormal h]
      unfold S1RollT2 v_S1RollT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    linarith
  · change dot ((S1RollT1 c h).edgeNormal 1) ((S1RollT2 c h).v 2) ≤ 0
    have hdot : dot ((S1RollT1 c h).edgeNormal 1) ((S1RollT2 c h).v 2) = 0 := by
      rw [S1RollT1_eastNormal h]
      unfold S1RollT2 v_S1RollT2 dot
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    linarith

def s1RolledTriangles (c : ℝ) (h : S1RollHyp c) : Fin 3 → SphericalTriangle
  | ⟨0, _⟩ => S1RollT0 c h
  | ⟨1, _⟩ => S1RollT1 c h
  | ⟨2, _⟩ => S1RollT2 c h

/-- **Rolled Saddle-1 family.** For every vertex cosine `c` in `(-1/2, 0)`
    with `saddle1Quartic c ≥ 0`, the polar pair plus the north-rolled `T₂`
    (same meridian contacts as Saddle 1) is a valid packing of three
    congruent equilateral spherical triangles at edge cosine
    `saddle1CA c = c / (1 - c)`. The roll `μ` vanishes if and only if `c`
    is a quartic root (`s1Mu_eq_zero_iff`). -/
def s1RolledPacking (c : ℝ) (h : S1RollHyp c) :
    ThreeTrianglePacking (saddle1CA c) where
  triangles := s1RolledTriangles c h
  equilateral := by
    intro i
    fin_cases i
    · exact S1RollT0_equilateral h
    · exact S1RollT1_equilateral h
    · exact S1RollT2_equilateral h
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · simpa [s1RolledTriangles] using disjoint_S1RollT0_S1RollT1 h
    · simpa [s1RolledTriangles] using disjoint_S1RollT0_S1RollT2 h
    · simpa [s1RolledTriangles] using (disjoint_S1RollT0_S1RollT1 h).symm
    · contradiction
    · simpa [s1RolledTriangles] using disjoint_S1RollT1_S1RollT2 h
    · simpa [s1RolledTriangles] using (disjoint_S1RollT0_S1RollT2 h).symm
    · simpa [s1RolledTriangles] using (disjoint_S1RollT1_S1RollT2 h).symm
    · contradiction

theorem vertexCosParam_cosEdgeParam {c : ℝ} (hc : c < 1) :
    vertexCosParam (cosEdgeParam c) = c := by
  unfold vertexCosParam cosEdgeParam
  have hden : (1 - c : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hc)
  field_simp [hden]
  try ring
  try (ring_nf; field_simp; ring)

theorem vertexCosParam_saddle1CA {c : ℝ} (h : S1RollHyp c) :
    vertexCosParam (saddle1CA c) = c :=
  vertexCosParam_cosEdgeParam (s1r_c_lt_one h)

theorem saddle1Quartic_sub (x y : ℝ) :
    saddle1Quartic y - saddle1Quartic x =
      (y - x) * (4 * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3)
        - 8 * (y ^ 2 + y * x + x ^ 2) + 4 * (y + x) + 2) := by
  unfold saddle1Quartic
  ring

theorem s1QuarticSlope_neg {x y : ℝ}
    (hx : x ≤ (-1 / 4 : ℝ)) (hy : y ≤ (-1 / 4 : ℝ)) :
    4 * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3)
      - 8 * (y ^ 2 + y * x + x ^ 2) + 4 * (y + x) + 2 < 0 := by
  have hx3 : y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 ≤ (-1 / 16 : ℝ) := by
    have fy : y ^ 3 ≤ (-1 / 64 : ℝ) := by
      have hfac : y ^ 3 + 1 / 64 =
          (y + 1 / 4) * (y ^ 2 - y / 4 + 1 / 16) := by ring
      have hquad : 0 ≤ y ^ 2 - y / 4 + 1 / 16 := by
        have : y ^ 2 - y / 4 + 1 / 16 = (y - 1 / 8) ^ 2 + 3 / 64 := by ring
        rw [this]
        nlinarith
      have : y ^ 3 + 1 / 64 ≤ 0 := by
        rw [hfac]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hy]) hquad
      linarith
    have fx : x ^ 3 ≤ (-1 / 64 : ℝ) := by
      have hfac : x ^ 3 + 1 / 64 =
          (x + 1 / 4) * (x ^ 2 - x / 4 + 1 / 16) := by ring
      have hquad : 0 ≤ x ^ 2 - x / 4 + 1 / 16 := by
        have : x ^ 2 - x / 4 + 1 / 16 = (x - 1 / 8) ^ 2 + 3 / 64 := by ring
        rw [this]
        nlinarith
      have : x ^ 3 + 1 / 64 ≤ 0 := by
        rw [hfac]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx]) hquad
      linarith
    have fxy : y ^ 2 * x ≤ (-1 / 64 : ℝ) := by
      have hy2 : (1 / 16 : ℝ) ≤ y ^ 2 := by
        have hfac : y ^ 2 - 1 / 16 = (y - 1 / 4) * (y + 1 / 4) := by ring
        have : 0 ≤ (y - 1 / 4) * (y + 1 / 4) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [hy]) (by linarith [hy])
        linarith
      have h1 : y ^ 2 * x ≤ (1 / 16 : ℝ) * x :=
        mul_le_mul_of_nonpos_right hy2 (by linarith [hx])
      have h2 : (1 / 16 : ℝ) * x ≤ (1 / 16 : ℝ) * (-1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [hx]) (by norm_num)
      have : (1 / 16 : ℝ) * (-1 / 4 : ℝ) = (-1 / 64 : ℝ) := by norm_num
      linarith
    have fyx : y * x ^ 2 ≤ (-1 / 64 : ℝ) := by
      have hx2 : (1 / 16 : ℝ) ≤ x ^ 2 := by
        have hfac : x ^ 2 - 1 / 16 = (x - 1 / 4) * (x + 1 / 4) := by ring
        have : 0 ≤ (x - 1 / 4) * (x + 1 / 4) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [hx]) (by linarith [hx])
        linarith
      have : y * x ^ 2 ≤ y * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonpos_left hx2 (by linarith [hy])
      have : y * (1 / 16 : ℝ) ≤ (-1 / 4 : ℝ) * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hy]) (by norm_num)
      nlinarith
    nlinarith
  have hsq : (3 / 16 : ℝ) ≤ y ^ 2 + y * x + x ^ 2 := by
    have hy2 : (1 / 16 : ℝ) ≤ y ^ 2 := by
      have hfac : y ^ 2 - 1 / 16 = (y - 1 / 4) * (y + 1 / 4) := by ring
      have : 0 ≤ (y - 1 / 4) * (y + 1 / 4) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith [hy]) (by linarith [hy])
      linarith
    have hx2 : (1 / 16 : ℝ) ≤ x ^ 2 := by
      have hfac : x ^ 2 - 1 / 16 = (x - 1 / 4) * (x + 1 / 4) := by ring
      have : 0 ≤ (x - 1 / 4) * (x + 1 / 4) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith [hx]) (by linarith [hx])
      linarith
    have hxy : (1 / 16 : ℝ) ≤ y * x := by
      have : 0 ≤ y * x - 1 / 16 := by
        have : y * x - 1 / 16 = - (y + 1 / 4) * (-x) - 1 / 16 + y * x +
            (y + 1 / 4) * (-x) := by ring
        -- use nonpos product: y ≤ -1/4, x ≤ -1/4 ⇒ yx ≥ 1/16
        have hy' : -y ≥ (1 / 4 : ℝ) := by linarith [hy]
        have hx' : -x ≥ (1 / 4 : ℝ) := by linarith [hx]
        have : (-y) * (-x) ≥ (1 / 4 : ℝ) * (1 / 4 : ℝ) :=
          mul_le_mul hy' hx' (by norm_num) (by linarith)
        have : y * x = (-y) * (-x) := by ring
        linarith
      linarith
    linarith
  have hlin : y + x ≤ (-1 / 2 : ℝ) := by linarith [hx, hy]
  nlinarith

theorem saddle1Quartic_strictAnti_neg_quarter {x y : ℝ}
    (hx : x ≤ (-1 / 4 : ℝ)) (hy : y ≤ (-1 / 4 : ℝ)) (hlt : x < y) :
    saddle1Quartic y < saddle1Quartic x := by
  have hsub := saddle1Quartic_sub x y
  have hs : 4 * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3)
      - 8 * (y ^ 2 + y * x + x ^ 2) + 4 * (y + x) + 2 < 0 :=
    s1QuarticSlope_neg hx hy
  have : saddle1Quartic y - saddle1Quartic x < 0 := by
    rw [hsub]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hs
  linarith

theorem saddle1Quartic_neg_of_neg_quarter_le {c : ℝ}
    (hlo : (-1 / 4 : ℝ) ≤ c) (hhi : c ≤ 0) : saddle1Quartic c < 0 := by
  have hc4 : |c| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hlo], by linarith [hhi]⟩
  have hc2 : c ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have : |c| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg c) hc4 2
    simpa [sq_abs] using this
  have hc3ub : -8 * c ^ 3 ≤ (1 / 8 : ℝ) := by
    -- c³ ≥ -1/64, multiply by -8
    have : - (1 / 64 : ℝ) ≤ c ^ 3 := by
      have hfac : c ^ 3 + 1 / 64 =
          (c + 1 / 4) * (c ^ 2 - c / 4 + 1 / 16) := by ring
      have hquad : 0 ≤ c ^ 2 - c / 4 + 1 / 16 := by
        have : c ^ 2 - c / 4 + 1 / 16 = (c - 1 / 8) ^ 2 + 3 / 64 := by ring
        rw [this]; nlinarith
      have hc14 : 0 ≤ c + 1 / 4 := by linarith [hlo]
      have : 0 ≤ c ^ 3 + 1 / 64 := by
        rw [hfac]
        exact mul_nonneg hc14 hquad
      linarith
    linarith
  have hc4ub : 4 * c ^ 4 ≤ (1 / 64 : ℝ) := by
    have : c ^ 4 = (c ^ 2) ^ 2 := by ring
    have : (c ^ 2) ^ 2 ≤ ((1 / 4 : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg c) hc2 2
    have : ((1 / 4 : ℝ) ^ 2) ^ 2 = (1 / 256 : ℝ) := by norm_num
    nlinarith
  have hc2ub : 4 * c ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith [hc2]
  have h2c : 2 * c ≤ 0 := by linarith [hhi]
  unfold saddle1Quartic
  nlinarith

theorem saddle1_root_lt_neg_quarter {c : ℝ} (h : Saddle1Hyp c) :
    c < (-1 / 4 : ℝ) := by
  by_contra hnot
  have : saddle1Quartic c < 0 :=
    saddle1Quartic_neg_of_neg_quarter_le (le_of_not_gt hnot) (le_of_lt h.lt_zero)
  linarith [h.root]

/-- The Saddle 1 quartic has at most one root in `(-1/2, 0)`: every such
    root is strictly less than `-1/4`, and the quartic is strictly
    decreasing on `(-∞, -1/4]`. -/
theorem saddle1_root_unique {c₁ c₂ : ℝ}
    (h₁ : Saddle1Hyp c₁) (h₂ : Saddle1Hyp c₂) : c₁ = c₂ := by
  have hc₁ : c₁ ≤ (-1 / 4 : ℝ) := le_of_lt (saddle1_root_lt_neg_quarter h₁)
  have hc₂ : c₂ ≤ (-1 / 4 : ℝ) := le_of_lt (saddle1_root_lt_neg_quarter h₂)
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have : saddle1Quartic c₂ < saddle1Quartic c₁ :=
      saddle1Quartic_strictAnti_neg_quarter hc₁ hc₂ hlt
    rw [h₁.root, h₂.root] at this
    exact (lt_irrefl (0 : ℝ) this).elim
  · rfl
  · have : saddle1Quartic c₁ < saddle1Quartic c₂ :=
      saddle1Quartic_strictAnti_neg_quarter hc₂ hc₁ hgt
    rw [h₁.root, h₂.root] at this
    exact (lt_irrefl (0 : ℝ) this).elim

/-- There is a unique vertex cosine in `(-1/2, 0)` at which
    `saddle1Quartic` vanishes. -/
theorem saddle1_root_existsUnique : ∃! c, Saddle1Hyp c := by
  obtain ⟨c, hc⟩ := saddle1_root_exists
  exact ⟨c, hc, fun _ hy => saddle1_root_unique hy hc⟩

/-- **Saddle 1 is not a local maximum of `θ_max`.** Every rolled packing
    whose vertex cosine is strictly smaller than a Saddle 1 root is a
    feasible packing of three congruent equilateral triangles of strictly
    larger size (strictly smaller edge cosine). The explicit packing is
    `s1RolledPacking c h`. -/
theorem saddle1_not_local_max {c cstar : ℝ} (h : S1RollHyp c)
    (hstar : Saddle1Hyp cstar) (hlt : c < cstar) :
    ∃ _P : ThreeTrianglePacking (saddle1CA c),
      c < cstar ∧ saddle1CA c < saddle1CA cstar :=
  ⟨s1RolledPacking c h, hlt,
    cosEdgeParam_strictMono (s1r_c_lt_one h) (s1_c_lt_one hstar) hlt⟩

/-- The convenient rational witness `c = -12/25` (angle about `118.66°`)
    lies in the rolled interval. -/
def s1RollC : ℝ := -12 / 25

theorem s1RollC_hyp : S1RollHyp s1RollC where
  gt_neg_half := by unfold s1RollC; norm_num
  lt_zero := by unfold s1RollC; norm_num
  quartic_nonneg := by
    unfold s1RollC saddle1Quartic
    norm_num

theorem s1RollC_lt_root {c : ℝ} (h : Saddle1Hyp c) : s1RollC < c := by
  have hc : c ≤ (-1 / 4 : ℝ) := le_of_lt (saddle1_root_lt_neg_quarter h)
  have hw : s1RollC ≤ (-1 / 4 : ℝ) := by unfold s1RollC; norm_num
  have hQ : 0 < saddle1Quartic s1RollC := by
    unfold s1RollC saddle1Quartic
    norm_num
  have hcmp : saddle1Quartic c < saddle1Quartic s1RollC := by
    have : saddle1Quartic c = 0 := h.root
    rw [this]
    exact hQ
  by_contra hnot
  have hle : c ≤ s1RollC := le_of_not_gt hnot
  have : c = s1RollC ∨ c < s1RollC := le_iff_eq_or_lt.mp hle
  rcases this with rfl | hlt
  · linarith
  · have : saddle1Quartic s1RollC < saddle1Quartic c :=
      saddle1Quartic_strictAnti_neg_quarter hc hw hlt
    linarith

/-- The rational witness `c = -12/25` is a feasible packing strictly larger
    than Saddle 1, for every quartic root in `(-1/2, 0)`. -/
theorem saddle1_not_local_max_neg_twelve_twentyfifths {c : ℝ}
    (h : Saddle1Hyp c) :
    ∃ _P : ThreeTrianglePacking (saddle1CA s1RollC),
      s1RollC < c ∧ saddle1CA s1RollC < saddle1CA c :=
  saddle1_not_local_max s1RollC_hyp h (s1RollC_lt_root h)

/-- The larger-size rolled packings approach Saddle 1: for every root `c*`
    and every `ε > 0` there is a rolled packing whose vertex cosine lies in
    `(c* - ε, c*)`, hence a strictly larger size arbitrarily close to the
    saddle. At the saddle itself the roll parameter `μ` vanishes
    (`s1Mu_eq_zero_iff`). -/
theorem saddle1_not_local_max_family {cstar : ℝ} (h : Saddle1Hyp cstar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c, S1RollHyp c ∧ 0 < cstar - c ∧ cstar - c < ε ∧ c < cstar := by
  have hroot : cstar < (-1 / 4 : ℝ) := saddle1_root_lt_neg_quarter h
  have hgap : 0 < cstar - (-1 / 2 : ℝ) := sub_pos.mpr h.gt_neg_half
  let δ := min (ε / 2) ((cstar - (-1 / 2 : ℝ)) / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (half_pos hgap)
  let c := cstar - δ
  have hclt : c < cstar := sub_lt_self _ hδpos
  have hclo : (-1 / 2 : ℝ) < c := by
    have hδle : δ ≤ (cstar - (-1 / 2 : ℝ)) / 2 := min_le_right _ _
    have : (cstar - (-1 / 2 : ℝ)) / 2 < cstar - (-1 / 2 : ℝ) := half_lt_self hgap
    linarith
  have hcle : c ≤ (-1 / 4 : ℝ) := by linarith [hroot, hδpos]
  have hcstle : cstar ≤ (-1 / 4 : ℝ) := le_of_lt hroot
  have hQ : 0 ≤ saddle1Quartic c := by
    have : saddle1Quartic cstar < saddle1Quartic c :=
      saddle1Quartic_strictAnti_neg_quarter hcle hcstle hclt
    linarith [h.root]
  have hδc : cstar - c = δ := by
    change cstar - (cstar - δ) = δ
    ring
  refine ⟨c, ⟨hclo, lt_trans hclt h.lt_zero, hQ⟩, ?_, ?_, hclt⟩
  · rw [hδc]; exact hδpos
  · rw [hδc]
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    linarith


/-! ### Locality of (b): endpoint identification and vertexwise convergence

At a Saddle 1 root the roll parameter vanishes and the rolled vertices
agree with `n3Saddle1Packing`. At `ca = saddle2CosEdge` the jammed apex
height vanishes and the jammed vertices agree with `n3Saddle2Packing`.
The coordinate maps are continuous, so the families converge vertexwise
in `ℝ³` as the size parameter approaches the saddle. -/

/-- Convert a Saddle 1 root into a rolled-family hypothesis (`μ = 0`). -/
def Saddle1Hyp.toRoll {c : ℝ} (h : Saddle1Hyp c) : S1RollHyp c :=
  ⟨h.gt_neg_half, h.lt_zero, le_of_eq h.root.symm⟩

theorem s1Mu_root {c : ℝ} (h : Saddle1Hyp c) : s1Mu c = 0 :=
  (s1Mu_eq_zero_iff h.toRoll).mpr h.root

theorem s1SM_root {c : ℝ} (h : Saddle1Hyp c) : s1SM c = 0 := by
  unfold s1SM
  rw [s1Mu_root h, Real.sqrt_zero, neg_zero]

theorem s1CM_root {c : ℝ} (h : Saddle1Hyp c) : s1CM c = 1 := by
  unfold s1CM
  rw [s1Mu_root h, sub_zero, Real.sqrt_one]

theorem s1SinA_root {c : ℝ} (h : Saddle1Hyp c) : s1SinA c = 0 := by
  unfold s1SinA
  rw [s1SM_root h, mul_zero, zero_div]

theorem s1CHalf_eq_CA_div_k {c : ℝ} (h : Saddle1Hyp c) :
    s1CHalf c = saddle1CA c / (2 * c ^ 2 - 1) := by
  have hk := s1_two_c_sq_sub_one_ne h
  have hpos : 0 < saddle1CA c / (2 * c ^ 2 - 1) :=
    div_pos_of_neg_of_neg (s1CA_neg h) (s1_two_c_sq_sub_one_neg h)
  have hsq : s1CHalf c ^ 2 = (saddle1CA c / (2 * c ^ 2 - 1)) ^ 2 := by
    have hid := saddle1_vertical_identity h
    have hch := s1CHalf_sq h.toRoll
    rw [hch]
    have : (saddle1CA c / (2 * c ^ 2 - 1)) ^ 2 =
        saddle1CA c ^ 2 / (2 * c ^ 2 - 1) ^ 2 := by
      field_simp [hk]
    rw [this, hid]
  exact (sq_eq_sq₀ (le_of_lt (s1CHalf_pos h.toRoll)) (le_of_lt hpos)).mp hsq

theorem s1CosA_root {c : ℝ} (h : Saddle1Hyp c) : s1CosA c = 1 := by
  have hk := s1_two_c_sq_sub_one_ne h
  have hch := s1CHalf_ne h.toRoll
  unfold s1CosA
  rw [s1CM_root h, mul_one]
  have hCH := s1CHalf_eq_CA_div_k h
  have : saddle1CA c / ((2 * c ^ 2 - 1) * s1CHalf c) = 1 := by
    have hne : saddle1CA c / (2 * c ^ 2 - 1) ≠ 0 :=
      ne_of_gt (div_pos_of_neg_of_neg (s1CA_neg h) (s1_two_c_sq_sub_one_neg h))
    field_simp [hk, hch, hCH, ne_of_lt (s1CA_neg h)]
    try ring
    rw [hCH]
    ring_nf at hk ⊢
    field_simp [hk]
    ring
  exact this

theorem s1SinB_root {c : ℝ} (h : Saddle1Hyp c) : s1SinB c = saddle1Z c := by
  unfold s1SinB
  rw [s1SM_root h, s1CM_root h]
  ring

theorem s1CosB_root {c : ℝ} (h : Saddle1Hyp c) : s1CosB c = s1CHalf c := by
  unfold s1CosB
  rw [s1SM_root h, s1CM_root h]
  ring

theorem s1SinG_root {c : ℝ} (h : Saddle1Hyp c) : s1SinG c = -saddle1Z c := by
  unfold s1SinG
  rw [s1SM_root h, s1CM_root h]
  ring

theorem s1CosG_root {c : ℝ} (h : Saddle1Hyp c) : s1CosG c = s1CHalf c := by
  unfold s1CosG
  rw [s1SM_root h, s1CM_root h]
  ring

theorem s1_X_eq_CHalf_mul_c {c : ℝ} (h : Saddle1Hyp c) :
    saddle1X c = s1CHalf c * c := by
  unfold saddle1X
  rw [s1CHalf_eq_CA_div_k h]
  have hk := s1_two_c_sq_sub_one_ne h
  field_simp [hk]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1_Y_eq_CHalf_mul_S {c : ℝ} (h : Saddle1Hyp c) :
    saddle1Y c = s1CHalf c * saddle1S c := by
  unfold saddle1Y
  rw [s1CHalf_eq_CA_div_k h]
  have hk := s1_two_c_sq_sub_one_ne h
  field_simp [hk]
  try ring
  try (ring_nf; field_simp; ring)

theorem v_S1RollT2_eq_saddle {c : ℝ} (h : Saddle1Hyp c) (k : Fin 3) :
    v_S1RollT2 c k = v_S1T2 c k := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [v_S1RollT2, v_S1T2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      s1CosA_root h, s1SinA_root h, s1CosB_root h, s1SinB_root h,
      s1CosG_root h, s1SinG_root h, s1_X_eq_CHalf_mul_c h, s1_Y_eq_CHalf_mul_S h]

theorem sphericalTriangle_ext {T S : SphericalTriangle} (h : T.v = S.v) : T = S := by
  cases T; cases S; congr

theorem threeTrianglePacking_ext {ca : ℝ} {P Q : ThreeTrianglePacking ca}
    (h : P.triangles = Q.triangles) : P = Q := by
  cases P; cases Q; congr

theorem s1RolledTriangles_eq_saddle {c : ℝ} (h : Saddle1Hyp c) (i : Fin 3) :
    s1RolledTriangles c h.toRoll i = n3Saddle1Triangles c h i := by
  fin_cases i
  · exact sphericalTriangle_ext rfl
  · exact sphericalTriangle_ext rfl
  · exact sphericalTriangle_ext (funext (v_S1RollT2_eq_saddle h))

/-- At a Saddle 1 root the rolled packing is the Saddle 1 packing. -/
theorem s1RolledPacking_eq_saddle {c : ℝ} (h : Saddle1Hyp c) :
    s1RolledPacking c h.toRoll = n3Saddle1Packing c h :=
  threeTrianglePacking_ext (funext (s1RolledTriangles_eq_saddle h))

/-! Saddle 2 endpoint identification. -/

theorem s2JammedHyp_saddle : S2JammedHyp saddle2CosEdge :=
  ⟨saddle2CosEdge_gt_neg_third, le_rfl⟩

theorem s2JammedSB2_saddle : s2JammedSB2 saddle2CosEdge = 0 :=
  (s2JammedSB2_eq_zero_iff s2JammedHyp_saddle).mpr rfl

theorem s2JammedSB_saddle : s2JammedSB saddle2CosEdge = 0 := by
  unfold s2JammedSB
  rw [s2JammedSB2_saddle, Real.sqrt_zero, neg_zero]

theorem s2JammedCB_saddle : s2JammedCB saddle2CosEdge = 1 := by
  unfold s2JammedCB
  rw [s2JammedSB2_saddle, sub_zero, Real.sqrt_one]

theorem s2JammedQ_saddle : s2JammedQ saddle2CosEdge = 0 := by
  unfold s2JammedQ
  rw [s2JammedSB_saddle, zero_mul, zero_div]

theorem s2JammedR_saddle : s2JammedR saddle2CosEdge = 0 := by
  unfold s2JammedR
  rw [s2JammedSB_saddle, zero_mul, zero_div]

theorem s2JammedP_saddle : s2JammedP saddle2CosEdge = 2 * saddle2Rho := by
  have hca : saddle2CosEdge ≠ 0 := ne_of_lt saddle2CosEdge_neg
  have hQ : 8 * saddle2CosEdge ^ 2 - saddle2CosEdge - 1 = 0 := s2Q_saddle
  unfold s2JammedP
  rw [s2JammedCB_saddle]
  have hrho : 2 * saddle2Rho = -4 * saddle2CosEdge := by
    rw [saddle2Rho_eq_neg_two_cosEdge]
    ring
  rw [hrho]
  field_simp [hca]
  linarith [hQ]

theorem s2JammedCG_saddle : s2JammedCG saddle2CosEdge = saddle2Rho := by
  unfold s2JammedCG
  rw [s2JammedP_saddle, s2JammedQ_saddle]
  ring

theorem s2JammedCD_saddle : s2JammedCD saddle2CosEdge = saddle2Rho := by
  unfold s2JammedCD
  rw [s2JammedP_saddle, s2JammedQ_saddle]
  ring

theorem s2JammedW_div_two_saddle :
    s2JammedW saddle2CosEdge / 2 = saddle2Z := by
  have hca : saddle2CosEdge ≠ 0 := ne_of_lt saddle2CosEdge_neg
  have hQ := s2Q_saddle
  -- W/2 = SA / (-4 ca), and this equals Z
  have hW : s2JammedW saddle2CosEdge =
      s2JammedSA saddle2CosEdge / (-2 * saddle2CosEdge) := by
    unfold s2JammedW
    rw [s2JammedCB_saddle, one_mul]
  have hpos : 0 < s2JammedSA saddle2CosEdge / (-4 * saddle2CosEdge) :=
    div_pos (s2JammedSA_pos s2JammedHyp_saddle)
      (by linarith [saddle2CosEdge_neg] : 0 < -4 * saddle2CosEdge)
  have hsq : (s2JammedSA saddle2CosEdge / (-4 * saddle2CosEdge)) ^ 2 =
      saddle2Z ^ 2 := by
    have hSA := s2JammedSA_sq s2JammedHyp_saddle
    have hz := saddle2Rho_sq_add_Z_sq
    have hrho : saddle2Rho = -2 * saddle2CosEdge := saddle2Rho_eq_neg_two_cosEdge
    -- Z² = 1 - ρ² = 1 - 4 ca², and SA²/(16 ca²) = (1-ca)/2 = 1-4ca² via s2Q=0
    have hid : (1 - saddle2CosEdge) / 2 = 1 - 4 * saddle2CosEdge ^ 2 := by
      unfold s2Q at hQ
      linarith [hQ]
    have hleft : s2JammedSA saddle2CosEdge ^ 2 / (16 * saddle2CosEdge ^ 2) =
        (1 - saddle2CosEdge) / 2 := by
      rw [hSA]
      have : 1 - saddle2CosEdge ^ 2 = (1 - saddle2CosEdge) * (1 + saddle2CosEdge) := by
        ring
      have hone : 1 + saddle2CosEdge = 8 * saddle2CosEdge ^ 2 := by
        unfold s2Q at hQ
        linarith [hQ]
      have h16 : (16 : ℝ) * saddle2CosEdge ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 hca)
      rw [this, hone]
      field_simp [hca, h16]
      try ring
      try (ring_nf; field_simp; ring)
    have hright : saddle2Z ^ 2 = 1 - 4 * saddle2CosEdge ^ 2 := by
      have : saddle2Z ^ 2 = 1 - saddle2Rho ^ 2 := by linarith [hz]
      rw [this, hrho]
      ring
    have hden : (s2JammedSA saddle2CosEdge / (-4 * saddle2CosEdge)) ^ 2 =
        s2JammedSA saddle2CosEdge ^ 2 / (16 * saddle2CosEdge ^ 2) := by
      rw [div_pow]
      congr 1
      ring
    rw [hden, hleft, hid, hright]
  have : s2JammedW saddle2CosEdge / 2 =
      s2JammedSA saddle2CosEdge / (-4 * saddle2CosEdge) := by
    rw [hW, div_div]
    congr 1
    ring
  rw [this]
  exact (sq_eq_sq₀ (le_of_lt hpos) (le_of_lt saddle2Z_pos)).mp hsq

theorem s2JammedSG_saddle : s2JammedSG saddle2CosEdge = saddle2Z := by
  unfold s2JammedSG
  rw [s2JammedR_saddle, zero_add]
  exact s2JammedW_div_two_saddle

theorem s2JammedSD_saddle : s2JammedSD saddle2CosEdge = -saddle2Z := by
  unfold s2JammedSD
  rw [s2JammedR_saddle, zero_sub]
  have : -(s2JammedW saddle2CosEdge / 2) = -saddle2Z := by
    rw [s2JammedW_div_two_saddle]
  convert this using 1
  ring

theorem v_S2JamT2_eq_saddle (k : Fin 3) :
    v_S2JamT2 saddle2CosEdge k = v_S2T2 k := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [v_S2JamT2, v_S2T2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      s2JammedCB_saddle, s2JammedSB_saddle, s2JammedCG_saddle, s2JammedSG_saddle,
      s2JammedCD_saddle, s2JammedSD_saddle]

theorem v_S2JamT0_eq_saddle (k : Fin 3) :
    v_S2JamT0 saddle2CosEdge k = v_S2T0 k := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [v_S2JamT0, v_S2T0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      s2JammedCB_saddle, s2JammedSB_saddle, s2JammedCG_saddle, s2JammedSG_saddle,
      s2JammedCD_saddle, s2JammedSD_saddle]

theorem v_S2JamT1_eq_saddle (k : Fin 3) :
    v_S2JamT1 saddle2CosEdge k = v_S2T1 k := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [v_S2JamT1, v_S2T1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      s2JammedCB_saddle, s2JammedSB_saddle, s2JammedCG_saddle, s2JammedSG_saddle,
      s2JammedCD_saddle, s2JammedSD_saddle]

theorem s2JammedTriangles_eq_saddle (i : Fin 3) :
    s2JammedTriangles saddle2CosEdge s2JammedHyp_saddle i =
      n3Saddle2Triangles i := by
  fin_cases i
  · exact sphericalTriangle_ext (funext v_S2JamT0_eq_saddle)
  · exact sphericalTriangle_ext (funext v_S2JamT1_eq_saddle)
  · exact sphericalTriangle_ext (funext v_S2JamT2_eq_saddle)

/-- At the Saddle 2 edge cosine the jammed packing is the Saddle 2 packing. -/
theorem s2JammedPacking_eq_saddle :
    s2JammedPacking saddle2CosEdge s2JammedHyp_saddle = n3Saddle2Packing :=
  threeTrianglePacking_ext (funext s2JammedTriangles_eq_saddle)

/-! ### Vertexwise continuity of the (b) families

The rolled and jammed coordinate maps are continuous on the open intervals
containing the family loci, so as the size parameter approaches a saddle the
27 vertex coordinates tend to those of `n3Saddle1Packing` / `n3Saddle2Packing`
in `ℝ`. Combined with the existing one-sided families, this yields packings of
strictly larger size that are arbitrarily close to the saddle in the
coordinate metric. -/

open Filter Topology

theorem continuousOn_sub_real {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x - g x) s := by
  convert hf.add hg.neg
  all_goals (try (ext x; simp [sub_eq_add_neg]))

theorem s1RollHyp_subset_Ioo : {c | S1RollHyp c} ⊆ Set.Ioo (-1 / 2 : ℝ) 0 :=
  fun _c h => ⟨h.gt_neg_half, h.lt_zero⟩

theorem s1Hyp_mem_Ioo {c : ℝ} (h : Saddle1Hyp c) : c ∈ Set.Ioo (-1 / 2 : ℝ) 0 :=
  ⟨h.gt_neg_half, h.lt_zero⟩

theorem s2JammedHyp_subset_Ioo :
    {ca | S2JammedHyp ca} ⊆ Set.Ioo (-1 / 3 : ℝ) 0 :=
  fun _ca h => ⟨h.gt_neg_third, lt_of_le_of_lt h.le_saddle saddle2CosEdge_neg⟩

theorem saddle2CosEdge_mem_Ioo : saddle2CosEdge ∈ Set.Ioo (-1 / 3 : ℝ) 0 :=
  ⟨saddle2CosEdge_gt_neg_third, saddle2CosEdge_neg⟩

theorem s1Ioo_one_sub_c_ne {c : ℝ} (hc : c ∈ Set.Ioo (-1 / 2 : ℝ) 0) : 1 - c ≠ 0 :=
  ne_of_gt (by linarith [hc.2] : 0 < 1 - c)

theorem s1Ioo_c_ne {c : ℝ} (hc : c ∈ Set.Ioo (-1 / 2 : ℝ) 0) : c ≠ 0 :=
  ne_of_lt hc.2

theorem s1Ioo_two_c_sq_sub_one_ne {c : ℝ} (hc : c ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    2 * c ^ 2 - 1 ≠ 0 := by
  have hdiff : c ^ 2 - (1 / 4 : ℝ) = (c - 1 / 2) * (c + 1 / 2) := by ring
  have hneg : (c - 1 / 2) * (c + 1 / 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [hc.2]) (by linarith [hc.1])
  have : c ^ 2 < 1 / 4 := by linarith [hdiff, hneg]
  exact ne_of_lt (by linarith : 2 * c ^ 2 - 1 < 0)

theorem s1Ioo_mu_den_ne {c : ℝ} (hc : c ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    8 * c ^ 4 * (1 - c) ≠ 0 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero (s1Ioo_c_ne hc)
  have hc4 : 0 < c ^ 4 := by
    have : c ^ 4 = (c ^ 2) ^ 2 := by ring
    rw [this]
    exact sq_pos_of_pos hc2
  exact ne_of_gt (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hc4)
    (by linarith [hc.2] : 0 < 1 - c))

theorem s1CHalf_ne_of_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    s1CHalf c ≠ 0 := by
  unfold s1CHalf saddle1CA cosEdgeParam
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  apply div_pos _ (by norm_num : (0 : ℝ) < 2)
  have hden := s1Ioo_one_sub_c_ne hc
  have : 1 + c / (1 - c) = 1 / (1 - c) := by
    field_simp [hden]
    try ring
    try (ring_nf; field_simp; ring)
  rw [this]
  exact div_pos (by norm_num) (by linarith [hc.2] : 0 < 1 - c)

theorem s2Ioo_one_add_ca_ne {ca : ℝ} (hca : ca ∈ Set.Ioo (-1 / 3 : ℝ) 0) :
    1 + ca ≠ 0 :=
  ne_of_gt (by linarith [hca.1] : 0 < 1 + ca)

theorem s2Ioo_ca_ne {ca : ℝ} (hca : ca ∈ Set.Ioo (-1 / 3 : ℝ) 0) : ca ≠ 0 :=
  ne_of_lt hca.2

theorem s2Ioo_sb2_den_ne {ca : ℝ} (hca : ca ∈ Set.Ioo (-1 / 3 : ℝ) 0) :
    3 * (1 + ca) ≠ 0 :=
  mul_ne_zero (by norm_num) (s2Ioo_one_add_ca_ne hca)

theorem continuous_saddle1Quartic : Continuous saddle1Quartic := by
  unfold saddle1Quartic
  exact (((continuous_const.mul (continuous_pow 4)).sub
        (continuous_const.mul (continuous_pow 3))).add
      (continuous_const.mul (continuous_pow 2))).add
    (continuous_const.mul continuous_id) |>.sub continuous_const

theorem continuousOn_saddle1Quartic :
    ContinuousOn saddle1Quartic (Set.Ioo (-1 / 2 : ℝ) 0) :=
  continuous_saddle1Quartic.continuousOn

theorem continuousOn_saddle1S :
    ContinuousOn saddle1S (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold saddle1S
  exact (continuousOn_sub_real continuousOn_const (continuousOn_id.pow 2)).sqrt

theorem continuousOn_saddle1CA :
    ContinuousOn saddle1CA (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold saddle1CA cosEdgeParam
  exact continuousOn_id.div (continuousOn_sub_real continuousOn_const continuousOn_id)
    fun _c hc => s1Ioo_one_sub_c_ne hc

theorem continuousOn_saddle1SA :
    ContinuousOn saddle1SA (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold saddle1SA
  exact (continuousOn_sub_real continuousOn_const (continuousOn_saddle1CA.pow 2)).sqrt

theorem continuousOn_saddle1Z :
    ContinuousOn saddle1Z (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold saddle1Z
  exact ((continuousOn_sub_real continuousOn_const continuousOn_saddle1CA).div_const 2).sqrt

theorem continuousOn_s1Mu :
    ContinuousOn s1Mu (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1Mu
  refine continuousOn_saddle1Quartic.div ?_ fun _c hc => s1Ioo_mu_den_ne hc
  exact (continuousOn_const.mul (continuousOn_id.pow 4)).mul
    (continuousOn_sub_real continuousOn_const continuousOn_id)

theorem continuousOn_s1CHalf :
    ContinuousOn s1CHalf (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1CHalf
  exact ((continuousOn_const.add continuousOn_saddle1CA).div_const 2).sqrt

theorem continuousOn_s1SM :
    ContinuousOn s1SM (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1SM
  exact continuousOn_s1Mu.sqrt.neg

theorem continuousOn_s1CM :
    ContinuousOn s1CM (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1CM
  exact (continuousOn_sub_real continuousOn_const continuousOn_s1Mu).sqrt

theorem continuousOn_s1SinA :
    ContinuousOn s1SinA (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1SinA
  exact (continuousOn_saddle1CA.mul continuousOn_s1SM).div continuousOn_s1CHalf
    fun _c hc => s1CHalf_ne_of_mem_Ioo hc

theorem continuousOn_two_c_sq_sub_one :
    ContinuousOn (fun c : ℝ => 2 * c ^ 2 - 1) (Set.Ioo (-1 / 2 : ℝ) 0) :=
  continuousOn_sub_real (continuousOn_const.mul (continuousOn_id.pow 2)) continuousOn_const

theorem continuousOn_s1CosA :
    ContinuousOn s1CosA (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1CosA
  refine (continuousOn_saddle1CA.mul continuousOn_s1CM).div ?_ ?_
  · exact continuousOn_two_c_sq_sub_one.mul continuousOn_s1CHalf
  · intro c hc
    exact mul_ne_zero (s1Ioo_two_c_sq_sub_one_ne hc) (s1CHalf_ne_of_mem_Ioo hc)

theorem continuousOn_s1SinB :
    ContinuousOn s1SinB (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1SinB
  exact (continuousOn_s1SM.mul continuousOn_s1CHalf).add
    (continuousOn_s1CM.mul continuousOn_saddle1Z)

theorem continuousOn_s1CosB :
    ContinuousOn s1CosB (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1CosB
  exact continuousOn_sub_real (continuousOn_s1CM.mul continuousOn_s1CHalf)
    (continuousOn_s1SM.mul continuousOn_saddle1Z)

theorem continuousOn_s1SinG :
    ContinuousOn s1SinG (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1SinG
  exact continuousOn_sub_real (continuousOn_s1SM.mul continuousOn_s1CHalf)
    (continuousOn_s1CM.mul continuousOn_saddle1Z)

theorem continuousOn_s1CosG :
    ContinuousOn s1CosG (Set.Ioo (-1 / 2 : ℝ) 0) := by
  unfold s1CosG
  exact (continuousOn_s1CM.mul continuousOn_s1CHalf).add
    (continuousOn_s1SM.mul continuousOn_saddle1Z)

theorem continuousOn_v_S1T0 (k j : Fin 3) :
    ContinuousOn (fun c => v_S1T0 c k j) (Set.Ioo (-1 / 2 : ℝ) 0) := by
  fin_cases k <;> fin_cases j <;>
    simp [v_S1T0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_saddle1SA.mul continuousOn_id
  · exact (continuousOn_saddle1SA.mul continuousOn_saddle1S).neg
  · exact continuousOn_saddle1CA
  · exact continuousOn_saddle1SA
  · exact continuousOn_const
  · exact continuousOn_saddle1CA

theorem continuousOn_v_S1T1 (k j : Fin 3) :
    ContinuousOn (fun c => v_S1T1 c k j) (Set.Ioo (-1 / 2 : ℝ) 0) := by
  fin_cases k <;> fin_cases j <;>
    simp [v_S1T1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_saddle1SA
  · exact continuousOn_const
  · exact continuousOn_saddle1CA
  · exact continuousOn_saddle1SA.mul continuousOn_id
  · exact continuousOn_saddle1SA.mul continuousOn_saddle1S
  · exact continuousOn_saddle1CA

theorem continuousOn_v_S1RollT2 (k j : Fin 3) :
    ContinuousOn (fun c => v_S1RollT2 c k j) (Set.Ioo (-1 / 2 : ℝ) 0) := by
  fin_cases k <;> fin_cases j <;>
    simp [v_S1RollT2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · exact continuousOn_s1CosA.mul continuousOn_id
  · exact (continuousOn_s1CosA.mul continuousOn_saddle1S).neg
  · exact continuousOn_s1SinA
  · exact continuousOn_s1CosB.mul continuousOn_id
  · exact continuousOn_s1CosB.mul continuousOn_saddle1S
  · exact continuousOn_s1SinB
  · exact continuousOn_s1CosG.mul continuousOn_id
  · exact continuousOn_s1CosG.mul continuousOn_saddle1S
  · exact continuousOn_s1SinG

/-- Vertex-coordinate bundle of the rolled Saddle 1 family: triangle `i`,
    vertex `k`, Cartesian component `j`. -/
def s1FamilyVerts (c : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ
  | ⟨0, _⟩, k, j => v_S1T0 c k j
  | ⟨1, _⟩, k, j => v_S1T1 c k j
  | ⟨2, _⟩, k, j => v_S1RollT2 c k j

/-- Vertex-coordinate bundle of the equatorial Saddle 1 packing. -/
def s1SaddleVerts (c : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ
  | ⟨0, _⟩, k, j => v_S1T0 c k j
  | ⟨1, _⟩, k, j => v_S1T1 c k j
  | ⟨2, _⟩, k, j => v_S1T2 c k j

theorem s1FamilyVerts_eq_saddle {c : ℝ} (h : Saddle1Hyp c) (i k j : Fin 3) :
    s1FamilyVerts c i k j = s1SaddleVerts c i k j := by
  fin_cases i
  · rfl
  · rfl
  · exact congr_fun (v_S1RollT2_eq_saddle h k) j

theorem continuousOn_s1FamilyVerts (i k j : Fin 3) :
    ContinuousOn (fun c => s1FamilyVerts c i k j) (Set.Ioo (-1 / 2 : ℝ) 0) := by
  fin_cases i
  · exact continuousOn_v_S1T0 k j
  · exact continuousOn_v_S1T1 k j
  · exact continuousOn_v_S1RollT2 k j

/-- As `c` approaches a Saddle 1 root along the rolled family, every vertex
    coordinate tends to the corresponding coordinate of `n3Saddle1Packing`. -/
theorem s1FamilyVerts_tendsto {cstar : ℝ} (h : Saddle1Hyp cstar) (i k j : Fin 3) :
    Tendsto (fun c => s1FamilyVerts c i k j)
      (nhdsWithin cstar {c | S1RollHyp c})
      (nhds (s1SaddleVerts cstar i k j)) := by
  have hT :=
    (continuousOn_s1FamilyVerts i k j).continuousWithinAt (s1Hyp_mem_Ioo h)
  have hT' := hT.mono_left (nhdsWithin_mono cstar s1RollHyp_subset_Ioo)
  simpa [s1FamilyVerts_eq_saddle h] using hT'

/-- For every `ε > 0` there is a rolled packing of strictly larger size whose
    27 vertex coordinates all lie within `ε` of the Saddle 1 packing. -/
theorem saddle1_not_local_max_nearby {cstar : ℝ} (h : Saddle1Hyp cstar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c, S1RollHyp c ∧ c < cstar ∧ saddle1CA c < saddle1CA cstar ∧
      ∀ i k j, dist (s1FamilyVerts c i k j) (s1SaddleVerts cstar i k j) < ε := by
  have hEv : ∀ᶠ c in nhdsWithin cstar {c | S1RollHyp c},
      ∀ i : Fin 3, ∀ k : Fin 3, ∀ j : Fin 3,
        dist (s1FamilyVerts c i k j) (s1SaddleVerts cstar i k j) < ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun j => ?_
    exact (Metric.tendsto_nhds.1 (s1FamilyVerts_tendsto h i k j) ε hε)
  rw [eventually_iff, Metric.mem_nhdsWithin_iff] at hEv
  obtain ⟨δ, hδpos, hsub⟩ := hEv
  obtain ⟨c, hcroll, _hgappos, hgaplt, hclt⟩ := saddle1_not_local_max_family h hδpos
  have hcball : c ∈ Metric.ball cstar δ := by
    have habs : |c - cstar| = cstar - c := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hclt))]
      ring
    rw [Metric.mem_ball, Real.dist_eq, habs]
    exact hgaplt
  refine ⟨c, hcroll, hclt, ?_, hsub ⟨hcball, hcroll⟩⟩
  exact cosEdgeParam_strictMono (s1r_c_lt_one hcroll) (s1_c_lt_one h) hclt

theorem continuous_s2Q : Continuous s2Q := by
  unfold s2Q
  -- 8 * ca ^ 2 - ca - 1
  exact ((continuous_const.mul (continuous_pow 2)).sub continuous_id).sub continuous_const

theorem continuousOn_s2Q :
    ContinuousOn s2Q (Set.Ioo (-1 / 3 : ℝ) 0) :=
  continuous_s2Q.continuousOn

theorem continuousOn_s2JammedSB2 :
    ContinuousOn s2JammedSB2 (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedSB2
  exact continuousOn_s2Q.div
    (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
    fun _ca hca => s2Ioo_sb2_den_ne hca

theorem continuousOn_s2JammedSB :
    ContinuousOn s2JammedSB (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedSB
  exact continuousOn_s2JammedSB2.sqrt.neg

theorem continuousOn_s2JammedCB :
    ContinuousOn s2JammedCB (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedCB
  exact (continuousOn_sub_real continuousOn_const continuousOn_s2JammedSB2).sqrt

theorem continuousOn_s2JammedSA :
    ContinuousOn s2JammedSA (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedSA
  exact (continuousOn_sub_real continuousOn_const (continuousOn_id.pow 2)).sqrt

theorem continuousOn_s2JammedP :
    ContinuousOn s2JammedP (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedP
  refine (continuousOn_s2JammedCB.neg.mul (continuousOn_const.add continuousOn_id)).div ?_ ?_
  · exact continuousOn_const.mul continuousOn_id
  · intro ca hca
    exact mul_ne_zero (by norm_num) (s2Ioo_ca_ne hca)

theorem continuousOn_s2JammedQ :
    ContinuousOn s2JammedQ (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedQ
  exact (continuousOn_s2JammedSB.mul continuousOn_s2JammedSA).div
    continuousOn_id.neg fun _ca hca => neg_ne_zero.mpr (s2Ioo_ca_ne hca)

theorem continuousOn_s2JammedR :
    ContinuousOn s2JammedR (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedR
  exact (continuousOn_s2JammedSB.mul (continuousOn_const.add continuousOn_id)).div
    continuousOn_id fun _ca hca => s2Ioo_ca_ne hca

theorem continuousOn_s2JammedW :
    ContinuousOn s2JammedW (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedW
  refine (continuousOn_s2JammedCB.mul continuousOn_s2JammedSA).div ?_ ?_
  · exact continuousOn_const.mul continuousOn_id
  · intro ca hca
    exact mul_ne_zero (by norm_num) (s2Ioo_ca_ne hca)

theorem continuousOn_s2JammedCG :
    ContinuousOn s2JammedCG (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedCG
  exact (continuousOn_s2JammedP.add continuousOn_s2JammedQ).div_const 2

theorem continuousOn_s2JammedCD :
    ContinuousOn s2JammedCD (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedCD
  exact (continuousOn_sub_real continuousOn_s2JammedP continuousOn_s2JammedQ).div_const 2

theorem continuousOn_s2JammedSG :
    ContinuousOn s2JammedSG (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedSG
  exact (continuousOn_s2JammedR.add continuousOn_s2JammedW).div_const 2

theorem continuousOn_s2JammedSD :
    ContinuousOn s2JammedSD (Set.Ioo (-1 / 3 : ℝ) 0) := by
  unfold s2JammedSD
  exact (continuousOn_sub_real continuousOn_s2JammedR continuousOn_s2JammedW).div_const 2

theorem continuousOn_v_S2JamT2 (k j : Fin 3) :
    ContinuousOn (fun ca => v_S2JamT2 ca k j) (Set.Ioo (-1 / 3 : ℝ) 0) := by
  fin_cases k <;> fin_cases j <;>
    simp [v_S2JamT2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · exact continuousOn_s2JammedCB
  · exact continuousOn_const
  · exact continuousOn_s2JammedSB
  · exact continuousOn_s2JammedCG.neg.div_const 2
  · exact (continuousOn_s2JammedCG.mul (continuousOn_const (c := sq3))).neg.div_const 2
  · exact continuousOn_s2JammedSG
  · exact continuousOn_s2JammedCD.neg.div_const 2
  · exact (continuousOn_s2JammedCD.mul (continuousOn_const (c := sq3))).neg.div_const 2
  · exact continuousOn_s2JammedSD

theorem continuousOn_v_S2JamT0 (k j : Fin 3) :
    ContinuousOn (fun ca => v_S2JamT0 ca k j) (Set.Ioo (-1 / 3 : ℝ) 0) := by
  fin_cases k <;> fin_cases j <;>
    simp [v_S2JamT0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · exact continuousOn_s2JammedCB.neg.div_const 2
  · exact (continuousOn_s2JammedCB.mul (continuousOn_const (c := sq3))).div_const 2
  · exact continuousOn_s2JammedSB
  · exact continuousOn_s2JammedCG
  · exact continuousOn_const
  · exact continuousOn_s2JammedSG
  · exact continuousOn_s2JammedCD
  · exact continuousOn_const
  · exact continuousOn_s2JammedSD

theorem continuousOn_v_S2JamT1 (k j : Fin 3) :
    ContinuousOn (fun ca => v_S2JamT1 ca k j) (Set.Ioo (-1 / 3 : ℝ) 0) := by
  fin_cases k <;> fin_cases j <;>
    simp [v_S2JamT1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · exact continuousOn_s2JammedCB.neg.div_const 2
  · exact (continuousOn_s2JammedCB.mul (continuousOn_const (c := sq3))).neg.div_const 2
  · exact continuousOn_s2JammedSB
  · exact continuousOn_s2JammedCG.neg.div_const 2
  · exact (continuousOn_s2JammedCG.mul (continuousOn_const (c := sq3))).div_const 2
  · exact continuousOn_s2JammedSG
  · exact continuousOn_s2JammedCD.neg.div_const 2
  · exact (continuousOn_s2JammedCD.mul (continuousOn_const (c := sq3))).div_const 2
  · exact continuousOn_s2JammedSD

/-- Vertex-coordinate bundle of the jammed Saddle 2 family. -/
def s2FamilyVerts (ca : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ
  | ⟨0, _⟩, k, j => v_S2JamT0 ca k j
  | ⟨1, _⟩, k, j => v_S2JamT1 ca k j
  | ⟨2, _⟩, k, j => v_S2JamT2 ca k j

/-- Vertex-coordinate bundle of the Saddle 2 packing (independent of `ca`). -/
def s2SaddleVerts : Fin 3 → Fin 3 → Fin 3 → ℝ
  | ⟨0, _⟩, k, j => v_S2T0 k j
  | ⟨1, _⟩, k, j => v_S2T1 k j
  | ⟨2, _⟩, k, j => v_S2T2 k j

theorem s2FamilyVerts_eq_saddle (i k j : Fin 3) :
    s2FamilyVerts saddle2CosEdge i k j = s2SaddleVerts i k j := by
  fin_cases i
  · exact congr_fun (v_S2JamT0_eq_saddle k) j
  · exact congr_fun (v_S2JamT1_eq_saddle k) j
  · exact congr_fun (v_S2JamT2_eq_saddle k) j

theorem continuousOn_s2FamilyVerts (i k j : Fin 3) :
    ContinuousOn (fun ca => s2FamilyVerts ca i k j) (Set.Ioo (-1 / 3 : ℝ) 0) := by
  fin_cases i
  · exact continuousOn_v_S2JamT0 k j
  · exact continuousOn_v_S2JamT1 k j
  · exact continuousOn_v_S2JamT2 k j

/-- As `ca` approaches `saddle2CosEdge` along the jammed family, every vertex
    coordinate tends to the corresponding coordinate of `n3Saddle2Packing`. -/
theorem s2FamilyVerts_tendsto (i k j : Fin 3) :
    Tendsto (fun ca => s2FamilyVerts ca i k j)
      (nhdsWithin saddle2CosEdge {ca | S2JammedHyp ca})
      (nhds (s2SaddleVerts i k j)) := by
  have hT :=
    (continuousOn_s2FamilyVerts i k j).continuousWithinAt saddle2CosEdge_mem_Ioo
  have hT' := hT.mono_left (nhdsWithin_mono saddle2CosEdge s2JammedHyp_subset_Ioo)
  simpa [s2FamilyVerts_eq_saddle] using hT'

/-- For every `ε > 0` there is a jammed packing of strictly larger size whose
    27 vertex coordinates all lie within `ε` of the Saddle 2 packing. -/
theorem saddle2_not_local_max_nearby {ε : ℝ} (hε : 0 < ε) :
    ∃ ca, S2JammedHyp ca ∧ ca < saddle2CosEdge ∧
      ∀ i k j, dist (s2FamilyVerts ca i k j) (s2SaddleVerts i k j) < ε := by
  have hEv : ∀ᶠ ca in nhdsWithin saddle2CosEdge {ca | S2JammedHyp ca},
      ∀ i : Fin 3, ∀ k : Fin 3, ∀ j : Fin 3,
        dist (s2FamilyVerts ca i k j) (s2SaddleVerts i k j) < ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun j => ?_
    exact (Metric.tendsto_nhds.1 (s2FamilyVerts_tendsto i k j) ε hε)
  rw [eventually_iff, Metric.mem_nhdsWithin_iff] at hEv
  obtain ⟨δ, hδpos, hsub⟩ := hEv
  obtain ⟨ca, hcahyp, _hgappos, hgaplt, hcalt⟩ := saddle2_not_local_max_family hδpos
  have hcball : ca ∈ Metric.ball saddle2CosEdge δ := by
    have habs : |ca - saddle2CosEdge| = saddle2CosEdge - ca := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hcalt))]
      ring
    rw [Metric.mem_ball, Real.dist_eq, habs]
    exact hgaplt
  exact ⟨ca, hcahyp, hcalt, hsub ⟨hcball, hcahyp⟩⟩

/-! ### Stationarity (a): the reduced-slice statement that is proved

The only first-order stationarity statement available is in `N3Optimal`
Part 5, for a reduced two-parameter width function `W(δ, ψ)` of the
tilted-equatorial slice (`δ` = latitude, `ψ` = yaw, `t = tan R` a size
parameter). At the origin `(δ, ψ) = (0, 0)`:

* the two active-branch gradients are opposite, and the multipliers
  `1/2`, `1/2` are a KKT certificate in this two-dimensional slice
  (`tilted_opposite_gradients_and_kkt`);
* transverse to the crease, the directional derivative of
  `W = max(W₁, W₂)` is strictly positive (`tilted_first_order_V_pos`);
* along the rolling crease, the formal quadratic coefficient of `W` is
  `-3t(t²-2)/(8(t²+1)) < 0` for `t > √2` (`tilted_crease_quadratic_coeff_neg`).

These identities are not a Farkas / KKT certificate on configuration
space `SO(3)³ / SO(3)`, and they are not identified with
`n3Saddle1Packing` or `n3Saddle2Packing`. The packaged theorem below
records exactly that reduced-slice statement; no lifting to the
three-triangle packings is claimed. -/

/-- Reduced-slice stationarity package: KKT at the origin in the `(δ, ψ)`
    width coordinates, a strictly positive first-order directional
    derivative of `W = max(W₁, W₂)` transverse to the crease, and a
    negative formal quadratic coefficient along the crease for `t > √2`.
    Scope: the tilted-equatorial width function of `N3Optimal` Part 5.
    This is not a certificate on `SO(3)³ / SO(3)` and is not identified
    with either three-triangle saddle packing. -/
theorem n3_saddle_reduced_slice_stationarity (t : ℝ) (ht : 0 < t)
    (ht2 : 2 < t ^ 2) :
    ((1 / 2) * (gradW1_origin t).1 + (1 / 2) * (gradW2_origin t).1 = 0 ∧
      (1 / 2) * (gradW1_origin t).2 + (1 / 2) * (gradW2_origin t).2 = 0) ∧
    (∀ δ ψ, t * δ + 2 * ψ ≠ 0 →
      0 < (sq3 * t / (t ^ 2 + 4)) * |t * δ + 2 * ψ|) ∧
    -3 * t * (t ^ 2 - 2) / (8 * (t ^ 2 + 1)) < 0 := by
  refine ⟨(tilted_opposite_gradients_and_kkt t).2.2, ?_, 
      (tilted_crease_quadratic_coeff_neg t ht ht2).2⟩
  intro δ ψ htrans
  exact (tilted_first_order_V_pos t δ ψ ht htrans).2

/-! ### Saddle 2, (a) — contact Farkas certificate

The three active contacts are the cyclic vertex-in-edge incidences of the
turbine: the apex of `T_{k+2}` lies on the vertical edge of `T_k`. Each
contact scalar is `g = v · (u × w)` (`edgeNormal 0` of the edge triangle
dotted with the apex), and feasibility of the packing is `g ≤ 0` (the
apex stays out of the open half-space of that separating meridian; see
`disjoint_S2T0_S2T2` and its cyclic analogues).

The size coordinate is the edge cosine `ca`. A smooth equilateral
reference family through the packing (not the jammed family of (b))
keeps the apex of `T₂` at `(1,0,0)` and the base equator-symmetric:
`s2RefZ ca = √((1-ca)/2)`, `s2RefY ca = -√((1+ca-2ca²)/2)`, with `T₀`
and `T₁` the `120°` and `240°` rotates of that reference. At
`ca = saddle2CosEdge` this recovers `n3Saddle2Packing`. Along this
family the `T₂`-apex / `T₀`-vertical contact reduces to
`g(ca) = (s2RefY ca - ca √3) · s2RefZ ca`, whose derivative at the
saddle is `s2Contact_dca = -z √11 / (2 ρ)`.

A tangent vector is a triple of space-frame angular velocities
`ω : Fin 3 → Vec3` together with `dca : ℝ`. The linearization of
contact `k` is `s2LinContact`. The Farkas multipliers are equal and
positive, `saddle2FarkasMul = 2 ρ / (3 z √11)`, and
`saddle2_farkas_identity` is the linear-algebra identity
`∑ λ ∇g_k = (0, -1)` in `(so(3)³)* ⊕ ℝ d(ca)` (in fact the `so(3)³`
component is exactly zero, not merely diagonal). Consequently
`saddle2_farkas_no_first_order_increase`: any tangent that keeps all
three linearized contacts feasible (`s2LinContact k ≤ 0`) satisfies
`dca ≥ 0`, i.e. cannot increase `θ` to first order. -/

/-- Nonnegative Farkas multiplier for each of the three Saddle 2 contacts. -/
def saddle2FarkasMul : ℝ :=
  2 * saddle2Rho / (3 * saddle2Z * sq11)

theorem saddle2FarkasMul_pos : 0 < saddle2FarkasMul := by
  unfold saddle2FarkasMul
  exact div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) saddle2Rho_pos)
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) saddle2Z_pos) sq11_pos)

/-- Common `∂g/∂ca` of the three contacts at the Saddle 2 packing, for the
    smooth equilateral reference family. -/
def s2Contact_dca : ℝ :=
  -saddle2Z * sq11 / (2 * saddle2Rho)

theorem s2Contact_dca_neg : s2Contact_dca < 0 := by
  unfold s2Contact_dca
  have hnum : -saddle2Z * sq11 < 0 := by
    have : -saddle2Z * sq11 = -(saddle2Z * sq11) := by ring
    rw [this]
    exact neg_neg_of_pos (mul_pos saddle2Z_pos sq11_pos)
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (by norm_num : (0 : ℝ) < 2) saddle2Rho_pos)

/-- Height of the equator-symmetric base in the smooth reference family. -/
def s2RefZ (ca : ℝ) : ℝ := Real.sqrt ((1 - ca) / 2)

/-- Signed `y`-coordinate (negative branch) of the reference base. -/
def s2RefY (ca : ℝ) : ℝ :=
  -Real.sqrt ((1 + ca - 2 * ca ^ 2) / 2)

theorem s2RefZ_saddle : s2RefZ saddle2CosEdge = saddle2Z := by
  unfold s2RefZ saddle2Z
  have h : (1 - saddle2CosEdge) / 2 = (15 + sq33) / 32 := by
    unfold saddle2CosEdge
    have h16 : (16 : ℝ) ≠ 0 := by norm_num
    field_simp [h16]
    try ring
    try (ring_nf; field_simp; ring)
  rw [h]

theorem s2RefY_sq_saddle :
    (saddle2CosEdge * sq3) ^ 2 = (1 + saddle2CosEdge - 2 * saddle2CosEdge ^ 2) / 2 := by
  have hQ := s2Q_saddle
  unfold s2Q at hQ
  have h3c : (saddle2CosEdge * sq3) ^ 2 = 3 * saddle2CosEdge ^ 2 := by
    ring_nf
    rw [sq3_sq]
    try ring
  rw [h3c]
  have hden : (2 : ℝ) ≠ 0 := by norm_num
  apply (eq_div_iff hden).mpr
  linarith [hQ]

theorem sq33_eq_sq11_mul_sq3 : sq33 = sq11 * sq3 := by
  have hsq : (sq11 * sq3) ^ 2 = sq33 ^ 2 := by
    rw [mul_pow, sq11_sq, sq3_sq, sq33_sq]
    norm_num
  exact ((sq_eq_sq₀ (mul_nonneg (le_of_lt sq11_pos) (le_of_lt sq3_pos))
    (le_of_lt sq33_pos)).mp hsq).symm

theorem s2RefY_saddle : s2RefY saddle2CosEdge = saddle2CosEdge * sq3 := by
  have hnn : 0 ≤ (1 + saddle2CosEdge - 2 * saddle2CosEdge ^ 2) / 2 := by
    have := s2RefY_sq_saddle
    have : 0 ≤ (saddle2CosEdge * sq3) ^ 2 := sq_nonneg _
    linarith
  have hy : s2RefY saddle2CosEdge ^ 2 =
      (saddle2CosEdge * sq3) ^ 2 := by
    unfold s2RefY
    rw [neg_sq, Real.sq_sqrt hnn, s2RefY_sq_saddle]
  have hypos : s2RefY saddle2CosEdge ≤ 0 := by
    unfold s2RefY
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hca : saddle2CosEdge * sq3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt saddle2CosEdge_neg) (le_of_lt sq3_pos)
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hy with h | h
  · exact h
  · -- both nonpositive and opposites, hence both zero, hence equal
    linarith [hypos, hca]

/-- The formula `y' = (1 - 4 ca)/(4 y)` for the reference branch, evaluated at
    the saddle, together with `y = ca √3`, yields `s2Contact_dca`. -/
theorem s2Contact_dca_eq_refDeriv :
    ((1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge) - sq3) * saddle2Z =
      s2Contact_dca := by
  rw [s2RefY_saddle]
  have hca : saddle2CosEdge ≠ 0 := ne_of_lt saddle2CosEdge_neg
  have hsq3 : (sq3 : ℝ) ≠ 0 := ne_of_gt sq3_pos
  have h1s : (1 - sq33 : ℝ) ≠ 0 := by linarith [sq33_gt_one]
  have h16 : 1 - 16 * saddle2CosEdge = sq33 := by
    unfold saddle2CosEdge; ring
  have hstep :
      (1 - 4 * saddle2CosEdge) / (4 * (saddle2CosEdge * sq3)) - sq3 -
        ((1 - 16 * saddle2CosEdge) / (4 * saddle2CosEdge * sq3)) = 0 := by
    field_simp [hca, hsq3]
    try ring_nf
    rw [sq3_sq]
    ring
  have hstep' :
      (1 - 4 * saddle2CosEdge) / (4 * (saddle2CosEdge * sq3)) - sq3 =
        (1 - 16 * saddle2CosEdge) / (4 * saddle2CosEdge * sq3) := by
    linarith [hstep]
  rw [hstep', h16]
  have hL :
      sq33 / (4 * saddle2CosEdge * sq3) * saddle2Z =
        4 * sq33 * saddle2Z / ((1 - sq33) * sq3) := by
    have hcaeq : saddle2CosEdge = (1 - sq33) / 16 := rfl
    rw [hcaeq]
    field_simp [h1s, hsq3]
    try ring
    try (ring_nf; field_simp; ring)
  have hR : s2Contact_dca = 4 * sq11 * saddle2Z / (1 - sq33) := by
    unfold s2Contact_dca saddle2Rho
    have : 2 * ((sq33 - 1) / 8) = (sq33 - 1) / 4 := by ring
    rw [this]
    have hs : sq33 - 1 ≠ 0 := by linarith [sq33_gt_one]
    field_simp [hs, h1s]
    try ring
    try (ring_nf; field_simp; ring)
  rw [hL, hR]
  have : (4 : ℝ) * sq33 * saddle2Z / ((1 - sq33) * sq3) =
      4 * sq11 * saddle2Z / (1 - sq33) := by
    rw [sq33_eq_sq11_mul_sq3]
    have h1s' : 1 - sq11 * sq3 ≠ 0 := by rw [← sq33_eq_sq11_mul_sq3]; exact h1s
    field_simp [h1s', hsq3]
    try ring
    try (ring_nf; field_simp; ring)
  exact this

/-- Linearization of the cyclic Saddle 2 contacts at the packing. Contact
    `k` is the apex of triangle `k + 2` on the vertical edge of triangle `k`. -/
def s2LinContact (k : Fin 3) (ω : Fin 3 → Vec3) (dca : ℝ) : ℝ :=
  2 * saddle2Rho * saddle2Z * ((ω (k + 2)) 2 - (ω k) 2) + s2Contact_dca * dca

/-- The so(3)³ components of the three contact gradients sum to zero, and the
    `ca`-components with equal multipliers `saddle2FarkasMul` sum to `-1`. -/
theorem saddle2_farkas_identity (ω : Fin 3 → Vec3) (dca : ℝ) :
    saddle2FarkasMul *
      (s2LinContact 0 ω dca + s2LinContact 1 ω dca + s2LinContact 2 ω dca) =
      -dca := by
  unfold s2LinContact
  have h0 : (0 : Fin 3) + 2 = 2 := rfl
  have h1 : (1 : Fin 3) + 2 = 0 := rfl
  have h2 : (2 : Fin 3) + 2 = 1 := rfl
  rw [h0, h1, h2]
  -- ω terms cancel; remains `saddle2FarkasMul * (3 * s2Contact_dca * dca) = -dca`.
  unfold saddle2FarkasMul s2Contact_dca
  have hρ : saddle2Rho ≠ 0 := ne_of_gt saddle2Rho_pos
  have hz : saddle2Z ≠ 0 := ne_of_gt saddle2Z_pos
  have h11 : (sq11 : ℝ) ≠ 0 := ne_of_gt sq11_pos
  field_simp [hρ, hz, h11]
  try ring
  try (ring_nf; field_simp; ring)

/-- First-order stationarity of Saddle 2: every tangent direction that keeps
    the three linearized contacts feasible (`s2LinContact k ≤ 0`) has
    `dca ≥ 0`, hence cannot increase `θ` to first order. -/
theorem saddle2_farkas_no_first_order_increase (ω : Fin 3 → Vec3) (dca : ℝ)
    (hfeas : ∀ k : Fin 3, s2LinContact k ω dca ≤ 0) :
    0 ≤ dca := by
  have hsum :
      s2LinContact 0 ω dca + s2LinContact 1 ω dca + s2LinContact 2 ω dca ≤ 0 :=
    add_nonpos (add_nonpos (hfeas 0) (hfeas 1)) (hfeas 2)
  have hid := saddle2_farkas_identity ω dca
  have hmul := saddle2FarkasMul_pos
  have : saddle2FarkasMul *
      (s2LinContact 0 ω dca + s2LinContact 1 ω dca + s2LinContact 2 ω dca) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmul) hsum
  linarith [hid]

/-! ### Saddle 2: linearized contacts are derivatives of the raw `g`

`rotVec ω t` is the action of `exp(t [ω]_×)` (Rodrigues, with the zero
axis handled separately). The raw contact `s2ContactPath k ω dca t` is
`g = v · (u × w)` along the path that rotates triangle `i` by
`exp(t [ω i]_×)` and moves the size to `saddle2CosEdge + t * dca` in the
smooth equilateral reference family. `saddle2_linContact_hasDerivAt`
identifies `s2LinContact` with the derivative of this path at `t = 0`. -/

theorem eq_zero_of_dot_self_eq_zero {ω : Vec3} (h : dot ω ω = 0) : ω = 0 := by
  by_contra hne
  exact (ne_of_gt (dot_self_pos_of_ne_zero hne)) h

theorem cross_zero_left (v : Vec3) : cross 0 v = 0 := by
  unfold cross
  ext i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- Space-frame action of `exp(t [ω]_×)` on a vector. -/
def rotVec (ω : Vec3) (t : ℝ) (v : Vec3) : Vec3 :=
  if dot ω ω = 0 then v
  else
    v + (Real.sin (t * Real.sqrt (dot ω ω)) / Real.sqrt (dot ω ω)) • cross ω v +
      ((1 - Real.cos (t * Real.sqrt (dot ω ω))) / (Real.sqrt (dot ω ω)) ^ 2) •
        cross ω (cross ω v)

theorem rotVec_zero_time (ω v : Vec3) : rotVec ω 0 v = v := by
  unfold rotVec
  split_ifs with h
  · rfl
  · have hθ : Real.sqrt (dot ω ω) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (dot_self_nonneg ω) (Ne.symm h)))
    simp [Real.sin_zero, Real.cos_zero, hθ]

theorem hasDerivAt_id_mul_const (θ : ℝ) :
    HasDerivAt (fun t : ℝ => t * θ) θ 0 := by
  convert (hasDerivAt_id' (0 : ℝ)).mul_const θ
  <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)


theorem hasDerivAt_rotVec_sin_coeff {θ : ℝ} (hθne : θ ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sin (t * θ) / θ) 1 0 := by
  have hidθ := hasDerivAt_id_mul_const θ
  have hcomp : HasDerivAt (fun t : ℝ => Real.sin (t * θ)) θ 0 := by
    have hsin0 := Real.hasDerivAt_sin (0 * θ)
    have := HasDerivAt.scomp (0 : ℝ) hsin0 hidθ
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have : HasDerivAt (fun t : ℝ => Real.sin (t * θ) / θ) (θ / θ) 0 :=
    hcomp.div_const θ
  have hθθ : (θ : ℝ) / θ = 1 := div_self hθne
  rwa [hθθ] at this

theorem hasDerivAt_rotVec_cos_coeff (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - Real.cos (t * θ)) / θ ^ 2) 0 0 := by
  have hidθ := hasDerivAt_id_mul_const θ
  have hcosθ : HasDerivAt (fun t : ℝ => Real.cos (t * θ)) 0 0 := by
    have hcos0 := Real.hasDerivAt_cos (0 * θ)
    have := HasDerivAt.scomp (0 : ℝ) hcos0 hidθ
    -- deriv = θ • (-sin (0*θ)) = 0
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have h1c : HasDerivAt (fun t : ℝ => 1 - Real.cos (t * θ)) 0 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hcosθ
    <;> (try simp only [Pi.sub_apply, sub_self, zero_sub, sub_zero]; try ring; try rfl; try norm_num)
  convert h1c.div_const (θ ^ 2)
  <;> (try simp only [Pi.div_apply, zero_div]; try ring; try rfl; try norm_num)

theorem hasDerivAt_rotVec (ω v : Vec3) :
    HasDerivAt (fun t => rotVec ω t v) (cross ω v) 0 := by
  unfold rotVec
  by_cases h : dot ω ω = 0
  · have hω : ω = 0 := eq_zero_of_dot_self_eq_zero h
    simp only [h, ↓reduceIte]
    have : cross ω v = 0 := by
      rw [hω]
      exact cross_zero_left v
    rw [this]
    exact hasDerivAt_const 0 v
  · have hθsq : 0 < dot ω ω :=
      lt_of_le_of_ne (dot_self_nonneg ω) (Ne.symm h)
    have hθpos : 0 < Real.sqrt (dot ω ω) := Real.sqrt_pos.mpr hθsq
    have hθne : Real.sqrt (dot ω ω) ≠ 0 := ne_of_gt hθpos
    simp only [h, ↓reduceIte]
    set θ := Real.sqrt (dot ω ω)
    have hsin := hasDerivAt_rotVec_sin_coeff hθne
    have hcos := hasDerivAt_rotVec_cos_coeff θ
    have hv : HasDerivAt (fun _ : ℝ => v) (0 : Vec3) 0 := hasDerivAt_const 0 v
    have hterm1 :
        HasDerivAt (fun t : ℝ => (Real.sin (t * θ) / θ) • cross ω v) (cross ω v) 0 := by
      have := hsin.smul_const (cross ω v)
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    have hterm2 :
        HasDerivAt (fun t : ℝ => ((1 - Real.cos (t * θ)) / θ ^ 2) •
          cross ω (cross ω v)) 0 0 := by
      have := hcos.smul_const (cross ω (cross ω v))
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    have := (hv.add hterm1).add hterm2
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)


theorem hasDerivAt_cross_const_left (ω : Vec3) {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => cross ω (f x)) (cross ω f') t := by
  refine hasDerivAt_pi.2 ?_
  intro i
  have hf0 := hasDerivAt_pi.1 hf 0
  have hf1 := hasDerivAt_pi.1 hf 1
  have hf2 := hasDerivAt_pi.1 hf 2
  fin_cases i
  · convert (HasDerivAt.const_mul (ω 1) hf2).sub (HasDerivAt.const_mul (ω 2) hf1) using 2
    <;> (try simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]; try rfl; try ring)
  · convert (HasDerivAt.const_mul (ω 2) hf0).sub (HasDerivAt.const_mul (ω 0) hf2) using 2
    <;> (try simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]; try rfl; try ring)
  · convert (HasDerivAt.const_mul (ω 0) hf1).sub (HasDerivAt.const_mul (ω 1) hf0) using 2
    <;> (try simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]; try rfl; try ring)

/-- `d/dt |_{0}` of `rotVec ω t (v t)` is `ω × v(0) + v'(0)`. -/
theorem hasDerivAt_rotVec_comp {v : ℝ → Vec3} {v' : Vec3} (ω : Vec3)
    (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun t => rotVec ω t (v t)) (cross ω (v 0) + v') 0 := by
  unfold rotVec
  by_cases h : dot ω ω = 0
  · have hω : ω = 0 := eq_zero_of_dot_self_eq_zero h
    simp only [h, ↓reduceIte]
    have : cross ω (v 0) = 0 := by
      rw [hω]
      exact cross_zero_left (v 0)
    rw [this, zero_add]
    exact hv
  · have hθsq : 0 < dot ω ω :=
      lt_of_le_of_ne (dot_self_nonneg ω) (Ne.symm h)
    have hθpos : 0 < Real.sqrt (dot ω ω) := Real.sqrt_pos.mpr hθsq
    have hθne : Real.sqrt (dot ω ω) ≠ 0 := ne_of_gt hθpos
    simp only [h, ↓reduceIte]
    set θ := Real.sqrt (dot ω ω)
    have hsin := hasDerivAt_rotVec_sin_coeff hθne
    have hcos := hasDerivAt_rotVec_cos_coeff θ
    have hcross1 := hasDerivAt_cross_const_left ω hv
    have hcross2 := hasDerivAt_cross_const_left ω hcross1
    have hterm1 :
        HasDerivAt (fun t => (Real.sin (t * θ) / θ) • cross ω (v t))
          (cross ω (v 0)) 0 := by
      have := hsin.smul hcross1
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, zero_div, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    have hterm2 :
        HasDerivAt (fun t => ((1 - Real.cos (t * θ)) / θ ^ 2) •
          cross ω (cross ω (v t))) (0 : Vec3) 0 := by
      have := hcos.smul hcross2
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, sub_self, zero_div, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    have := (hv.add hterm1).add hterm2
    convert this using 1
    abel

theorem hasDerivAt_dot {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => dot (f x) (g x)) (dot f' (g t) + dot (f t) g') t := by
  unfold dot
  convert (((hasDerivAt_pi.1 hf 0).mul (hasDerivAt_pi.1 hg 0)).add
    ((hasDerivAt_pi.1 hf 1).mul (hasDerivAt_pi.1 hg 1))).add
    ((hasDerivAt_pi.1 hf 2).mul (hasDerivAt_pi.1 hg 2)) using 1
  ring

theorem hasDerivAt_cross {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => cross (f x) (g x))
      (cross f' (g t) + cross (f t) g') t := by
  have hf0 := hasDerivAt_pi.1 hf 0
  have hf1 := hasDerivAt_pi.1 hf 1
  have hf2 := hasDerivAt_pi.1 hf 2
  have hg0 := hasDerivAt_pi.1 hg 0
  have hg1 := hasDerivAt_pi.1 hg 1
  have hg2 := hasDerivAt_pi.1 hg 2
  refine hasDerivAt_pi.2 ?_
  intro i
  fin_cases i
  · change HasDerivAt (fun x => (cross (f x) (g x)) 0)
        ((cross f' (g t) + cross (f t) g') 0) t
    have h := (hf1.mul hg2).sub (hf2.mul hg1)
    have hfun : (fun x => (cross (f x) (g x)) 0) =
        fun x => f x 1 * g x 2 - f x 2 * g x 1 := by
      funext x
      simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hder : (cross f' (g t) + cross (f t) g') 0 =
        f' 1 * g t 2 + f t 1 * g' 2 - (f' 2 * g t 1 + f t 2 * g' 1) := by
      simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [hfun, hder]
    exact h
  · change HasDerivAt (fun x => (cross (f x) (g x)) 1)
        ((cross f' (g t) + cross (f t) g') 1) t
    have h := (hf2.mul hg0).sub (hf0.mul hg2)
    have hfun : (fun x => (cross (f x) (g x)) 1) =
        fun x => f x 2 * g x 0 - f x 0 * g x 2 := by
      funext x
      simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hder : (cross f' (g t) + cross (f t) g') 1 =
        f' 2 * g t 0 + f t 2 * g' 0 - (f' 0 * g t 2 + f t 0 * g' 2) := by
      simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [hfun, hder]
    exact h
  · change HasDerivAt (fun x => (cross (f x) (g x)) 2)
        ((cross f' (g t) + cross (f t) g') 2) t
    have h := (hf0.mul hg1).sub (hf1.mul hg0)
    have hfun : (fun x => (cross (f x) (g x)) 2) =
        fun x => f x 0 * g x 1 - f x 1 * g x 0 := by
      funext x
      simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hder : (cross f' (g t) + cross (f t) g') 2 =
        f' 0 * g t 1 + f t 0 * g' 1 - (f' 1 * g t 0 + f t 1 * g' 0) := by
      simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [hfun, hder]
    exact h

/-- The `C_{3h}` rotate by `i * 120°`. -/
def s2C3hRot (i : Fin 3) (v : Vec3) : Vec3 :=
  match i with
  | ⟨0, _⟩ =>
      ![(-(1 : ℝ) / 2) * v 0 + (-sq3 / 2) * v 1,
        (sq3 / 2) * v 0 + (-(1 : ℝ) / 2) * v 1, v 2]
  | ⟨1, _⟩ =>
      ![(-(1 : ℝ) / 2) * v 0 + (sq3 / 2) * v 1,
        (-sq3 / 2) * v 0 + (-(1 : ℝ) / 2) * v 1, v 2]
  | ⟨2, _⟩ => v

theorem hasDerivAt_s2C3hRot (i : Fin 3) {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => s2C3hRot i (f x)) (s2C3hRot i f') t := by
  refine hasDerivAt_pi.2 ?_
  intro j
  have hf0 := hasDerivAt_pi.1 hf 0
  have hf1 := hasDerivAt_pi.1 hf 1
  have hf2 := hasDerivAt_pi.1 hf 2
  fin_cases i
  · fin_cases j <;>
      simp [s2C3hRot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · exact (HasDerivAt.const_mul (-(1 : ℝ) / 2) hf0).add
        (HasDerivAt.const_mul (-sq3 / 2) hf1)
    · exact (HasDerivAt.const_mul (sq3 / 2) hf0).add
        (HasDerivAt.const_mul (-(1 : ℝ) / 2) hf1)
    · exact hf2
  · fin_cases j <;>
      simp [s2C3hRot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · exact (HasDerivAt.const_mul (-(1 : ℝ) / 2) hf0).add
        (HasDerivAt.const_mul (sq3 / 2) hf1)
    · exact (HasDerivAt.const_mul (-sq3 / 2) hf0).add
        (HasDerivAt.const_mul (-(1 : ℝ) / 2) hf1)
    · exact hf2
  · fin_cases j <;>
      simp [s2C3hRot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · exact hf0
    · exact hf1
    · exact hf2

/-- Reference `T₂` vertices as a function of the edge cosine. -/
def s2RefT2 (k : Fin 3) (ca : ℝ) : Vec3 :=
  match k with
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![ca, s2RefY ca, s2RefZ ca]
  | ⟨2, _⟩ => ![ca, s2RefY ca, -s2RefZ ca]

/-- Reference packing vertices: `C_{3h}` rotates of `s2RefT2`. -/
def s2RefVert (i k : Fin 3) (ca : ℝ) : Vec3 :=
  s2C3hRot i (s2RefT2 k ca)

theorem s2RefT2_saddle (k : Fin 3) :
    s2RefT2 k saddle2CosEdge = v_S2T2 k := by
  have hca : saddle2CosEdge = -saddle2Rho / 2 := by
    have := saddle2Rho_eq_neg_two_cosEdge
    linarith
  fin_cases k
  · simp [s2RefT2, v_S2T2]
  · ext i
    fin_cases i
    · simp [s2RefT2, v_S2T2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact hca
    · simp [s2RefT2, v_S2T2, s2RefY_saddle,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hca]
      ring
    · simp [s2RefT2, v_S2T2, s2RefZ_saddle,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · ext i
    fin_cases i
    · simp [s2RefT2, v_S2T2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact hca
    · simp [s2RefT2, v_S2T2, s2RefY_saddle,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hca]
      ring
    · simp [s2RefT2, v_S2T2, s2RefZ_saddle,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

def s2PackVert (i : Fin 3) : Fin 3 → Vec3 :=
  match i with
  | ⟨0, _⟩ => v_S2T0
  | ⟨1, _⟩ => v_S2T1
  | ⟨2, _⟩ => v_S2T2

theorem s2C3hRot_v_S2T2 (i k : Fin 3) :
    s2C3hRot i (v_S2T2 k) = s2PackVert i k := by
  fin_cases i <;> fin_cases k <;>
    simp [s2C3hRot, s2PackVert, v_S2T0, v_S2T1, v_S2T2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  all_goals
    try (ext j; fin_cases j <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons])
    repeat' (first | constructor | (ring_nf; try rw [sq3_sq]; try ring) | ring | rfl)

theorem s2RefVert_saddle (i k : Fin 3) :
    s2RefVert i k saddle2CosEdge = s2PackVert i k := by
  unfold s2RefVert
  rw [s2RefT2_saddle]
  exact s2C3hRot_v_S2T2 i k

theorem saddle2CosEdge_ne_one : saddle2CosEdge ≠ 1 :=
  ne_of_lt (lt_trans saddle2CosEdge_neg (by norm_num))

theorem hasDerivAt_s2RefZ_saddle :
    HasDerivAt s2RefZ (-(1 : ℝ) / (4 * saddle2Z)) saddle2CosEdge := by
  have hne : 1 - saddle2CosEdge ≠ 0 := fun h =>
    saddle2CosEdge_ne_one (by linarith [h])
  have harg : (1 - saddle2CosEdge) / 2 ≠ 0 := div_ne_zero hne (by norm_num)
  have hu : HasDerivAt (fun ca : ℝ => (1 - ca) / 2) (-(1 : ℝ) / 2)
      saddle2CosEdge := by
    have := ((hasDerivAt_const saddle2CosEdge (1 : ℝ)).sub
      (hasDerivAt_id' saddle2CosEdge)).div_const (2 : ℝ)
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have hsqrt := hu.sqrt harg
  have hder :
      -(1 : ℝ) / 2 / (2 * Real.sqrt ((1 - saddle2CosEdge) / 2)) =
        -(1 : ℝ) / (4 * saddle2Z) := by
    have hz : saddle2Z ≠ 0 := ne_of_gt saddle2Z_pos
    have hsqrt0 : Real.sqrt ((1 - saddle2CosEdge) / 2) = saddle2Z := by
      simpa [s2RefZ] using s2RefZ_saddle
    rw [hsqrt0]
    field_simp [hz]
    ring
  have hfun : s2RefZ = fun ca => Real.sqrt ((1 - ca) / 2) := rfl
  rw [hfun]
  rwa [hder] at hsqrt

theorem s2RefY_radicand_saddle_pos :
    0 < (1 + saddle2CosEdge - 2 * saddle2CosEdge ^ 2) / 2 := by
  have heq := s2RefY_sq_saddle
  have hne : saddle2CosEdge * sq3 ≠ 0 :=
    mul_ne_zero (ne_of_lt saddle2CosEdge_neg) (ne_of_gt sq3_pos)
  have : 0 < (saddle2CosEdge * sq3) ^ 2 := sq_pos_of_ne_zero hne
  linarith [heq]

theorem hasDerivAt_s2RefY_saddle :
    HasDerivAt s2RefY
      ((1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge))
      saddle2CosEdge := by
  have harg : (1 + saddle2CosEdge - 2 * saddle2CosEdge ^ 2) / 2 ≠ 0 :=
    ne_of_gt s2RefY_radicand_saddle_pos
  have hu : HasDerivAt (fun ca : ℝ => (1 + ca - 2 * ca ^ 2) / 2)
      ((1 - 4 * saddle2CosEdge) / 2) saddle2CosEdge := by
    have hpoly : HasDerivAt (fun ca : ℝ => 1 + ca - 2 * ca ^ 2)
        (1 - 4 * saddle2CosEdge) saddle2CosEdge := by
      have hid := hasDerivAt_id' saddle2CosEdge
      have hsq : HasDerivAt (fun ca : ℝ => ca ^ 2) (2 * saddle2CosEdge)
          saddle2CosEdge := by
        convert hid.mul hid
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

      have hconst := hasDerivAt_const saddle2CosEdge (1 : ℝ)
      convert (hconst.add hid).sub (HasDerivAt.const_mul (2 : ℝ) hsq) using 1
      ring
    have := hpoly.div_const (2 : ℝ)
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have hsqrt := hu.sqrt harg
  have hfun : s2RefY = fun ca => -Real.sqrt ((1 + ca - 2 * ca ^ 2) / 2) := rfl
  rw [hfun]
  have hsimp :
      -((1 - 4 * saddle2CosEdge) / 2 /
          (2 * Real.sqrt ((1 + saddle2CosEdge - 2 * saddle2CosEdge ^ 2) / 2))) =
        (1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge) := by
    have hsq : Real.sqrt ((1 + saddle2CosEdge - 2 * saddle2CosEdge ^ 2) / 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr s2RefY_radicand_saddle_pos)
    have hy : s2RefY saddle2CosEdge ≠ 0 := by
      unfold s2RefY
      exact neg_ne_zero.mpr hsq
    unfold s2RefY
    field_simp [hsq, hy]
    try ring
    try (ring_nf; field_simp; ring)
  convert hsqrt.neg using 1
  -- leftover association `- (a / b)` vs the `field_simp` form; close by `hsimp`
  exact hsimp.symm

/-- Derivative of the reference `T₂` vertices at the saddle. -/
theorem hasDerivAt_s2RefT2_saddle (k : Fin 3) :
    HasDerivAt (s2RefT2 k)
      (match k with
        | ⟨0, _⟩ => (0 : Vec3)
        | ⟨1, _⟩ => ![1, (1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge),
            -(1 : ℝ) / (4 * saddle2Z)]
        | ⟨2, _⟩ => ![1, (1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge),
            (1 : ℝ) / (4 * saddle2Z)])
      saddle2CosEdge := by
  fin_cases k
  · simp [s2RefT2]
    exact hasDerivAt_const saddle2CosEdge (fun i : Fin 3 => (![1, 0, 0] : Vec3) i)
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;> simp [s2RefT2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · exact hasDerivAt_id' saddle2CosEdge
    · exact hasDerivAt_s2RefY_saddle
    · exact hasDerivAt_s2RefZ_saddle
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;> simp [s2RefT2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · exact hasDerivAt_id' saddle2CosEdge
    · exact hasDerivAt_s2RefY_saddle
    · convert hasDerivAt_s2RefZ_saddle.neg using 1
      ring

theorem hasDerivAt_s2RefVert_saddle (i k : Fin 3) :
    HasDerivAt (s2RefVert i k)
      (s2C3hRot i
        (match k with
          | ⟨0, _⟩ => (0 : Vec3)
          | ⟨1, _⟩ => ![1, (1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge),
              -(1 : ℝ) / (4 * saddle2Z)]
          | ⟨2, _⟩ => ![1, (1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge),
              (1 : ℝ) / (4 * saddle2Z)]))
      saddle2CosEdge :=
  hasDerivAt_s2C3hRot i (hasDerivAt_s2RefT2_saddle k)

/-- Raw vertex-in-edge contact along `exp(t [ω i]_×)` and the reference family
    at size `saddle2CosEdge + t * dca`. Contact `k` is the apex of triangle
    `k + 2` on the vertical edge of triangle `k`. -/
def s2ContactPath (k : Fin 3) (ω : Fin 3 → Vec3) (dca : ℝ) (t : ℝ) : ℝ :=
  let ca := saddle2CosEdge + t * dca
  dot (rotVec (ω (k + 2)) t (s2RefVert (k + 2) 0 ca))
    (cross (rotVec (ω k) t (s2RefVert k 1 ca))
      (rotVec (ω k) t (s2RefVert k 2 ca)))

theorem s2ContactPath_zero (k : Fin 3) (ω : Fin 3 → Vec3) (dca : ℝ) :
    s2ContactPath k ω dca 0 = 0 := by
  unfold s2ContactPath
  simp only [zero_mul, add_zero, rotVec_zero_time, s2RefVert_saddle]
  -- g at the packing is the vertical-edge normal dotted with the next apex,
  -- already proved to vanish.
  fin_cases k
  · -- T2 apex on T0 vertical edge
    change dot (v_S2T2 0) (cross (v_S2T0 1) (v_S2T0 2)) = 0
    have h := S2T0_verticalNormal
    have : cross (v_S2T0 1) (v_S2T0 2) = S2T0.edgeNormal 0 := by
      simp [S2T0, SphericalTriangle.edgeNormal]
    rw [this, h]
    unfold v_S2T2 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · -- T0 apex on T1 vertical edge
    change dot (v_S2T0 0) (cross (v_S2T1 1) (v_S2T1 2)) = 0
    have h := S2T1_verticalNormal
    have : cross (v_S2T1 1) (v_S2T1 2) = S2T1.edgeNormal 0 := by
      simp [S2T1, SphericalTriangle.edgeNormal]
    rw [this, h]
    unfold v_S2T0 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring_nf
    try rw [sq3_sq]
    try ring
  · change dot (v_S2T1 0) (cross (v_S2T2 1) (v_S2T2 2)) = 0
    have h := S2T2_verticalNormal
    have : cross (v_S2T2 1) (v_S2T2 2) = S2T2.edgeNormal 0 := by
      simp [S2T2, SphericalTriangle.edgeNormal]
    rw [this, h]
    unfold v_S2T1 dot
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring_nf
    try rw [sq3_sq]
    try ring

/-- Derivative of the reference `T₂` vertices, packaged for the comparison lemma. -/
def s2RefT2Deriv : Fin 3 → Vec3
  | ⟨0, _⟩ => (0 : Vec3)
  | ⟨1, _⟩ => ![1, (1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge),
      -(1 : ℝ) / (4 * saddle2Z)]
  | ⟨2, _⟩ => ![1, (1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge),
      (1 : ℝ) / (4 * saddle2Z)]

theorem s2C3hRot_zero (i : Fin 3) : s2C3hRot i 0 = 0 := by
  fin_cases i <;> simp [s2C3hRot]

theorem hasDerivAt_s2Ca (dca : ℝ) :
    HasDerivAt (fun t : ℝ => saddle2CosEdge + t * dca) dca 0 := by
  convert (hasDerivAt_const (0 : ℝ) saddle2CosEdge).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const dca)
  <;> (try simp only [one_mul, mul_one, Pi.add_apply]; try ring; try rfl)

theorem hasDerivAt_s2RefVert_along (i k : Fin 3) (dca : ℝ) :
    HasDerivAt (fun t => s2RefVert i k (saddle2CosEdge + t * dca))
      (dca • s2C3hRot i (s2RefT2Deriv k)) 0 := by
  have h := HasDerivAt.scomp_of_eq (0 : ℝ) (hasDerivAt_s2RefVert_saddle i k)
    (hasDerivAt_s2Ca dca) (by ring)
  have hfun : (s2RefVert i k ∘ fun t => saddle2CosEdge + t * dca) =
      fun t => s2RefVert i k (saddle2CosEdge + t * dca) := rfl
  rw [← hfun]
  convert h using 1
  try simp only [s2RefT2Deriv]

/-- First variation of the raw contact at the packing:
    `δg = A' · (N × S) + A · (N' × S + N × S')` with
    `δv = ω × v + (∂v_ref/∂ca) dca`. -/
def s2GeomDeriv (k : Fin 3) (ω : Fin 3 → Vec3) (dca : ℝ) : ℝ :=
  let A := s2PackVert (k + 2) 0
  let N := s2PackVert k 1
  let S := s2PackVert k 2
  let A' := cross (ω (k + 2)) A + dca • s2C3hRot (k + 2) (s2RefT2Deriv 0)
  let N' := cross (ω k) N + dca • s2C3hRot k (s2RefT2Deriv 1)
  let S' := cross (ω k) S + dca • s2C3hRot k (s2RefT2Deriv 2)
  dot A' (cross N S) + dot A (cross N' S + cross N S')

theorem s2GeomDeriv_hasDerivAt (k : Fin 3) (ω : Fin 3 → Vec3) (dca : ℝ) :
    HasDerivAt (s2ContactPath k ω dca) (s2GeomDeriv k ω dca) 0 := by
  have hAref := hasDerivAt_s2RefVert_along (k + 2) 0 dca
  have hNref := hasDerivAt_s2RefVert_along k 1 dca
  have hSref := hasDerivAt_s2RefVert_along k 2 dca
  have hA := hasDerivAt_rotVec_comp (ω (k + 2)) hAref
  have hN := hasDerivAt_rotVec_comp (ω k) hNref
  have hS := hasDerivAt_rotVec_comp (ω k) hSref
  have hg := hasDerivAt_dot hA (hasDerivAt_cross hN hS)
  have hpath : s2ContactPath k ω dca =
      fun t =>
        dot (rotVec (ω (k + 2)) t (s2RefVert (k + 2) 0 (saddle2CosEdge + t * dca)))
          (cross (rotVec (ω k) t (s2RefVert k 1 (saddle2CosEdge + t * dca)))
            (rotVec (ω k) t (s2RefVert k 2 (saddle2CosEdge + t * dca)))) := rfl
  rw [hpath]
  convert hg using 1
  unfold s2GeomDeriv
  simp [rotVec_zero_time, s2RefVert_saddle, s2RefT2Deriv, s2C3hRot_zero]

/-- The raw reference-family contact is the same cyclic scalar for every `k`. -/
theorem s2RefContact_eq (k : Fin 3) (ca : ℝ) :
    dot (s2RefVert (k + 2) 0 ca)
      (cross (s2RefVert k 1 ca) (s2RefVert k 2 ca)) =
      (s2RefY ca - ca * sq3) * s2RefZ ca := by
  fin_cases k
  · change dot (s2RefVert (0 + 2) 0 ca)
        (cross (s2RefVert 0 1 ca) (s2RefVert 0 2 ca)) =
      (s2RefY ca - ca * sq3) * s2RefZ ca
    simp [s2RefVert, s2RefT2, s2C3hRot, cross, dot,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  · change dot (s2RefVert (1 + 2) 0 ca)
        (cross (s2RefVert 1 1 ca) (s2RefVert 1 2 ca)) =
      (s2RefY ca - ca * sq3) * s2RefZ ca
    simp [s2RefVert, s2RefT2, s2C3hRot, cross, dot,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring_nf
    rw [sq3_sq]
    ring
  · change dot (s2RefVert (2 + 2) 0 ca)
        (cross (s2RefVert 2 1 ca) (s2RefVert 2 2 ca)) =
      (s2RefY ca - ca * sq3) * s2RefZ ca
    simp [s2RefVert, s2RefT2, s2C3hRot, cross, dot,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring_nf
    try rw [sq3_sq]
    try ring

theorem hasDerivAt_s2RefContact (k : Fin 3) :
    HasDerivAt (fun ca =>
        dot (s2RefVert (k + 2) 0 ca)
          (cross (s2RefVert k 1 ca) (s2RefVert k 2 ca)))
      s2Contact_dca saddle2CosEdge := by
  have hfun :
      (fun ca =>
        dot (s2RefVert (k + 2) 0 ca)
          (cross (s2RefVert k 1 ca) (s2RefVert k 2 ca))) =
        fun ca => (s2RefY ca - ca * sq3) * s2RefZ ca :=
    funext (s2RefContact_eq k)
  rw [hfun]
  have hy := hasDerivAt_s2RefY_saddle
  have hz := hasDerivAt_s2RefZ_saddle
  have hid := hasDerivAt_id' saddle2CosEdge
  have hlin : HasDerivAt (fun ca => s2RefY ca - ca * sq3)
      ((1 - 4 * saddle2CosEdge) / (4 * s2RefY saddle2CosEdge) - sq3)
      saddle2CosEdge := by
    convert hy.sub (hid.mul_const sq3) using 1
    ring
  have hprod := hlin.mul hz
  have hyz : s2RefY saddle2CosEdge - saddle2CosEdge * sq3 = 0 := by
    rw [s2RefY_saddle]
    ring
  convert hprod using 1
  rw [hyz, s2RefZ_saddle, zero_mul, add_zero]
  exact s2Contact_dca_eq_refDeriv.symm

theorem s2PackVert_verticalNormal (k : Fin 3) :
    cross (s2PackVert k 1) (s2PackVert k 2) =
      match k with
      | ⟨0, _⟩ => ![0, 2 * saddle2Rho * saddle2Z, 0]
      | ⟨1, _⟩ => ![ -saddle2Rho * saddle2Z * sq3, -saddle2Rho * saddle2Z, 0]
      | ⟨2, _⟩ => ![saddle2Rho * saddle2Z * sq3, -saddle2Rho * saddle2Z, 0] := by
  fin_cases k
  · simp [s2PackVert]
    simpa [S2T0, SphericalTriangle.edgeNormal] using S2T0_verticalNormal
  · simp [s2PackVert]
    simpa [S2T1, SphericalTriangle.edgeNormal] using S2T1_verticalNormal
  · simp [s2PackVert]
    simpa [S2T2, SphericalTriangle.edgeNormal] using S2T2_verticalNormal

/-- The so(3) variation of a contact apex against the vertical-edge normal is
    `2 ρ z ω_z`. -/
theorem s2_omega_dot_normal (k : Fin 3) (ω : Vec3) :
    dot (cross ω (s2PackVert (k + 2) 0))
      (cross (s2PackVert k 1) (s2PackVert k 2)) =
      2 * saddle2Rho * saddle2Z * ω 2 := by
  rw [s2PackVert_verticalNormal]
  fin_cases k <;>
    simp [s2PackVert, cross, dot, v_S2T0, v_S2T1, v_S2T2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  <;> ring_nf
  <;> try rw [sq3_sq]
  <;> ring

theorem cross_add_left (a b c : Vec3) :
    cross (a + b) c = cross a c + cross b c := by
  ext i
  fin_cases i <;>
    simp [cross, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  <;> ring

theorem cross_add_right (a b c : Vec3) :
    cross a (b + c) = cross a b + cross a c := by
  ext i
  fin_cases i <;>
    simp [cross, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  <;> ring

theorem cross_smul_left (r : ℝ) (a b : Vec3) :
    cross (r • a) b = r • cross a b := by
  ext i
  fin_cases i <;>
    simp [cross, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  <;> ring

theorem cross_smul_right (r : ℝ) (a b : Vec3) :
    cross a (r • b) = r • cross a b := by
  ext i
  fin_cases i <;>
    simp [cross, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  <;> ring

theorem dot_add_left (a b c : Vec3) : dot (a + b) c = dot a c + dot b c := by
  unfold dot
  simp [Pi.add_apply]
  ring

theorem dot_smul_right (r : ℝ) (a b : Vec3) : dot a (r • b) = r * dot a b := by
  unfold dot
  simp [Pi.smul_apply, smul_eq_mul]
  ring

theorem dot_zero_left (v : Vec3) : dot 0 v = 0 := by
  unfold dot
  simp

theorem cross_same_axis_deriv (ω N S : Vec3) :
    cross (cross ω N) S + cross N (cross ω S) = cross ω (cross N S) := by
  ext i
  fin_cases i <;>
    simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  <;> ring

theorem dot_cross_cycle (a b c : Vec3) :
    dot a (cross b c) = - dot (cross b a) c := by
  unfold dot
  simp [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- The `ca`-partial of the raw contact at the packing is `s2Contact_dca`. -/
theorem s2_dca_variation (k : Fin 3) :
    dot (s2PackVert (k + 2) 0)
      (cross (s2C3hRot k (s2RefT2Deriv 1)) (s2PackVert k 2) +
        cross (s2PackVert k 1) (s2C3hRot k (s2RefT2Deriv 2))) =
      s2Contact_dca := by
  have hA := hasDerivAt_s2RefVert_saddle (k + 2) 0
  have hN := hasDerivAt_s2RefVert_saddle k 1
  have hS := hasDerivAt_s2RefVert_saddle k 2
  have hg := hasDerivAt_dot hA (hasDerivAt_cross hN hS)
  have huniq := HasDerivAt.unique hg (hasDerivAt_s2RefContact k)
  -- `huniq` identifies the expanded first variation with `s2Contact_dca`.
  simp [s2RefVert_saddle, s2C3hRot_zero, dot_zero_left, zero_add, s2RefT2Deriv] at huniq
  simp [s2RefT2Deriv]
  exact huniq

/-- The geometric first variation equals the closed-form linearization. -/
theorem s2GeomDeriv_eq_linContact (k : Fin 3) (ω : Fin 3 → Vec3) (dca : ℝ) :
    s2GeomDeriv k ω dca = s2LinContact k ω dca := by
  -- Unfold `let`s and drop the zero apex-reference derivative.
  dsimp only [s2GeomDeriv, s2LinContact]
  have hapex : s2C3hRot (k + 2) (s2RefT2Deriv 0) = 0 := by
    simp [s2RefT2Deriv, s2C3hRot_zero]
  simp only [hapex, smul_zero, add_zero]
  rw [cross_add_left, cross_add_right, cross_smul_left, cross_smul_right]
  have hgroup :
      cross (cross (ω k) (s2PackVert k 1)) (s2PackVert k 2) +
          dca • cross (s2C3hRot k (s2RefT2Deriv 1)) (s2PackVert k 2) +
        (cross (s2PackVert k 1) (cross (ω k) (s2PackVert k 2)) +
          dca • cross (s2PackVert k 1) (s2C3hRot k (s2RefT2Deriv 2))) =
      (cross (cross (ω k) (s2PackVert k 1)) (s2PackVert k 2) +
        cross (s2PackVert k 1) (cross (ω k) (s2PackVert k 2))) +
      dca • (cross (s2C3hRot k (s2RefT2Deriv 1)) (s2PackVert k 2) +
        cross (s2PackVert k 1) (s2C3hRot k (s2RefT2Deriv 2))) := by
    simp [smul_add]
    abel
  rw [hgroup, cross_same_axis_deriv, dot_add_right, dot_smul_right]
  rw [s2_omega_dot_normal]
  rw [dot_cross_cycle (s2PackVert (k + 2) 0) (ω k)
      (cross (s2PackVert k 1) (s2PackVert k 2))]
  rw [s2_omega_dot_normal, s2_dca_variation]
  ring

/-- The closed form `s2LinContact` is the derivative of the raw contact path
    `s2ContactPath` (Rodrigues action `exp(t [ω i]_×)` together with the
    smooth reference family) at the packing. -/
theorem saddle2_linContact_hasDerivAt (k : Fin 3) (ω : Fin 3 → Vec3) (dca : ℝ) :
    HasDerivAt (s2ContactPath k ω dca) (s2LinContact k ω dca) 0 := by
  have h := s2GeomDeriv_hasDerivAt k ω dca
  rw [s2GeomDeriv_eq_linContact] at h
  exact h


/-! ### Saddle 1, (a) — packing-level contact Farkas certificate

The five active contacts at the `C_s` mountain-pass packing are the
incidences recorded in `results/n3_best.json` (`n3_saddle1_mountain_pass`).
Feasibility is `g = v · (u × w) ≤ 0`, matching the half-space inequalities
in `disjoint_S1T0_S1T1`, `disjoint_S1T0_S1T2`, and `disjoint_S1T1_S1T2`:

* `NP`: North Pole `T₁.v₀` on the shared polar edge of `T₀`
  (`T₀.edgeNormal 1`);
* `south`: southern vertex `T₁.v₁` on the same shared edge;
* `apex`: `T₂` apex on `T₀`'s western meridian (`T₀.edgeNormal 2`);
* `eastV`: `T₁` east vertex on `T₂`'s vertical edge (`T₂.edgeNormal 0`);
* `northE`: `T₂` north vertex on `T₁`'s eastern meridian (`T₁.edgeNormal 1`).

A tangent is a triple of space-frame angular velocities `ω : Fin 3 → Vec3`
together with `dca`. The closed-form linearizations `s1LinContact` are the
first variations of these five contacts at the packing, in
`(so(3)³)* ⊕ ℝ d(ca)`, with exact arithmetic in `ℚ(c, s, sa, z)` reduced
modulo `saddle1Quartic`. The `ca`-partials of `NP`, `south`, and `apex`
vanish (those contacts are identities of the smooth reference family);
only `eastV` and `northE` have a nonzero `dca` component. The Farkas
multipliers are the exact positive rationals `s1Lam0`, …, `s1Lam4` in that
field, and `saddle1_farkas_identity` is `∑ λ ∇g = (0, -1)` (in fact the
`so(3)³` component is exactly zero, not merely diagonal). Consequently
`saddle1_farkas_no_first_order_increase`: any tangent that keeps all five
linearized contacts feasible satisfies `dca ≥ 0`. -/

/-- Common positive denominator of `s1Lam0`, `s1Lam1`, `s1Lam2`, reduced modulo
    the quartic: `-28 c³ + 42 c² - 5`. -/
def s1FarkasDen (c : ℝ) : ℝ := -28 * c ^ 3 + 42 * c ^ 2 - 5

/-- Numerator of the two nonzero `ca`-partials, reduced modulo the quartic:
    `16 c³ - 10 c² - 10 c + 3`. -/
def s1DcaNum (c : ℝ) : ℝ := 16 * c ^ 3 - 10 * c ^ 2 - 10 * c + 3

theorem saddle1Quartic_neg_47_100 :
    saddle1Quartic (-47 / 100) < 0 := by
  unfold saddle1Quartic
  norm_num

/-- Every Saddle 1 root is strictly less than `-47/100`. -/
theorem saddle1_root_lt_neg_47_100 {c : ℝ} (h : Saddle1Hyp c) :
    c < (-47 / 100 : ℝ) := by
  have hc : c ≤ (-1 / 4 : ℝ) := le_of_lt (saddle1_root_lt_neg_quarter h)
  have hr : (-47 / 100 : ℝ) ≤ (-1 / 4 : ℝ) := by norm_num
  by_contra hnot
  have hge : (-47 / 100 : ℝ) ≤ c := le_of_not_gt hnot
  have hQ : saddle1Quartic c ≤ saddle1Quartic (-47 / 100) := by
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact le_of_lt (saddle1Quartic_strictAnti_neg_quarter hr hc hlt)
    · rw [heq]
  linarith [h.root, saddle1Quartic_neg_47_100]

theorem s1FarkasDen_at_neg_47_100 :
    0 < s1FarkasDen (-47 / 100) := by
  unfold s1FarkasDen
  norm_num

/-- `s1FarkasDen` is strictly decreasing on `(-1/2, 0)`, and positive at
    every Saddle 1 root because the root lies left of `-47/100`. -/
theorem s1FarkasDen_pos {c : ℝ} (h : Saddle1Hyp c) :
    0 < s1FarkasDen c := by
  have hr : c < (-47 / 100 : ℝ) := saddle1_root_lt_neg_47_100 h
  have hDr : 0 < s1FarkasDen (-47 / 100) := s1FarkasDen_at_neg_47_100
  let r : ℝ := -47 / 100
  have hdiff :
      s1FarkasDen c - s1FarkasDen r =
        (c - r) * (-28 * (c ^ 2 + c * r + r ^ 2) + 42 * (c + r)) := by
    unfold s1FarkasDen
    ring
  have hS :
      -28 * (c ^ 2 + c * r + r ^ 2) + 42 * (c + r) < 0 := by
    have hs : 0 < c ^ 2 + c * r + r ^ 2 := by
      have : c ^ 2 + c * r + r ^ 2 = (c + r / 2) ^ 2 + (3 / 4) * r ^ 2 := by
        ring
      rw [this]
      have : 0 < r ^ 2 := by unfold r; norm_num
      nlinarith [sq_nonneg (c + r / 2)]
    have hsum : c + r < 0 := by
      unfold r
      linarith [h.lt_zero]
    nlinarith
  have : 0 < s1FarkasDen c - s1FarkasDen r := by
    rw [hdiff]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hr) hS
  have hDr' : 0 < s1FarkasDen r := by
    unfold r
    exact hDr
  linarith [hDr']

theorem s1FarkasDen_ne {c : ℝ} (h : Saddle1Hyp c) : s1FarkasDen c ≠ 0 :=
  ne_of_gt (s1FarkasDen_pos h)

/-- `s1DcaNum` is positive on `(-1/2, -1/4)`, hence at every Saddle 1 root. -/
theorem s1DcaNum_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < s1DcaNum c := by
  have hlo : (-1 / 2 : ℝ) < c := h.gt_neg_half
  have hhi : c < (-1 / 4 : ℝ) := saddle1_root_lt_neg_quarter h
  have hc3 : -2 < 16 * c ^ 3 := by
    have : -1 / 8 < c ^ 3 := by
      have hfac : c ^ 3 + 1 / 8 =
          (c + 1 / 2) * (c ^ 2 - c / 2 + 1 / 4) := by ring
      have hquad : 0 < c ^ 2 - c / 2 + 1 / 4 := by
        have : c ^ 2 - c / 2 + 1 / 4 = (c - 1 / 4) ^ 2 + 3 / 16 := by ring
        rw [this]; nlinarith
      have : 0 < c ^ 3 + 1 / 8 := by
        rw [hfac]
        exact mul_pos (by linarith [hlo]) hquad
      linarith
    linarith
  have hc2 : (-5 / 2 : ℝ) < -10 * c ^ 2 := by
    have : c ^ 2 < (1 / 4 : ℝ) := s1_c_sq_lt_quarter h
    nlinarith
  have hc1 : (5 / 2 : ℝ) < -10 * c := by linarith [hhi]
  unfold s1DcaNum
  linarith

theorem s1DcaNum_ne {c : ℝ} (h : Saddle1Hyp c) : s1DcaNum c ≠ 0 :=
  ne_of_gt (s1DcaNum_pos h)

theorem s1SA_sq_c {c : ℝ} (h : Saddle1Hyp c) :
    saddle1SA c ^ 2 = (1 - 2 * c) / (1 - c) ^ 2 := by
  have hsa := s1SA_sq h
  rw [hsa, s1CA_eq]
  have hden : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  field_simp [hden]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1Z_sq_c {c : ℝ} (h : Saddle1Hyp c) :
    saddle1Z c ^ 2 = (1 - 2 * c) / (2 * (1 - c)) := by
  have hz := s1Z_sq h
  rw [hz, s1CA_eq]
  have hden : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  field_simp [hden]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1_one_sub_two_c_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < 1 - 2 * c := by
  linarith [h.lt_zero]

/-- The algebraic relation `(1 - c) (2 c² - 1)² = 2 c²` at a quartic root. -/
theorem s1_two_c_sq_identity {c : ℝ} (h : Saddle1Hyp c) :
    (1 - c) * (2 * c ^ 2 - 1) ^ 2 = 2 * c ^ 2 := by
  have hpoly :
      (1 - c) * (2 * c ^ 2 - 1) ^ 2 - 2 * c ^ 2 =
        -(c + 1) * saddle1Quartic c := by
    unfold saddle1Quartic
    ring
  have : (1 - c) * (2 * c ^ 2 - 1) ^ 2 - 2 * c ^ 2 = 0 := by
    rw [hpoly, h.root]
    ring
  linarith

/-- `saddle1SA c * (c - 1) * (2 c² - 1) = -2 c * saddle1Z c` at a root. -/
theorem s1_sa_z_edge {c : ℝ} (h : Saddle1Hyp c) :
    saddle1SA c * (c - 1) * (2 * c ^ 2 - 1) =
      -2 * c * saddle1Z c := by
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hid := s1_two_c_sq_identity h
  have hLpos :
      0 < saddle1SA c * (c - 1) * (2 * c ^ 2 - 1) := by
    have hprod : 0 < (c - 1) * (2 * c ^ 2 - 1) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr (s1_c_lt_one h))
        (s1_two_c_sq_sub_one_neg h)
    have : saddle1SA c * (c - 1) * (2 * c ^ 2 - 1) =
        saddle1SA c * ((c - 1) * (2 * c ^ 2 - 1)) := by ring
    rw [this]
    exact mul_pos (s1SA_pos h) hprod
  have hRpos : 0 < -2 * c * saddle1Z c := by
    have : 0 < -2 * c := by linarith [h.lt_zero]
    exact mul_pos this (s1Z_pos h)
  have hsq :
      (saddle1SA c * (c - 1) * (2 * c ^ 2 - 1)) ^ 2 =
        (-2 * c * saddle1Z c) ^ 2 := by
    have h1 :
        (saddle1SA c * (c - 1) * (2 * c ^ 2 - 1)) ^ 2 =
          (1 - 2 * c) * (2 * c ^ 2 - 1) ^ 2 := by
      rw [mul_pow, mul_pow, s1SA_sq_c h]
      have : (c - 1) ^ 2 = (1 - c) ^ 2 := by ring
      rw [this]
      field_simp [hden1]
      try ring
      try (ring_nf; field_simp; ring)
    have h2s :
        (-2 * c * saddle1Z c) ^ 2 =
          (1 - 2 * c) * (2 * c ^ 2 - 1) ^ 2 := by
      have hexp : (-2 * c * saddle1Z c) ^ 2 =
          4 * c ^ 2 * saddle1Z c ^ 2 := by ring
      rw [hexp, s1Z_sq_c h]
      have hL : 4 * c ^ 2 * ((1 - 2 * c) / (2 * (1 - c))) =
          2 * c ^ 2 * (1 - 2 * c) / (1 - c) := by
        field_simp [hden1, h2]
        try ring
        try (ring_nf; field_simp; ring)
      have hR : (1 - 2 * c) * (2 * c ^ 2 - 1) ^ 2 =
          2 * c ^ 2 * (1 - 2 * c) / (1 - c) := by
        have hmul : 2 * c ^ 2 * (1 - 2 * c) =
            (1 - 2 * c) * ((1 - c) * (2 * c ^ 2 - 1) ^ 2) := by
          rw [hid]
          ring
        field_simp [hden1]
        linarith [hmul]
      rw [hL, hR]
    rw [h1, h2s]
  exact (sq_eq_sq₀ (le_of_lt hLpos) (le_of_lt hRpos)).mp hsq

/-- Reduced form of the `dca` identity, modulo the quartic. -/
theorem s1_dca_poly_identity {c : ℝ} (h : Saddle1Hyp c) :
    (1 - c) * s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2 =
      2 * c ^ 2 * s1DcaNum c * (1 - 2 * c) := by
  have hpoly :
      (1 - c) * s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2 -
        2 * c ^ 2 * s1DcaNum c * (1 - 2 * c) =
          saddle1Quartic c *
            (28 * c ^ 4 - 14 * c ^ 3 - 26 * c ^ 2 + 5 * c + 5) := by
    unfold s1FarkasDen s1DcaNum saddle1Quartic
    ring
  have : (1 - c) * s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2 -
      2 * c ^ 2 * s1DcaNum c * (1 - 2 * c) = 0 := by
    rw [hpoly, h.root]
    ring
  linarith

def s1Lam0 (c : ℝ) : ℝ :=
  8 * c ^ 4 * saddle1S c / s1FarkasDen c

def s1Lam1 (c : ℝ) : ℝ :=
  8 * c ^ 3 * saddle1S c * (c - 1) / s1FarkasDen c

def s1Lam2 (c : ℝ) : ℝ :=
  saddle1SA c * s1Lam1 c

/-- Denominator of `s1Lam3`: `sa z (c-1)² (2 c² - 1) - c²`, strictly negative
    at a Saddle 1 root. -/
def s1EastDen (c : ℝ) : ℝ :=
  saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1) - c ^ 2

def s1Lam3 (c : ℝ) : ℝ :=
  saddle1Z c * s1Lam1 c * saddle1SA c * (c - 1) ^ 2 * (2 * c ^ 2 - 1) /
    s1EastDen c

def s1Lam4 (c : ℝ) : ℝ :=
  2 * saddle1Z c * (s1Lam1 c - s1Lam3 c)

theorem s1Lam0_mul_csub1 (c : ℝ) :
    s1Lam0 c * (c - 1) = s1Lam1 c * c := by
  unfold s1Lam0 s1Lam1
  ring

theorem s1EastDen_neg {c : ℝ} (h : Saddle1Hyp c) : s1EastDen c < 0 := by
  unfold s1EastDen
  have hA :
      saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1) < 0 := by
    have hsq : 0 < (c - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt (s1_c_lt_one h)))
    have : 0 < saddle1SA c * saddle1Z c * (c - 1) ^ 2 :=
      mul_pos (mul_pos (s1SA_pos h) (s1Z_pos h)) hsq
    exact mul_neg_of_pos_of_neg this (s1_two_c_sq_sub_one_neg h)
  have : 0 < c ^ 2 := sq_pos_of_ne_zero (s1_c_ne_zero h)
  linarith

theorem s1EastDen_ne {c : ℝ} (h : Saddle1Hyp c) : s1EastDen c ≠ 0 :=
  ne_of_lt (s1EastDen_neg h)

theorem s1_c_pow_four_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < c ^ 4 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero (s1_c_ne_zero h)
  have : c ^ 4 = (c ^ 2) ^ 2 := by ring
  rw [this]
  exact sq_pos_of_pos hc2

theorem s1Lam0_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < s1Lam0 c := by
  unfold s1Lam0
  exact div_pos
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) (s1_c_pow_four_pos h))
      (s1S_pos h))
    (s1FarkasDen_pos h)

theorem s1Lam1_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < s1Lam1 c := by
  unfold s1Lam1
  have hc3 : c ^ 3 < 0 := by
    have : c ^ 3 = c * c ^ 2 := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos h.lt_zero (sq_pos_of_ne_zero (s1_c_ne_zero h))
  have hcm1 : c - 1 < 0 := sub_neg.mpr (s1_c_lt_one h)
  have hprod : 0 < c ^ 3 * (c - 1) := mul_pos_of_neg_of_neg hc3 hcm1
  have hnum : 0 < 8 * c ^ 3 * saddle1S c * (c - 1) := by
    have : 8 * c ^ 3 * saddle1S c * (c - 1) =
        8 * (c ^ 3 * (c - 1)) * saddle1S c := by ring
    rw [this]
    exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hprod) (s1S_pos h)
  exact div_pos hnum (s1FarkasDen_pos h)

theorem s1Lam2_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < s1Lam2 c := by
  unfold s1Lam2
  exact mul_pos (s1SA_pos h) (s1Lam1_pos h)

/-- The ratio `s1Lam3 / s1Lam1` equals `A / (A - c²)` with `A < 0`. -/
theorem s1Lam3_div_Lam1 {c : ℝ} (h : Saddle1Hyp c) :
    s1Lam3 c / s1Lam1 c =
      (saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1)) /
        s1EastDen c := by
  have hLam : s1Lam1 c ≠ 0 := ne_of_gt (s1Lam1_pos h)
  have hE : s1EastDen c ≠ 0 := s1EastDen_ne h
  unfold s1Lam3
  field_simp [hLam, hE]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1_eastNum_neg {c : ℝ} (h : Saddle1Hyp c) :
    saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1) < 0 := by
  have hsq : 0 < (c - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt (s1_c_lt_one h)))
  have : 0 < saddle1SA c * saddle1Z c * (c - 1) ^ 2 :=
    mul_pos (mul_pos (s1SA_pos h) (s1Z_pos h)) hsq
  exact mul_neg_of_pos_of_neg this (s1_two_c_sq_sub_one_neg h)

theorem s1Lam3_eq_Lam1_mul {c : ℝ} (h : Saddle1Hyp c) :
    s1Lam3 c =
      ((saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1)) /
        s1EastDen c) * s1Lam1 c := by
  exact (div_eq_iff (ne_of_gt (s1Lam1_pos h))).mp (s1Lam3_div_Lam1 h)

theorem s1Lam3_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < s1Lam3 c := by
  have hratio : 0 <
      (saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1)) /
        s1EastDen c :=
    div_pos_of_neg_of_neg (s1_eastNum_neg h) (s1EastDen_neg h)
  rw [s1Lam3_eq_Lam1_mul h]
  exact mul_pos hratio (s1Lam1_pos h)

theorem s1_Lam3_ratio_lt_one {c : ℝ} (h : Saddle1Hyp c) :
    (saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1)) /
      s1EastDen c < 1 := by
  have hE : s1EastDen c ≠ 0 := s1EastDen_ne h
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero (s1_c_ne_zero h)
  have hdiff :
      (saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1)) /
          s1EastDen c - 1 =
        c ^ 2 / s1EastDen c := by
    have hsub :
        (saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1)) /
            s1EastDen c - 1 =
          (saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1) -
            s1EastDen c) / s1EastDen c := by
      field_simp [hE]
      try ring
      try (ring_nf; field_simp; ring)
    have : saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1) -
        s1EastDen c = c ^ 2 := by
      unfold s1EastDen
      ring
    rw [hsub, this]
  have : (saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1)) /
      s1EastDen c - 1 < 0 := by
    rw [hdiff]
    exact div_neg_of_pos_of_neg hc2 (s1EastDen_neg h)
  linarith

theorem s1Lam3_lt_Lam1 {c : ℝ} (h : Saddle1Hyp c) : s1Lam3 c < s1Lam1 c := by
  have hratio := s1_Lam3_ratio_lt_one h
  have hpos := s1Lam1_pos h
  have : ((saddle1SA c * saddle1Z c * (c - 1) ^ 2 * (2 * c ^ 2 - 1)) /
        s1EastDen c) * s1Lam1 c < 1 * s1Lam1 c :=
    mul_lt_mul_of_pos_right hratio hpos
  rw [s1Lam3_eq_Lam1_mul h]
  convert this
  <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)


theorem s1Lam4_pos {c : ℝ} (h : Saddle1Hyp c) : 0 < s1Lam4 c := by
  unfold s1Lam4
  have : 0 < s1Lam1 c - s1Lam3 c := sub_pos.mpr (s1Lam3_lt_Lam1 h)
  exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (s1Z_pos h)) this

/-- Farkas multipliers for the five Saddle 1 contacts, indexed in the
    order `NP`, `south`, `apex`, `eastV`, `northE`. -/
def s1FarkasMul (c : ℝ) (k : Fin 5) : ℝ :=
  if k = 0 then s1Lam0 c
  else if k = 1 then s1Lam1 c
  else if k = 2 then s1Lam2 c
  else if k = 3 then s1Lam3 c
  else s1Lam4 c

theorem s1FarkasMul_pos {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5) :
    0 < s1FarkasMul c k := by
  unfold s1FarkasMul
  split_ifs with h0 h1 h2 h3
  · exact s1Lam0_pos h
  · exact s1Lam1_pos h
  · exact s1Lam2_pos h
  · exact s1Lam3_pos h
  · exact s1Lam4_pos h

/-- Closed-form `so(3)` / `dca` coefficients of the `eastV` contact. -/
def s1East_ω1x (c : ℝ) : ℝ :=
  -2 * c ^ 3 * saddle1Z c / ((c - 1) ^ 2 * (2 * c ^ 2 - 1))

def s1East_ω1y (c : ℝ) : ℝ :=
  -2 * c ^ 2 * saddle1S c * saddle1Z c / ((c - 1) ^ 2 * (2 * c ^ 2 - 1))

def s1East_ω1z (c : ℝ) : ℝ :=
  -2 * c * saddle1SA c * saddle1Z c / ((c - 1) * (2 * c ^ 2 - 1))

def s1East_dca (c : ℝ) : ℝ :=
  saddle1SA c * saddle1Z c * s1DcaNum c /
    (4 * c ^ 2 * saddle1S c * (2 * c ^ 2 - 1))

/-- Closed-form `so(3)` / `dca` coefficients of the `northE` contact. -/
def s1North_ω1x (c : ℝ) : ℝ :=
  -c * saddle1SA c * saddle1Z c

def s1North_ω1y (c : ℝ) : ℝ :=
  -saddle1S c * saddle1SA c * saddle1Z c

def s1North_ω1z (c : ℝ) : ℝ :=
  -c * saddle1SA c / ((c - 1) * (2 * c ^ 2 - 1))

def s1North_dca (c : ℝ) : ℝ :=
  saddle1SA c * s1DcaNum c /
    (8 * c ^ 2 * saddle1S c * (2 * c ^ 2 - 1))

/-- Linearization of the five Saddle 1 contacts at the packing. -/
def s1LinContact (c : ℝ) (k : Fin 5) (ω : Fin 3 → Vec3) (dca : ℝ) : ℝ :=
  if k = 0 then
    -saddle1SA c * ω 0 0 + saddle1SA c * ω 1 0
  else if k = 1 then
    (c * saddle1SA c / (c - 1)) * ω 0 0 + (saddle1SA c) ^ 2 * ω 0 2
      - (c * saddle1SA c / (c - 1)) * ω 1 0 - (saddle1SA c) ^ 2 * ω 1 2
  else if k = 2 then
    -saddle1SA c * ω 0 2 + saddle1SA c * ω 2 2
  else if k = 3 then
    s1East_ω1x c * (ω 1 0 - ω 2 0) + s1East_ω1y c * (ω 1 1 - ω 2 1)
      + s1East_ω1z c * (ω 1 2 - ω 2 2) + s1East_dca c * dca
  else
    s1North_ω1x c * (ω 1 0 - ω 2 0) + s1North_ω1y c * (ω 1 1 - ω 2 1)
      + s1North_ω1z c * (ω 1 2 - ω 2 2) + s1North_dca c * dca

theorem s1LinContact_zero (c : ℝ) (ω : Fin 3 → Vec3) (dca : ℝ) :
    s1LinContact c 0 ω dca =
      -saddle1SA c * ω 0 0 + saddle1SA c * ω 1 0 := by
  simp [s1LinContact]

theorem s1LinContact_one (c : ℝ) (ω : Fin 3 → Vec3) (dca : ℝ) :
    s1LinContact c 1 ω dca =
      (c * saddle1SA c / (c - 1)) * ω 0 0 + (saddle1SA c) ^ 2 * ω 0 2
        - (c * saddle1SA c / (c - 1)) * ω 1 0 - (saddle1SA c) ^ 2 * ω 1 2 := by
  simp [s1LinContact]

theorem s1LinContact_two (c : ℝ) (ω : Fin 3 → Vec3) (dca : ℝ) :
    s1LinContact c 2 ω dca =
      -saddle1SA c * ω 0 2 + saddle1SA c * ω 2 2 := by
  simp [s1LinContact]

theorem s1LinContact_three (c : ℝ) (ω : Fin 3 → Vec3) (dca : ℝ) :
    s1LinContact c 3 ω dca =
      s1East_ω1x c * (ω 1 0 - ω 2 0) + s1East_ω1y c * (ω 1 1 - ω 2 1)
        + s1East_ω1z c * (ω 1 2 - ω 2 2) + s1East_dca c * dca := by
  simp [s1LinContact]

theorem s1LinContact_four (c : ℝ) (ω : Fin 3 → Vec3) (dca : ℝ) :
    s1LinContact c 4 ω dca =
      s1North_ω1x c * (ω 1 0 - ω 2 0) + s1North_ω1y c * (ω 1 1 - ω 2 1)
        + s1North_ω1z c * (ω 1 2 - ω 2 2) + s1North_dca c * dca := by
  simp [s1LinContact]


theorem s1_c_sub_one_ne {c : ℝ} (h : Saddle1Hyp c) : c - 1 ≠ 0 :=
  sub_ne_zero.mpr (ne_of_lt (s1_c_lt_one h))

/-- The `ω₀ˣ` components of `NP` and `south` cancel under `s1Lam0`, `s1Lam1`. -/
theorem s1_cancel_ω0x {c : ℝ} (h : Saddle1Hyp c) (ω : Fin 3 → Vec3) :
    s1Lam0 c * (-saddle1SA c * ω 0 0) +
      s1Lam1 c * ((c * saddle1SA c / (c - 1)) * ω 0 0) = 0 := by
  have hcm1 := s1_c_sub_one_ne h
  have hD := s1FarkasDen_ne h
  unfold s1Lam0 s1Lam1
  field_simp [hcm1, hD]
  try ring
  try (ring_nf; field_simp; ring)

/-- The `ω₁ˣ` components of `NP` and `south` cancel under `s1Lam0`, `s1Lam1`. -/
theorem s1_cancel_ω1x_NS {c : ℝ} (h : Saddle1Hyp c) (ω : Fin 3 → Vec3) :
    s1Lam0 c * (saddle1SA c * ω 1 0) +
      s1Lam1 c * (-(c * saddle1SA c / (c - 1)) * ω 1 0) = 0 := by
  have hcm1 := s1_c_sub_one_ne h
  have hD := s1FarkasDen_ne h
  unfold s1Lam0 s1Lam1
  field_simp [hcm1, hD]
  try ring
  try (ring_nf; field_simp; ring)

/-- The `ω₀ᶻ` / `ω₁ᶻ` components of `south` cancel against `apex` via
    `s1Lam2 = sa * s1Lam1`. -/
theorem s1_cancel_south_apex_z {c : ℝ} (_h : Saddle1Hyp c) (ω : Fin 3 → Vec3) :
    s1Lam1 c * ((saddle1SA c) ^ 2 * ω 0 2) +
      s1Lam2 c * (-saddle1SA c * ω 0 2) = 0 := by
  unfold s1Lam2
  ring

theorem s1_sa_div_den2 {c : ℝ} (h : Saddle1Hyp c) :
    -2 * c * saddle1Z c / ((c - 1) * (2 * c ^ 2 - 1)) = saddle1SA c := by
  have hden : (c - 1) * (2 * c ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (s1_c_sub_one_ne h) (s1_two_c_sq_sub_one_ne h)
  have := s1_sa_z_edge h
  field_simp [hden] at this ⊢
  ring_nf at this hden ⊢
  field_simp [hden] at this ⊢
  try ring
  try linarith [this]
  try exact this

/-- `s1Lam3 e₁z + s1Lam4 n₁z = s1Lam1 sa²`, by `s1_sa_z_edge`. -/
theorem s1_east_north_z_comb {c : ℝ} (h : Saddle1Hyp c) :
    s1Lam3 c * s1East_ω1z c + s1Lam4 c * s1North_ω1z c =
      s1Lam1 c * (saddle1SA c) ^ 2 := by
  have hden : (c - 1) * (2 * c ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (s1_c_sub_one_ne h) (s1_two_c_sq_sub_one_ne h)
  have hstep :
      s1Lam3 c * s1East_ω1z c + s1Lam4 c * s1North_ω1z c =
        s1Lam3 c * (-2 * c * saddle1SA c * saddle1Z c /
          ((c - 1) * (2 * c ^ 2 - 1))) +
          (2 * saddle1Z c * (s1Lam1 c - s1Lam3 c)) *
            (-c * saddle1SA c / ((c - 1) * (2 * c ^ 2 - 1))) := by
    unfold s1East_ω1z s1North_ω1z s1Lam4
    rfl
  have hstep2 :
      s1Lam3 c * (-2 * c * saddle1SA c * saddle1Z c /
          ((c - 1) * (2 * c ^ 2 - 1))) +
        (2 * saddle1Z c * (s1Lam1 c - s1Lam3 c)) *
          (-c * saddle1SA c / ((c - 1) * (2 * c ^ 2 - 1))) =
        -2 * c * saddle1SA c * saddle1Z c * s1Lam1 c /
          ((c - 1) * (2 * c ^ 2 - 1)) := by
    field_simp [hden]
    try ring
    try (ring_nf; field_simp; ring)
  have hstep3 :
      -2 * c * saddle1SA c * saddle1Z c * s1Lam1 c /
          ((c - 1) * (2 * c ^ 2 - 1)) =
        s1Lam1 c * (saddle1SA c) ^ 2 := by
    have hid := s1_sa_div_den2 h
    -- `-2 c z / den2 = sa`, so the left side is `sa * sa * λ1`.
    have : -2 * c * saddle1SA c * saddle1Z c * s1Lam1 c /
        ((c - 1) * (2 * c ^ 2 - 1)) =
        saddle1SA c * s1Lam1 c *
          (-2 * c * saddle1Z c / ((c - 1) * (2 * c ^ 2 - 1))) := by
      field_simp [hden]
      try ring
      try (ring_nf; field_simp; ring)
    rw [this, hid]
    ring
  rw [hstep, hstep2, hstep3]

theorem s1_cancel_south_ω1z {c : ℝ} (h : Saddle1Hyp c) (ω : Fin 3 → Vec3) :
    s1Lam1 c * (-(saddle1SA c) ^ 2 * ω 1 2) +
      (s1Lam3 c * s1East_ω1z c + s1Lam4 c * s1North_ω1z c) * ω 1 2 = 0 := by
  rw [s1_east_north_z_comb h]
  ring


/-- `s1Lam3 e₁x + s1Lam4 n₁x = 0` by construction of `s1Lam3`. -/
theorem s1_east_north_x_comb {c : ℝ} (h : Saddle1Hyp c) :
    s1Lam3 c * s1East_ω1x c + s1Lam4 c * s1North_ω1x c = 0 := by
  have hcm1 := s1_c_sub_one_ne h
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hE := s1EastDen_ne h
  have hden1 : (c - 1) ^ 2 * (2 * c ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hcm1) h2
  have hform := s1Lam3_eq_Lam1_mul h
  have hstep :
      s1Lam3 c * s1East_ω1x c + s1Lam4 c * s1North_ω1x c =
        s1Lam3 c * (-2 * c ^ 3 * saddle1Z c / ((c - 1) ^ 2 * (2 * c ^ 2 - 1))) +
          (2 * saddle1Z c * (s1Lam1 c - s1Lam3 c)) *
            (-c * saddle1SA c * saddle1Z c) := by
    unfold s1East_ω1x s1North_ω1x s1Lam4
    rfl
  rw [hstep, hform]
  -- The combination is a multiple of `c² + s1EastDen - sa z den1 = 0`.
  field_simp [hden1, hE]
  unfold s1EastDen
  ring_nf at hden1 hE h2 hcm1 ⊢
  field_simp [hden1, hE, h2, hcm1]
  ring

/-- `s1Lam3 e₁y + s1Lam4 n₁y = 0`; the `y` row is `(s/c)` times the `x` row. -/
theorem s1_east_north_y_comb {c : ℝ} (h : Saddle1Hyp c) :
    s1Lam3 c * s1East_ω1y c + s1Lam4 c * s1North_ω1y c = 0 := by
  have hc : c ≠ 0 := s1_c_ne_zero h
  have hx := s1_east_north_x_comb h
  have hxeq :
      s1East_ω1y c = s1East_ω1x c * (saddle1S c / c) := by
    unfold s1East_ω1x s1East_ω1y
    have hcm1 := s1_c_sub_one_ne h
    have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
    field_simp [hc, hcm1, h2]
    try ring
    try (ring_nf; field_simp; ring)
  have hyeq :
      s1North_ω1y c = s1North_ω1x c * (saddle1S c / c) := by
    unfold s1North_ω1x s1North_ω1y
    field_simp [hc]
    try ring
    try (ring_nf; field_simp; ring)
  calc
    s1Lam3 c * s1East_ω1y c + s1Lam4 c * s1North_ω1y c
        = s1Lam3 c * (s1East_ω1x c * (saddle1S c / c)) +
          s1Lam4 c * (s1North_ω1x c * (saddle1S c / c)) := by
          rw [hxeq, hyeq]
    _ = (s1Lam3 c * s1East_ω1x c + s1Lam4 c * s1North_ω1x c) *
          (saddle1S c / c) := by ring
    _ = 0 := by rw [hx]; ring

/-- The `dca` components sum to `-1`. -/
theorem s1_farkas_dca {c : ℝ} (h : Saddle1Hyp c) :
    s1Lam3 c * s1East_dca c + s1Lam4 c * s1North_dca c = -1 := by
  have hc : c ≠ 0 := s1_c_ne_zero h
  have hcm1 := s1_c_sub_one_ne h
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hD := s1FarkasDen_ne h
  have hs : saddle1S c ≠ 0 := ne_of_gt (s1S_pos h)
  have hR := s1DcaNum_ne h
  have hz : saddle1Z c ≠ 0 := ne_of_gt (s1Z_pos h)
  have hsa : saddle1SA c ≠ 0 := ne_of_gt (s1SA_pos h)
  have hden1 : 1 - c ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hfour : (4 : ℝ) ≠ 0 := by norm_num
  have height : (8 : ℝ) ≠ 0 := by norm_num
  -- `s1East_dca = 2 z * s1North_dca`.
  have hEeq : s1East_dca c = 2 * saddle1Z c * s1North_dca c := by
    unfold s1East_dca s1North_dca
    field_simp [hc, hs, h2, hfour, height]
    try ring
    try (ring_nf; field_simp; ring)
  have hsum : s1Lam3 c * s1East_dca c + s1Lam4 c * s1North_dca c =
      2 * saddle1Z c * s1Lam1 c * s1North_dca c := by
    rw [hEeq]
    unfold s1Lam4
    ring
  -- `2 z λ1 Gn = 2 z c (c-1) sa R / (D (2c²-1))`.
  have hGn :
      2 * saddle1Z c * s1Lam1 c * s1North_dca c =
        2 * saddle1Z c * c * (c - 1) * saddle1SA c * s1DcaNum c /
          (s1FarkasDen c * (2 * c ^ 2 - 1)) := by
    unfold s1Lam1 s1North_dca
    field_simp [hc, hs, h2, hD, height]
    try ring
    try (ring_nf; field_simp; ring)
  -- Apply `s1_sa_z_edge`: `sa (c-1) = -2 c z / (2c²-1)`.
  have hsa_edge :
      2 * saddle1Z c * c * (c - 1) * saddle1SA c * s1DcaNum c /
          (s1FarkasDen c * (2 * c ^ 2 - 1)) =
        -4 * c ^ 2 * (saddle1Z c) ^ 2 * s1DcaNum c /
          (s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2) := by
    have hid := s1_sa_z_edge h
    have hstep :
        2 * saddle1Z c * c * (c - 1) * saddle1SA c * s1DcaNum c /
            (s1FarkasDen c * (2 * c ^ 2 - 1)) =
          2 * saddle1Z c * c * s1DcaNum c *
            (saddle1SA c * (c - 1) * (2 * c ^ 2 - 1)) /
            (s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2) := by
      field_simp [hD, h2]
      try ring
      try (ring_nf; field_simp; ring)
    rw [hstep, hid]
    field_simp [hD, h2]
    try ring
    try (ring_nf; field_simp; ring)
  have hfin :
      -4 * c ^ 2 * (saddle1Z c) ^ 2 * s1DcaNum c /
          (s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2) = -1 := by
    have hzsq := s1Z_sq_c h
    have hpoly := s1_dca_poly_identity h
    have hclear :
        4 * c ^ 2 * ((1 - 2 * c) / (2 * (1 - c))) * s1DcaNum c =
          s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2 := by
      have : 4 * c ^ 2 * ((1 - 2 * c) / (2 * (1 - c))) * s1DcaNum c =
          2 * c ^ 2 * (1 - 2 * c) * s1DcaNum c / (1 - c) := by
        field_simp [hden1, htwo]
        try ring
        try (ring_nf; field_simp; ring)
      rw [this]
      have : 2 * c ^ 2 * s1DcaNum c * (1 - 2 * c) =
          (1 - c) * (s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2) := by
        linarith [hpoly]
      field_simp [hden1]
      linarith [this]
    rw [hzsq]
    have hD2 : s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2 ≠ 0 :=
      mul_ne_zero hD (pow_ne_zero 2 h2)
    have hone :
        (4 * c ^ 2 * ((1 - 2 * c) / (2 * (1 - c))) * s1DcaNum c) /
          (s1FarkasDen c * (2 * c ^ 2 - 1) ^ 2) = 1 :=
      (div_eq_one_iff_eq hD2).mpr hclear
    have hneg := congrArg (fun x : ℝ => -x) hone
    convert hneg using 1
    ring
  rw [hsum, hGn, hsa_edge, hfin]

/-- The so(3)³ components of the five contact gradients, weighted by the
    Farkas multipliers, sum to zero, and the `ca`-components sum to `-1`. -/
theorem saddle1_farkas_identity {c : ℝ} (h : Saddle1Hyp c)
    (ω : Fin 3 → Vec3) (dca : ℝ) :
    s1Lam0 c * s1LinContact c 0 ω dca +
      s1Lam1 c * s1LinContact c 1 ω dca +
      s1Lam2 c * s1LinContact c 2 ω dca +
      s1Lam3 c * s1LinContact c 3 ω dca +
      s1Lam4 c * s1LinContact c 4 ω dca = -dca := by
  rw [s1LinContact_zero, s1LinContact_one, s1LinContact_two,
    s1LinContact_three, s1LinContact_four]
  -- Expand and group by `(ω i j)` and `dca`.
  have h0x := s1_cancel_ω0x h ω
  have h1xNS := s1_cancel_ω1x_NS h ω
  have h0z := s1_cancel_south_apex_z h ω
  have h1z := s1_cancel_south_ω1z h ω
  have h2z :
      s1Lam2 c * (saddle1SA c * ω 2 2) +
        s1Lam3 c * (s1East_ω1z c * -ω 2 2) +
        s1Lam4 c * (s1North_ω1z c * -ω 2 2) = 0 := by
    have hcomb := s1_east_north_z_comb h
    calc
      s1Lam2 c * (saddle1SA c * ω 2 2) +
          s1Lam3 c * (s1East_ω1z c * -ω 2 2) +
          s1Lam4 c * (s1North_ω1z c * -ω 2 2)
          = (s1Lam1 c * (saddle1SA c) ^ 2 -
            (s1Lam3 c * s1East_ω1z c + s1Lam4 c * s1North_ω1z c)) * ω 2 2 := by
            unfold s1Lam2
            ring
      _ = (s1Lam1 c * (saddle1SA c) ^ 2 - s1Lam1 c * (saddle1SA c) ^ 2) *
            ω 2 2 := by rw [hcomb]
      _ = 0 := by ring
  have h1xEN :
      s1Lam3 c * (s1East_ω1x c * (ω 1 0 - ω 2 0)) +
        s1Lam4 c * (s1North_ω1x c * (ω 1 0 - ω 2 0)) = 0 := by
    have hx := s1_east_north_x_comb h
    calc
      s1Lam3 c * (s1East_ω1x c * (ω 1 0 - ω 2 0)) +
          s1Lam4 c * (s1North_ω1x c * (ω 1 0 - ω 2 0))
          = (s1Lam3 c * s1East_ω1x c + s1Lam4 c * s1North_ω1x c) *
            (ω 1 0 - ω 2 0) := by ring
      _ = 0 := by rw [hx]; ring
  have h1yEN :
      s1Lam3 c * (s1East_ω1y c * (ω 1 1 - ω 2 1)) +
        s1Lam4 c * (s1North_ω1y c * (ω 1 1 - ω 2 1)) = 0 := by
    have hy := s1_east_north_y_comb h
    calc
      s1Lam3 c * (s1East_ω1y c * (ω 1 1 - ω 2 1)) +
          s1Lam4 c * (s1North_ω1y c * (ω 1 1 - ω 2 1))
          = (s1Lam3 c * s1East_ω1y c + s1Lam4 c * s1North_ω1y c) *
            (ω 1 1 - ω 2 1) := by ring
      _ = 0 := by rw [hy]; ring
  have hdca := s1_farkas_dca h
  have hexp :
      s1Lam0 c * (-saddle1SA c * ω 0 0 + saddle1SA c * ω 1 0) +
        s1Lam1 c * ((c * saddle1SA c / (c - 1)) * ω 0 0 +
          (saddle1SA c) ^ 2 * ω 0 2 -
          (c * saddle1SA c / (c - 1)) * ω 1 0 -
          (saddle1SA c) ^ 2 * ω 1 2) +
        s1Lam2 c * (-saddle1SA c * ω 0 2 + saddle1SA c * ω 2 2) +
        s1Lam3 c * (s1East_ω1x c * (ω 1 0 - ω 2 0) +
          s1East_ω1y c * (ω 1 1 - ω 2 1) +
          s1East_ω1z c * (ω 1 2 - ω 2 2) + s1East_dca c * dca) +
        s1Lam4 c * (s1North_ω1x c * (ω 1 0 - ω 2 0) +
          s1North_ω1y c * (ω 1 1 - ω 2 1) +
          s1North_ω1z c * (ω 1 2 - ω 2 2) + s1North_dca c * dca) =
      (s1Lam0 c * (-saddle1SA c * ω 0 0) +
        s1Lam1 c * ((c * saddle1SA c / (c - 1)) * ω 0 0)) +
      (s1Lam0 c * (saddle1SA c * ω 1 0) +
        s1Lam1 c * (-(c * saddle1SA c / (c - 1)) * ω 1 0)) +
      (s1Lam1 c * ((saddle1SA c) ^ 2 * ω 0 2) +
        s1Lam2 c * (-saddle1SA c * ω 0 2)) +
      (s1Lam1 c * (-(saddle1SA c) ^ 2 * ω 1 2) +
        (s1Lam3 c * s1East_ω1z c + s1Lam4 c * s1North_ω1z c) * ω 1 2) +
      (s1Lam2 c * (saddle1SA c * ω 2 2) +
        s1Lam3 c * (s1East_ω1z c * -ω 2 2) +
        s1Lam4 c * (s1North_ω1z c * -ω 2 2)) +
      (s1Lam3 c * (s1East_ω1x c * (ω 1 0 - ω 2 0)) +
        s1Lam4 c * (s1North_ω1x c * (ω 1 0 - ω 2 0))) +
      (s1Lam3 c * (s1East_ω1y c * (ω 1 1 - ω 2 1)) +
        s1Lam4 c * (s1North_ω1y c * (ω 1 1 - ω 2 1))) +
      (s1Lam3 c * s1East_dca c + s1Lam4 c * s1North_dca c) * dca := by
    ring
  rw [hexp, h0x, h1xNS, h0z, h1z, h2z, h1xEN, h1yEN, hdca]
  ring

/-- First-order stationarity of Saddle 1: every tangent direction that keeps
    the five linearized contacts feasible (`s1LinContact k ≤ 0`) has
    `dca ≥ 0`, hence cannot increase `θ` to first order. -/
theorem saddle1_farkas_no_first_order_increase {c : ℝ} (h : Saddle1Hyp c)
    (ω : Fin 3 → Vec3) (dca : ℝ)
    (hfeas : ∀ k : Fin 5, s1LinContact c k ω dca ≤ 0) :
    0 ≤ dca := by
  have hsum :
      s1Lam0 c * s1LinContact c 0 ω dca +
        s1Lam1 c * s1LinContact c 1 ω dca +
        s1Lam2 c * s1LinContact c 2 ω dca +
        s1Lam3 c * s1LinContact c 3 ω dca +
        s1Lam4 c * s1LinContact c 4 ω dca ≤ 0 :=
    add_nonpos (add_nonpos (add_nonpos
      (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (s1Lam0_pos h)) (hfeas 0))
        (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (s1Lam1_pos h)) (hfeas 1)))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (s1Lam2_pos h)) (hfeas 2)))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (s1Lam3_pos h)) (hfeas 3)))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (s1Lam4_pos h)) (hfeas 4))
  have hid := saddle1_farkas_identity h ω dca
  linarith




set_option maxHeartbeats 800000

/-! ### Saddle 1: linearized contacts are derivatives of the raw `g`

`rotVec` is already the Rodrigues action of `exp(t [ω]_×)`. The raw
contact `s1ContactPath k ω dca t` is `g = v · (u × w)` along that action
of the smooth reference family at size `saddle1CA c + t * dca`. The
family keeps `T₀` and `T₁` in the written closed form for every nearby
edge cosine, and takes `T₂` along the line–circle branch that matches
the packing (`s1RefX`, `s1RefY`, `s1RefZca`).
`saddle1_linContact_hasDerivAt` identifies `s1LinContact` with the
derivative of this path at `t = 0`. -/

/-- Vertex cosine as a function of the edge cosine. -/
def s1RefC (ca : ℝ) : ℝ := vertexCosParam ca

theorem s1RefC_saddle {c : ℝ} (h : Saddle1Hyp c) :
    s1RefC (saddle1CA c) = c :=
  vertexCosParam_cosEdgeParam (s1_c_lt_one h)

theorem s1_one_add_CA_pos {c : ℝ} (h : Saddle1Hyp c) :
    0 < 1 + saddle1CA c := by
  have : 1 + saddle1CA c = 1 / (1 - c) := by
    rw [s1CA_eq]
    have hden : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
    field_simp [hden]
    try ring
    try (ring_nf; field_simp; ring)
  rw [this]
  exact div_pos (by norm_num) (s1_one_sub_c_pos h)

theorem s1_one_add_CA_ne {c : ℝ} (h : Saddle1Hyp c) :
    1 + saddle1CA c ≠ 0 :=
  ne_of_gt (s1_one_add_CA_pos h)

def s1RefS (ca : ℝ) : ℝ := Real.sqrt (1 - s1RefC ca ^ 2)

theorem s1RefS_saddle {c : ℝ} (h : Saddle1Hyp c) :
    s1RefS (saddle1CA c) = saddle1S c := by
  unfold s1RefS saddle1S
  rw [s1RefC_saddle h]

def s1RefSA (ca : ℝ) : ℝ := Real.sqrt (1 - ca ^ 2)

theorem s1RefSA_saddle {c : ℝ} (h : Saddle1Hyp c) :
    s1RefSA (saddle1CA c) = saddle1SA c := by
  unfold s1RefSA saddle1SA saddle1CA
  rfl

def s1RefZca (ca : ℝ) : ℝ := Real.sqrt ((1 - ca) / 2)

theorem s1RefZca_saddle {c : ℝ} (h : Saddle1Hyp c) :
    s1RefZca (saddle1CA c) = saddle1Z c := by
  unfold s1RefZca saddle1Z saddle1CA
  rfl

/-- Discriminant of the line–circle system for the `T₂` base. -/
def s1RefDisc (ca : ℝ) : ℝ := (1 + ca) / 2 - ca ^ 2

theorem s1RefDisc_eq {c : ℝ} (h : Saddle1Hyp c) :
    s1RefDisc (saddle1CA c) = (1 - c - 2 * c ^ 2) / (2 * (1 - c) ^ 2) := by
  unfold s1RefDisc
  rw [s1CA_eq]
  have hden : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  field_simp [hden]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1_disc_num_pos {c : ℝ} (h : Saddle1Hyp c) :
    0 < 1 - c - 2 * c ^ 2 := by
  have hc2 : c ^ 2 < (1 / 4 : ℝ) := s1_c_sq_lt_quarter h
  have : 2 * c ^ 2 < (1 / 2 : ℝ) := by nlinarith
  linarith [h.lt_zero]

theorem s1RefDisc_pos {c : ℝ} (h : Saddle1Hyp c) :
    0 < s1RefDisc (saddle1CA c) := by
  rw [s1RefDisc_eq h]
  exact div_pos (s1_disc_num_pos h)
    (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos (s1_one_sub_c_pos h)))

theorem s1RefDisc_ne {c : ℝ} (h : Saddle1Hyp c) :
    s1RefDisc (saddle1CA c) ≠ 0 :=
  ne_of_gt (s1RefDisc_pos h)

/-- Minus branch of the line–circle system, matching the packing. -/
def s1RefX (ca : ℝ) : ℝ :=
  s1RefC ca * ca - s1RefS ca * Real.sqrt (s1RefDisc ca)

def s1RefY (ca : ℝ) : ℝ :=
  (s1RefC ca * s1RefX ca - ca) / s1RefS ca

/-- The polynomial identity behind `√Δ` at a quartic root. -/
theorem s1_sqrt_disc_poly {c : ℝ} (h : Saddle1Hyp c) :
    8 * c ^ 4 * (1 - c ^ 2) - (1 - c - 2 * c ^ 2) * (2 * c ^ 2 - 1) ^ 2 = 0 := by
  have hpoly :
      8 * c ^ 4 * (1 - c ^ 2) - (1 - c - 2 * c ^ 2) * (2 * c ^ 2 - 1) ^ 2 =
        (c + 1) * saddle1Quartic c := by
    unfold saddle1Quartic
    ring
  rw [hpoly, h.root]
  ring

theorem s1_sqrt_disc_num_neg {c : ℝ} (h : Saddle1Hyp c) :
    -2 * c * saddle1CA c * saddle1S c < 0 := by
  have hprod : 0 < c * saddle1CA c :=
    mul_pos_of_neg_of_neg h.lt_zero (s1CA_neg h)
  have : -2 * c * saddle1CA c * saddle1S c =
      -(2 * (c * saddle1CA c) * saddle1S c) := by ring
  rw [this]
  exact neg_neg_of_pos
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hprod) (s1S_pos h))

/-- At a quartic root, `√Δ = −2 c ca s / (2c² − 1)`. -/
theorem s1_sqrt_disc_saddle {c : ℝ} (h : Saddle1Hyp c) :
    Real.sqrt (s1RefDisc (saddle1CA c)) =
      -2 * c * saddle1CA c * saddle1S c / (2 * c ^ 2 - 1) := by
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hLpos : 0 < Real.sqrt (s1RefDisc (saddle1CA c)) :=
    Real.sqrt_pos.mpr (s1RefDisc_pos h)
  have hRpos : 0 < -2 * c * saddle1CA c * saddle1S c / (2 * c ^ 2 - 1) :=
    div_pos_of_neg_of_neg (s1_sqrt_disc_num_neg h) (s1_two_c_sq_sub_one_neg h)
  have hsq :
      (Real.sqrt (s1RefDisc (saddle1CA c))) ^ 2 =
        (-2 * c * saddle1CA c * saddle1S c / (2 * c ^ 2 - 1)) ^ 2 := by
    have hL : (Real.sqrt (s1RefDisc (saddle1CA c))) ^ 2 =
        s1RefDisc (saddle1CA c) :=
      Real.sq_sqrt (le_of_lt (s1RefDisc_pos h))
    have hR :
        (-2 * c * saddle1CA c * saddle1S c / (2 * c ^ 2 - 1)) ^ 2 =
          s1RefDisc (saddle1CA c) := by
      have : (-2 * c * saddle1CA c * saddle1S c / (2 * c ^ 2 - 1)) ^ 2 =
          4 * c ^ 2 * saddle1CA c ^ 2 * saddle1S c ^ 2 / (2 * c ^ 2 - 1) ^ 2 := by
        field_simp [h2]
        try ring
        try (ring_nf; field_simp; ring)
      rw [this, s1RefDisc_eq h, s1CA_eq, s1S_sq h]
      have heq : 8 * c ^ 4 * (1 - c ^ 2) =
          (1 - c - 2 * c ^ 2) * (2 * c ^ 2 - 1) ^ 2 := by
        linarith [s1_sqrt_disc_poly h]
      have hpow : (c / (1 - c)) ^ 2 = c ^ 2 / (1 - c) ^ 2 := div_pow c (1 - c) 2
      rw [hpow]
      have hred :
          4 * c ^ 2 * (c ^ 2 / (1 - c) ^ 2) * (1 - c ^ 2) / (2 * c ^ 2 - 1) ^ 2 =
            4 * c ^ 4 * (1 - c ^ 2) / ((1 - c) ^ 2 * (2 * c ^ 2 - 1) ^ 2) := by
        calc
          4 * c ^ 2 * (c ^ 2 / (1 - c) ^ 2) * (1 - c ^ 2) / (2 * c ^ 2 - 1) ^ 2
              = (4 * c ^ 4 * (1 - c ^ 2) / (1 - c) ^ 2) / (2 * c ^ 2 - 1) ^ 2 := by
                ring
          _ = 4 * c ^ 4 * (1 - c ^ 2) / ((1 - c) ^ 2 * (2 * c ^ 2 - 1) ^ 2) :=
                div_div _ _ _
      rw [hred]
      apply (div_eq_div_iff
        (mul_ne_zero (pow_ne_zero 2 hden1) (pow_ne_zero 2 h2))
        (mul_ne_zero htwo (pow_ne_zero 2 hden1))).mpr
      calc
        4 * c ^ 4 * (1 - c ^ 2) * (2 * (1 - c) ^ 2)
            = 8 * c ^ 4 * (1 - c ^ 2) * (1 - c) ^ 2 := by ring
        _ = (1 - c - 2 * c ^ 2) * (2 * c ^ 2 - 1) ^ 2 * (1 - c) ^ 2 := by
            rw [heq]
        _ = (1 - c - 2 * c ^ 2) * ((1 - c) ^ 2 * (2 * c ^ 2 - 1) ^ 2) := by
            ring
    rw [hL, hR]
  exact (sq_eq_sq₀ (le_of_lt hLpos) (le_of_lt hRpos)).mp hsq

theorem s1RefX_saddle {c : ℝ} (h : Saddle1Hyp c) :
    s1RefX (saddle1CA c) = saddle1X c := by
  unfold s1RefX saddle1X
  rw [s1RefC_saddle h, s1RefS_saddle h, s1_sqrt_disc_saddle h]
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  have hmul :
      saddle1S c * (-2 * c * saddle1CA c * saddle1S c / (2 * c ^ 2 - 1)) =
        -2 * c * saddle1CA c * (saddle1S c ^ 2) / (2 * c ^ 2 - 1) := by
    field_simp [h2]
    try ring
    try (ring_nf; field_simp; ring)
  rw [hmul, s1S_sq h, s1CA_eq]
  field_simp [h2, hden1]
  ring_nf at h2 hden1 ⊢
  field_simp [h2, hden1]
  ring

theorem s1RefY_saddle {c : ℝ} (h : Saddle1Hyp c) :
    s1RefY (saddle1CA c) = saddle1Y c := by
  unfold s1RefY saddle1Y
  rw [s1RefC_saddle h, s1RefS_saddle h, s1RefX_saddle h]
  unfold saddle1X
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hs : saddle1S c ≠ 0 := ne_of_gt (s1S_pos h)
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  field_simp [h2, hs, hden1]
  rw [s1S_sq h, s1CA_eq]
  ring_nf at h2 hden1 ⊢
  field_simp [h2, hden1]
  ring

/-- `s x − c y` vanishes at the packing, so the two T₁–T₂ contacts are tight. -/
theorem s1_sx_sub_cy {c : ℝ} (h : Saddle1Hyp c) :
    saddle1S c * saddle1X c - c * saddle1Y c = 0 := by
  unfold saddle1X saddle1Y
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  field_simp [h2]
  try ring
  try (ring_nf; field_simp; ring)

/-- Reference vertices as a function of the edge cosine. -/
def s1RefVert (i k : Fin 3) (ca : ℝ) : Vec3 :=
  match i, k with
  | ⟨0, _⟩, ⟨0, _⟩ => ![0, 0, 1]
  | ⟨0, _⟩, ⟨1, _⟩ => ![s1RefSA ca * s1RefC ca, -s1RefSA ca * s1RefS ca, ca]
  | ⟨0, _⟩, ⟨2, _⟩ => ![s1RefSA ca, 0, ca]
  | ⟨1, _⟩, ⟨0, _⟩ => ![0, 0, 1]
  | ⟨1, _⟩, ⟨1, _⟩ => ![s1RefSA ca, 0, ca]
  | ⟨1, _⟩, ⟨2, _⟩ => ![s1RefSA ca * s1RefC ca, s1RefSA ca * s1RefS ca, ca]
  | ⟨2, _⟩, ⟨0, _⟩ => ![s1RefC ca, -s1RefS ca, 0]
  | ⟨2, _⟩, ⟨1, _⟩ => ![s1RefX ca, s1RefY ca, s1RefZca ca]
  | ⟨2, _⟩, ⟨2, _⟩ => ![s1RefX ca, s1RefY ca, -s1RefZca ca]

def s1PackVert (c : ℝ) (i : Fin 3) : Fin 3 → Vec3 :=
  match i with
  | ⟨0, _⟩ => v_S1T0 c
  | ⟨1, _⟩ => v_S1T1 c
  | ⟨2, _⟩ => v_S1T2 c

theorem s1RefVert_saddle {c : ℝ} (h : Saddle1Hyp c) (i k : Fin 3) :
    s1RefVert i k (saddle1CA c) = s1PackVert c i k := by
  fin_cases i <;> fin_cases k <;>
    simp [s1RefVert, s1PackVert, v_S1T0, v_S1T1, v_S1T2,
      s1RefC_saddle h, s1RefS_saddle h, s1RefSA_saddle h,
      s1RefX_saddle h, s1RefY_saddle h, s1RefZca_saddle h,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- The five contact triples `(v-triangle, v-index, u-triangle, u-index, w-triangle, w-index)`. -/
def s1Cv : Fin 5 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2

def s1Ck : Fin 5 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1

def s1Cu : Fin 5 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1

def s1Cuk : Fin 5 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2

def s1Cw : Fin 5 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1

def s1Cwk : Fin 5 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 0

/-- Raw vertex-in-edge contact along `exp(t [ω i]_×)` and the reference family
    at size `saddle1CA c + t * dca`. -/
def s1ContactPath {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5)
    (ω : Fin 3 → Vec3) (dca : ℝ) (t : ℝ) : ℝ :=
  let ca := saddle1CA c + t * dca
  dot (rotVec (ω (s1Cv k)) t (s1RefVert (s1Cv k) (s1Ck k) ca))
    (cross (rotVec (ω (s1Cu k)) t (s1RefVert (s1Cu k) (s1Cuk k) ca))
      (rotVec (ω (s1Cw k)) t (s1RefVert (s1Cw k) (s1Cwk k) ca)))

/-- Unrotated reference-family contact, as a function of the edge cosine. -/
def s1RefContact (k : Fin 5) (ca : ℝ) : ℝ :=
  dot (s1RefVert (s1Cv k) (s1Ck k) ca)
    (cross (s1RefVert (s1Cu k) (s1Cuk k) ca)
      (s1RefVert (s1Cw k) (s1Cwk k) ca))

theorem s1RefContact_NP (ca : ℝ) : s1RefContact 0 ca = 0 := by
  simp [s1RefContact, s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk, s1RefVert,
    cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1RefContact_south (ca : ℝ) : s1RefContact 1 ca = 0 := by
  simp [s1RefContact, s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk, s1RefVert,
    cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem s1RefContact_apex (ca : ℝ) : s1RefContact 2 ca = 0 := by
  simp [s1RefContact, s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk, s1RefVert,
    cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s1RefContact_eastV (ca : ℝ) :
    s1RefContact 3 ca =
      2 * s1RefSA ca * s1RefZca ca *
        (s1RefS ca * s1RefX ca - s1RefC ca * s1RefY ca) := by
  simp [s1RefContact, s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk, s1RefVert,
    cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s1RefContact_northE (ca : ℝ) :
    s1RefContact 4 ca =
      s1RefSA ca * (s1RefS ca * s1RefX ca - s1RefC ca * s1RefY ca) := by
  simp [s1RefContact, s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk, s1RefVert,
    cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem s1RefContact_saddle {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5) :
    s1RefContact k (saddle1CA c) = 0 := by
  fin_cases k
  · exact s1RefContact_NP (saddle1CA c)
  · exact s1RefContact_south (saddle1CA c)
  · exact s1RefContact_apex (saddle1CA c)
  · change s1RefContact 3 (saddle1CA c) = 0
    rw [s1RefContact_eastV, s1RefS_saddle h, s1RefC_saddle h, s1RefX_saddle h,
      s1RefY_saddle h, s1_sx_sub_cy h]
    ring
  · change s1RefContact 4 (saddle1CA c) = 0
    rw [s1RefContact_northE, s1RefS_saddle h, s1RefC_saddle h, s1RefX_saddle h,
      s1RefY_saddle h, s1_sx_sub_cy h]
    ring

theorem s1ContactPath_zero {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5)
    (ω : Fin 3 → Vec3) (dca : ℝ) :
    s1ContactPath h k ω dca 0 = 0 := by
  unfold s1ContactPath
  simp only [zero_mul, add_zero, rotVec_zero_time]
  exact s1RefContact_saddle h k


theorem hasDerivAt_s1RefC_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt s1RefC ((1 - c) ^ 2) (saddle1CA c) := by
  have hne := s1_one_add_CA_ne h
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  have hd' := (hasDerivAt_id' (saddle1CA c)).div
      ((hasDerivAt_const (saddle1CA c) (1 : ℝ)).add (hasDerivAt_id' (saddle1CA c)))
      hne
  have hd : HasDerivAt (fun ca : ℝ => ca / (1 + ca))
      ((1 + saddle1CA c - saddle1CA c) / (1 + saddle1CA c) ^ 2)
      (saddle1CA c) := by
    convert hd'
    <;> (try simp [Pi.add_apply, Pi.div_apply, one_mul, mul_one]; try ring; try rfl)
  have hsimp : (1 + saddle1CA c - saddle1CA c) / (1 + saddle1CA c) ^ 2 =
      (1 - c) ^ 2 := by
    rw [s1CA_eq]
    field_simp [hden1]
    try ring
    try (ring_nf at hden1 ⊢; field_simp [hden1]; ring)
  unfold s1RefC vertexCosParam
  rwa [hsimp] at hd

theorem hasDerivAt_s1RefS_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt s1RefS (-c * (1 - c) ^ 2 / saddle1S c) (saddle1CA c) := by
  have hc := hasDerivAt_s1RefC_saddle h
  have hin : HasDerivAt (fun ca : ℝ => 1 - s1RefC ca ^ 2)
      (-(2 * c * (1 - c) ^ 2)) (saddle1CA c) := by
    have hsq : HasDerivAt (fun ca : ℝ => s1RefC ca ^ 2)
        (2 * c * (1 - c) ^ 2) (saddle1CA c) := by
      have := hc.mul hc
      convert this using 1
      · funext x; simp [pow_two, Pi.mul_apply]
      · rw [s1RefC_saddle h]
        ring
    have := (hasDerivAt_const (saddle1CA c) (1 : ℝ)).sub hsq
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have harg : 1 - s1RefC (saddle1CA c) ^ 2 ≠ 0 := by
    rw [s1RefC_saddle h]
    exact ne_of_gt (s1_one_sub_c_sq_pos h)
  have hsqrt := hin.sqrt harg
  unfold s1RefS
  convert hsqrt using 1
  rw [s1RefC_saddle h, show Real.sqrt (1 - c ^ 2) = saddle1S c by rfl]
  have hs : saddle1S c ≠ 0 := ne_of_gt (s1S_pos h)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [hs, htwo]
  try ring
  try (ring_nf; field_simp; ring)

theorem hasDerivAt_s1RefSA_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt s1RefSA (-saddle1CA c / saddle1SA c) (saddle1CA c) := by
  have hin : HasDerivAt (fun ca : ℝ => 1 - ca ^ 2)
      (-(2 * saddle1CA c)) (saddle1CA c) := by
    have hsq : HasDerivAt (fun ca : ℝ => ca ^ 2) (2 * saddle1CA c)
        (saddle1CA c) := by
      convert (hasDerivAt_id' (saddle1CA c)).mul (hasDerivAt_id' (saddle1CA c)) using 1
      · funext x; simp [pow_two, Pi.mul_apply]
      · ring
    have := (hasDerivAt_const (saddle1CA c) (1 : ℝ)).sub hsq
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have harg : 1 - saddle1CA c ^ 2 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (s1_CA_sq_lt_one h))
  have hsqrt := hin.sqrt harg
  unfold s1RefSA
  convert hsqrt using 1
  have hsa : saddle1SA c ≠ 0 := ne_of_gt (s1SA_pos h)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have : Real.sqrt (1 - saddle1CA c ^ 2) = saddle1SA c := rfl
  rw [this]
  field_simp [hsa, htwo]
  try ring
  try (ring_nf; field_simp; ring)

theorem hasDerivAt_s1RefZca_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt s1RefZca (-(1 : ℝ) / (4 * saddle1Z c)) (saddle1CA c) := by
  have hne : 1 - saddle1CA c ≠ 0 := ne_of_gt (s1_one_sub_CA_pos h)
  have harg : (1 - saddle1CA c) / 2 ≠ 0 := div_ne_zero hne (by norm_num)
  have hu : HasDerivAt (fun ca : ℝ => (1 - ca) / 2) (-(1 : ℝ) / 2)
      (saddle1CA c) := by
    have := ((hasDerivAt_const (saddle1CA c) (1 : ℝ)).sub
      (hasDerivAt_id' (saddle1CA c))).div_const (2 : ℝ)
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have hsqrt := hu.sqrt harg
  unfold s1RefZca
  convert hsqrt using 1
  have : Real.sqrt ((1 - saddle1CA c) / 2) = saddle1Z c := rfl
  rw [this]
  have hz : saddle1Z c ≠ 0 := ne_of_gt (s1Z_pos h)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [hz, htwo]
  try ring
  try (ring_nf; field_simp; ring)

theorem hasDerivAt_s1RefDisc_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt s1RefDisc ((1 : ℝ) / 2 - 2 * saddle1CA c) (saddle1CA c) := by
  unfold s1RefDisc
  have hlin : HasDerivAt (fun ca : ℝ => (1 + ca) / 2) ((1 : ℝ) / 2)
      (saddle1CA c) := by
    have := ((hasDerivAt_const (saddle1CA c) (1 : ℝ)).add
      (hasDerivAt_id' (saddle1CA c))).div_const (2 : ℝ)
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have hsq : HasDerivAt (fun ca : ℝ => ca ^ 2) (2 * saddle1CA c)
      (saddle1CA c) := by
    convert (hasDerivAt_id' (saddle1CA c)).mul (hasDerivAt_id' (saddle1CA c)) using 1
    · funext x; simp [pow_two, Pi.mul_apply]
    · ring
  convert hlin.sub hsq using 1
  try ring

theorem hasDerivAt_s1SqrtDisc_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt (fun ca => Real.sqrt (s1RefDisc ca))
      (((1 : ℝ) / 2 - 2 * saddle1CA c) /
        (2 * Real.sqrt (s1RefDisc (saddle1CA c)))) (saddle1CA c) :=
  (hasDerivAt_s1RefDisc_saddle h).sqrt (s1RefDisc_ne h)

/-- Chain-rule derivative of `s1RefX` at the packing. -/
def s1RefX_deriv (c : ℝ) : ℝ :=
  (1 - c) ^ 2 * saddle1CA c + c -
    ((-c * (1 - c) ^ 2 / saddle1S c) * Real.sqrt (s1RefDisc (saddle1CA c)) +
      saddle1S c * (((1 : ℝ) / 2 - 2 * saddle1CA c) /
        (2 * Real.sqrt (s1RefDisc (saddle1CA c)))))

theorem hasDerivAt_s1RefX_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt s1RefX (s1RefX_deriv c) (saddle1CA c) := by
  have hc := hasDerivAt_s1RefC_saddle h
  have hs := hasDerivAt_s1RefS_saddle h
  have hsqrt := hasDerivAt_s1SqrtDisc_saddle h
  have hid := hasDerivAt_id' (saddle1CA c)
  have hcca : HasDerivAt (fun ca => s1RefC ca * ca)
      ((1 - c) ^ 2 * saddle1CA c + c) (saddle1CA c) := by
    have := hc.mul hid
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, s1RefC_saddle h, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have hss : HasDerivAt (fun ca => s1RefS ca * Real.sqrt (s1RefDisc ca))
      ((-c * (1 - c) ^ 2 / saddle1S c) * Real.sqrt (s1RefDisc (saddle1CA c)) +
        saddle1S c * (((1 : ℝ) / 2 - 2 * saddle1CA c) /
          (2 * Real.sqrt (s1RefDisc (saddle1CA c))))) (saddle1CA c) := by
    have := hs.mul hsqrt
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, s1RefS_saddle h, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  unfold s1RefX s1RefX_deriv
  exact hcca.sub hss

/-- Chain-rule derivative of `s1RefY` at the packing. -/
def s1RefY_deriv (c : ℝ) : ℝ :=
  (((1 - c) ^ 2 * saddle1X c + c * s1RefX_deriv c - 1) * saddle1S c -
      (c * saddle1X c - saddle1CA c) * (-c * (1 - c) ^ 2 / saddle1S c)) /
    (saddle1S c) ^ 2

theorem hasDerivAt_s1RefY_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt s1RefY (s1RefY_deriv c) (saddle1CA c) := by
  have hc := hasDerivAt_s1RefC_saddle h
  have hx := hasDerivAt_s1RefX_saddle h
  have hs := hasDerivAt_s1RefS_saddle h
  have hid := hasDerivAt_id' (saddle1CA c)
  have hnum : HasDerivAt (fun ca => s1RefC ca * s1RefX ca - ca)
      ((1 - c) ^ 2 * saddle1X c + c * s1RefX_deriv c - 1) (saddle1CA c) := by
    have hcx := hc.mul hx
    have := hcx.sub hid
    convert this
    <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, s1RefC_saddle h, s1RefX_saddle h, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

  have hsne : s1RefS (saddle1CA c) ≠ 0 := by
    rw [s1RefS_saddle h]
    exact ne_of_gt (s1S_pos h)
  have hdiv := hnum.div hs hsne
  unfold s1RefY s1RefY_deriv
  convert hdiv using 1
  rw [s1RefC_saddle h, s1RefX_saddle h, s1RefS_saddle h]
  try ring


/-- Unreduced closed form of `s1RefX_deriv` after packing substitutions. -/
theorem s1RefX_deriv_unreduced {c : ℝ} (h : Saddle1Hyp c) :
    s1RefX_deriv c =
      (-4 * c ^ 5 + 12 * c ^ 4 + 4 * c ^ 3 - 4 * c ^ 2 - 5 * c + 1) /
        (8 * c ^ 2 * (2 * c ^ 2 - 1)) := by
  unfold s1RefX_deriv
  rw [s1_sqrt_disc_saddle h, s1CA_eq]
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hs : saddle1S c ≠ 0 := ne_of_gt (s1S_pos h)
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  have hc : c ≠ 0 := s1_c_ne_zero h
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hsqrt_ne :
      -2 * c * (c / (1 - c)) * saddle1S c / (2 * c ^ 2 - 1) ≠ 0 := by
    refine div_ne_zero ?_ h2
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hc)
        (div_ne_zero hc hden1)) hs
  field_simp [h2, hs, hden1, hc, htwo, hsqrt_ne]
  ring_nf at h2 hs hden1 hc htwo hsqrt_ne ⊢
  field_simp [h2, hs, hden1, hc, htwo, hsqrt_ne]
  ring

theorem s1RefX_deriv_poly (c : ℝ) :
    (-4 * c ^ 5 + 12 * c ^ 4 + 4 * c ^ 3 - 4 * c ^ 2 - 5 * c + 1) -
        2 * (8 * c ^ 3 - 3 * c ^ 2 - 4 * c + 1) =
      (1 - c) * saddle1Quartic c := by
  unfold saddle1Quartic
  ring

theorem s1RefX_deriv_reduced {c : ℝ} (h : Saddle1Hyp c) :
    s1RefX_deriv c =
      (8 * c ^ 3 - 3 * c ^ 2 - 4 * c + 1) /
        (4 * c ^ 2 * (2 * c ^ 2 - 1)) := by
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (s1_c_ne_zero h)
  have h8 : (8 : ℝ) ≠ 0 := by norm_num
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  rw [s1RefX_deriv_unreduced h]
  have hnum :
      (-4 * c ^ 5 + 12 * c ^ 4 + 4 * c ^ 3 - 4 * c ^ 2 - 5 * c + 1) =
        2 * (8 * c ^ 3 - 3 * c ^ 2 - 4 * c + 1) := by
    have hpoly := s1RefX_deriv_poly c
    rw [h.root, mul_zero] at hpoly
    linarith [hpoly]
  rw [hnum]
  field_simp [h2, hc2, h8, h4]
  try ring
  try (ring_nf; field_simp; ring)

/-- Cleared polynomial identity for `(sx − cy)' − R / (8 c² s (2c²−1))`. -/
theorem s1_sxcy_poly (c s : ℝ) :
    (-8 * c ^ 8 + 8 * c ^ 7 + 16 * c ^ 6 * s ^ 2 + 8 * c ^ 6 -
          16 * c ^ 5 * s ^ 2 - 8 * c ^ 5 + 8 * c ^ 4 * s ^ 4 +
          6 * c ^ 4 * s ^ 2 + 8 * c ^ 3 * s ^ 4 - 16 * c ^ 3 * s ^ 2 -
          6 * c ^ 2 * s ^ 4 + 8 * c ^ 2 * s ^ 2 - 8 * c * s ^ 4 +
          10 * c * s ^ 2 + 2 * s ^ 4 - 3 * s ^ 2) =
      (s ^ 2 - (1 - c ^ 2)) *
          (8 * c ^ 6 - 24 * c ^ 5 + 8 * c ^ 4 * s ^ 2 + 20 * c ^ 4 +
            8 * c ^ 3 * s ^ 2 - 6 * c ^ 2 * s ^ 2 - 8 * c * s ^ 2 +
            2 * c + 2 * s ^ 2 - 1) +
        saddle1Quartic c * (-4 * c ^ 4 + 3 * c ^ 2 + 1) := by
  unfold saddle1Quartic
  ring

theorem s1_sxcy_clear (c s : ℝ) (hs : s ≠ 0) (hc : c ≠ 0)
    (h1 : 1 - c ≠ 0) (h2 : 2 * c ^ 2 - 1 ≠ 0) :
    ((-c * (1 - c) ^ 2 / s) * ((c / (1 - c)) * c / (2 * c ^ 2 - 1)) +
          s * ((8 * c ^ 3 - 3 * c ^ 2 - 4 * c + 1) /
            (4 * c ^ 2 * (2 * c ^ 2 - 1))) -
        (1 - c) ^ 2 * ((c / (1 - c)) * s / (2 * c ^ 2 - 1)) -
        c *
          (((((1 - c) ^ 2 * ((c / (1 - c)) * c / (2 * c ^ 2 - 1)) +
                c * ((8 * c ^ 3 - 3 * c ^ 2 - 4 * c + 1) /
                  (4 * c ^ 2 * (2 * c ^ 2 - 1))) - 1) * s -
              (c * ((c / (1 - c)) * c / (2 * c ^ 2 - 1)) - (c / (1 - c))) *
                (-c * (1 - c) ^ 2 / s)) / s ^ 2)) -
        (16 * c ^ 3 - 10 * c ^ 2 - 10 * c + 3) /
          (8 * c ^ 2 * s * (2 * c ^ 2 - 1))) *
        (8 * c ^ 2 * s ^ 3 * (2 * c ^ 2 - 1)) =
      (-8 * c ^ 8 + 8 * c ^ 7 + 16 * c ^ 6 * s ^ 2 + 8 * c ^ 6 -
          16 * c ^ 5 * s ^ 2 - 8 * c ^ 5 + 8 * c ^ 4 * s ^ 4 +
          6 * c ^ 4 * s ^ 2 + 8 * c ^ 3 * s ^ 4 - 16 * c ^ 3 * s ^ 2 -
          6 * c ^ 2 * s ^ 4 + 8 * c ^ 2 * s ^ 2 - 8 * c * s ^ 4 +
          10 * c * s ^ 2 + 2 * s ^ 4 - 3 * s ^ 2) := by
  have h8 : (8 : ℝ) ≠ 0 := by norm_num
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  field_simp [hs, hc, h1, h2, h8, h4]
  ring_nf at hs hc h1 h2 h8 h4 ⊢
  field_simp [hs, hc, h1, h2, h8, h4]
  ring

theorem s1_sxcy_deriv_eq {c : ℝ} (h : Saddle1Hyp c) :
    (-c * (1 - c) ^ 2 / saddle1S c) * saddle1X c +
        saddle1S c * s1RefX_deriv c -
        ((1 - c) ^ 2 * saddle1Y c + c * s1RefY_deriv c) =
      s1DcaNum c / (8 * c ^ 2 * saddle1S c * (2 * c ^ 2 - 1)) := by
  have hx := s1RefX_deriv_reduced h
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hs : saddle1S c ≠ 0 := ne_of_gt (s1S_pos h)
  have hc : c ≠ 0 := s1_c_ne_zero h
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  have h8 : (8 : ℝ) ≠ 0 := by norm_num
  have hden :
      8 * c ^ 2 * saddle1S c ^ 3 * (2 * c ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hc))
      (pow_ne_zero 3 hs)) h2
  rw [hx]
  unfold s1RefY_deriv saddle1X saddle1Y s1DcaNum
  rw [hx, s1CA_eq]
  apply eq_of_sub_eq_zero
  apply (mul_eq_zero.mp ?_).resolve_right hden
  have hclear := s1_sxcy_clear c (saddle1S c) hs hc hden1 h2
  have hN := s1_sxcy_poly c (saddle1S c)
  have hN0 :
      (-8 * c ^ 8 + 8 * c ^ 7 + 16 * c ^ 6 * saddle1S c ^ 2 + 8 * c ^ 6 -
          16 * c ^ 5 * saddle1S c ^ 2 - 8 * c ^ 5 +
          8 * c ^ 4 * saddle1S c ^ 4 + 6 * c ^ 4 * saddle1S c ^ 2 +
          8 * c ^ 3 * saddle1S c ^ 4 - 16 * c ^ 3 * saddle1S c ^ 2 -
          6 * c ^ 2 * saddle1S c ^ 4 + 8 * c ^ 2 * saddle1S c ^ 2 -
          8 * c * saddle1S c ^ 4 + 10 * c * saddle1S c ^ 2 +
          2 * saddle1S c ^ 4 - 3 * saddle1S c ^ 2) = 0 := by
    rw [hN, s1S_sq h, h.root]
    ring
  convert hclear using 1
  · ring
  · exact hN0.symm

theorem hasDerivAt_s1_sxcy_saddle {c : ℝ} (h : Saddle1Hyp c) :
    HasDerivAt (fun ca => s1RefS ca * s1RefX ca - s1RefC ca * s1RefY ca)
      (s1DcaNum c / (8 * c ^ 2 * saddle1S c * (2 * c ^ 2 - 1)))
      (saddle1CA c) := by
  have hs := hasDerivAt_s1RefS_saddle h
  have hx := hasDerivAt_s1RefX_saddle h
  have hc := hasDerivAt_s1RefC_saddle h
  have hy := hasDerivAt_s1RefY_saddle h
  have hraw := (hs.mul hx).sub (hc.mul hy)
  convert hraw using 1
  rw [s1RefS_saddle h, s1RefX_saddle h, s1RefC_saddle h, s1RefY_saddle h]
  exact (s1_sxcy_deriv_eq h).symm

theorem hasDerivAt_s1RefContact {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5) :
    HasDerivAt (s1RefContact k)
      (s1LinContact c k (fun _ => (0 : Vec3)) 1) (saddle1CA c) := by
  fin_cases k
  · change HasDerivAt (s1RefContact 0)
        (s1LinContact c 0 (fun _ => (0 : Vec3)) 1) (saddle1CA c)
    have hfun : s1RefContact 0 = fun _ => (0 : ℝ) :=
      funext s1RefContact_NP
    rw [hfun, s1LinContact_zero]
    simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, neg_zero]
    exact hasDerivAt_const (saddle1CA c) (0 : ℝ)
  · change HasDerivAt (s1RefContact 1)
        (s1LinContact c 1 (fun _ => (0 : Vec3)) 1) (saddle1CA c)
    have hfun : s1RefContact 1 = fun _ => (0 : ℝ) :=
      funext s1RefContact_south
    rw [hfun, s1LinContact_one]
    simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, neg_zero, zero_sub]
    exact hasDerivAt_const (saddle1CA c) (0 : ℝ)
  · change HasDerivAt (s1RefContact 2)
        (s1LinContact c 2 (fun _ => (0 : Vec3)) 1) (saddle1CA c)
    have hfun : s1RefContact 2 = fun _ => (0 : ℝ) :=
      funext s1RefContact_apex
    rw [hfun, s1LinContact_two]
    simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, neg_zero]
    exact hasDerivAt_const (saddle1CA c) (0 : ℝ)
  · change HasDerivAt (s1RefContact 3)
        (s1LinContact c 3 (fun _ => (0 : Vec3)) 1) (saddle1CA c)
    have hfun :
        s1RefContact 3 =
          fun ca =>
            2 * (s1RefSA ca * s1RefZca ca) *
              (s1RefS ca * s1RefX ca - s1RefC ca * s1RefY ca) := by
      funext ca
      rw [s1RefContact_eastV]
      ring
    rw [hfun]
    have hsx := hasDerivAt_s1_sxcy_saddle h
    have hsa := hasDerivAt_s1RefSA_saddle h
    have hz := hasDerivAt_s1RefZca_saddle h
    have hprod := (HasDerivAt.const_mul (2 : ℝ) (hsa.mul hz)).mul hsx
    have hzero : s1RefS (saddle1CA c) * s1RefX (saddle1CA c) -
        s1RefC (saddle1CA c) * s1RefY (saddle1CA c) = 0 := by
      rw [s1RefS_saddle h, s1RefX_saddle h, s1RefC_saddle h, s1RefY_saddle h,
        s1_sx_sub_cy h]
    convert hprod using 1
    rw [hzero, s1RefSA_saddle h, s1RefZca_saddle h, s1LinContact_three]
    simp only [Pi.zero_apply, sub_zero, mul_zero, add_zero, zero_mul]
    unfold s1East_dca
    have hs : saddle1S c ≠ 0 := ne_of_gt (s1S_pos h)
    have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (s1_c_ne_zero h)
    field_simp [hs, h2, hc2]
    try simp [Pi.mul_apply, s1RefSA_saddle h, s1RefZca_saddle h]
    try ring
  · change HasDerivAt (s1RefContact 4)
        (s1LinContact c 4 (fun _ => (0 : Vec3)) 1) (saddle1CA c)
    have hfun :
        s1RefContact 4 =
          fun ca =>
            s1RefSA ca *
              (s1RefS ca * s1RefX ca - s1RefC ca * s1RefY ca) :=
      funext s1RefContact_northE
    rw [hfun]
    have hsx := hasDerivAt_s1_sxcy_saddle h
    have hsa := hasDerivAt_s1RefSA_saddle h
    have hprod := hsa.mul hsx
    have hzero : s1RefS (saddle1CA c) * s1RefX (saddle1CA c) -
        s1RefC (saddle1CA c) * s1RefY (saddle1CA c) = 0 := by
      rw [s1RefS_saddle h, s1RefX_saddle h, s1RefC_saddle h, s1RefY_saddle h,
        s1_sx_sub_cy h]
    convert hprod using 1
    rw [hzero, s1RefSA_saddle h, s1LinContact_four]
    simp only [Pi.zero_apply, sub_zero, mul_zero, add_zero, zero_mul]
    unfold s1North_dca
    ring


/-- Derivative of the reference vertices at the packing. -/
def s1RefVertDeriv (c : ℝ) (i k : Fin 3) : Vec3 :=
  match i, k with
  | ⟨0, _⟩, ⟨0, _⟩ => (0 : Vec3)
  | ⟨0, _⟩, ⟨1, _⟩ =>
      ![(-saddle1CA c / saddle1SA c) * c + saddle1SA c * (1 - c) ^ 2,
        -((-saddle1CA c / saddle1SA c) * saddle1S c +
          saddle1SA c * (-c * (1 - c) ^ 2 / saddle1S c)),
        1]
  | ⟨0, _⟩, ⟨2, _⟩ => ![-saddle1CA c / saddle1SA c, 0, 1]
  | ⟨1, _⟩, ⟨0, _⟩ => (0 : Vec3)
  | ⟨1, _⟩, ⟨1, _⟩ => ![-saddle1CA c / saddle1SA c, 0, 1]
  | ⟨1, _⟩, ⟨2, _⟩ =>
      ![(-saddle1CA c / saddle1SA c) * c + saddle1SA c * (1 - c) ^ 2,
        (-saddle1CA c / saddle1SA c) * saddle1S c +
          saddle1SA c * (-c * (1 - c) ^ 2 / saddle1S c),
        1]
  | ⟨2, _⟩, ⟨0, _⟩ =>
      ![(1 - c) ^ 2, -(-c * (1 - c) ^ 2 / saddle1S c), 0]
  | ⟨2, _⟩, ⟨1, _⟩ => ![s1RefX_deriv c, s1RefY_deriv c, -(1 : ℝ) / (4 * saddle1Z c)]
  | ⟨2, _⟩, ⟨2, _⟩ => ![s1RefX_deriv c, s1RefY_deriv c, (1 : ℝ) / (4 * saddle1Z c)]

theorem hasDerivAt_s1RefVert_saddle {c : ℝ} (h : Saddle1Hyp c) (i k : Fin 3) :
    HasDerivAt (s1RefVert i k) (s1RefVertDeriv c i k) (saddle1CA c) := by
  fin_cases i <;> fin_cases k
  · change HasDerivAt (s1RefVert 0 0) (s1RefVertDeriv c 0 0) (saddle1CA c)
    have hfun : s1RefVert 0 0 = fun _ => (![0, 0, 1] : Vec3) := rfl
    have hder : s1RefVertDeriv c 0 0 = 0 := rfl
    rw [hfun, hder]
    exact hasDerivAt_const (saddle1CA c) (![0, 0, 1] : Vec3)
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;>
      simp [s1RefVert, s1RefVertDeriv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
    · have := (hasDerivAt_s1RefSA_saddle h).mul (hasDerivAt_s1RefC_saddle h)
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, s1RefSA_saddle h, s1RefC_saddle h, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    · have := ((hasDerivAt_s1RefSA_saddle h).mul (hasDerivAt_s1RefS_saddle h)).neg
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, s1RefSA_saddle h, s1RefS_saddle h, neg_add, add_comm, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    · exact hasDerivAt_id' (saddle1CA c)
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;>
      simp [s1RefVert, s1RefVertDeriv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
    · exact hasDerivAt_s1RefSA_saddle h
    · exact hasDerivAt_const (saddle1CA c) (0 : ℝ)
    · exact hasDerivAt_id' (saddle1CA c)
  · change HasDerivAt (s1RefVert 1 0) (s1RefVertDeriv c 1 0) (saddle1CA c)
    have hfun : s1RefVert 1 0 = fun _ => (![0, 0, 1] : Vec3) := rfl
    have hder : s1RefVertDeriv c 1 0 = 0 := rfl
    rw [hfun, hder]
    exact hasDerivAt_const (saddle1CA c) (![0, 0, 1] : Vec3)
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;>
      simp [s1RefVert, s1RefVertDeriv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
    · exact hasDerivAt_s1RefSA_saddle h
    · exact hasDerivAt_const (saddle1CA c) (0 : ℝ)
    · exact hasDerivAt_id' (saddle1CA c)
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;>
      simp [s1RefVert, s1RefVertDeriv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
    · have := (hasDerivAt_s1RefSA_saddle h).mul (hasDerivAt_s1RefC_saddle h)
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, s1RefSA_saddle h, s1RefC_saddle h, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    · have := (hasDerivAt_s1RefSA_saddle h).mul (hasDerivAt_s1RefS_saddle h)
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, s1RefSA_saddle h, s1RefS_saddle h, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    · exact hasDerivAt_id' (saddle1CA c)
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;>
      simp [s1RefVert, s1RefVertDeriv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
    · exact hasDerivAt_s1RefC_saddle h
    · have := (hasDerivAt_s1RefS_saddle h).neg
      convert this
      <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)

    · exact hasDerivAt_const (saddle1CA c) (0 : ℝ)
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;>
      simp [s1RefVert, s1RefVertDeriv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
    · exact hasDerivAt_s1RefX_saddle h
    · exact hasDerivAt_s1RefY_saddle h
    · exact hasDerivAt_s1RefZca_saddle h
  · refine hasDerivAt_pi.2 ?_
    intro j
    fin_cases j <;>
      simp [s1RefVert, s1RefVertDeriv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
    · exact hasDerivAt_s1RefX_saddle h
    · exact hasDerivAt_s1RefY_saddle h
    · convert (hasDerivAt_s1RefZca_saddle h).neg using 1
      ring

theorem hasDerivAt_s1Ca {c : ℝ} (dca : ℝ) :
    HasDerivAt (fun t : ℝ => saddle1CA c + t * dca) dca 0 := by
  convert (hasDerivAt_const (0 : ℝ) (saddle1CA c)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const dca)
  <;> (try simp only [pow_two, one_mul, mul_one, smul_eq_mul, Function.comp_apply, Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, zero_sub, sub_zero, neg_zero, neg_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply]; try ring; try rfl; try norm_num; try field_simp; try ring)


theorem hasDerivAt_s1RefVert_along {c : ℝ} (h : Saddle1Hyp c)
    (i k : Fin 3) (dca : ℝ) :
    HasDerivAt (fun t => s1RefVert i k (saddle1CA c + t * dca))
      (dca • s1RefVertDeriv c i k) 0 := by
  have hv := HasDerivAt.scomp_of_eq (0 : ℝ) (hasDerivAt_s1RefVert_saddle h i k)
    (hasDerivAt_s1Ca dca) (by ring)
  have hfun : (s1RefVert i k ∘ fun t => saddle1CA c + t * dca) =
      fun t => s1RefVert i k (saddle1CA c + t * dca) := rfl
  rw [← hfun]
  exact hv

/-- First variation of a raw Saddle 1 contact at the packing:
    `δg = v' · (u × w) + v · (u' × w + u × w')` with
    `δv = ω × v + (∂v_ref/∂ca) dca`. -/
def s1GeomDeriv {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5)
    (ω : Fin 3 → Vec3) (dca : ℝ) : ℝ :=
  let v := s1PackVert c (s1Cv k) (s1Ck k)
  let u := s1PackVert c (s1Cu k) (s1Cuk k)
  let w := s1PackVert c (s1Cw k) (s1Cwk k)
  let v' := cross (ω (s1Cv k)) v + dca • s1RefVertDeriv c (s1Cv k) (s1Ck k)
  let u' := cross (ω (s1Cu k)) u + dca • s1RefVertDeriv c (s1Cu k) (s1Cuk k)
  let w' := cross (ω (s1Cw k)) w + dca • s1RefVertDeriv c (s1Cw k) (s1Cwk k)
  dot v' (cross u w) + dot v (cross u' w + cross u w')

theorem s1GeomDeriv_hasDerivAt {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5)
    (ω : Fin 3 → Vec3) (dca : ℝ) :
    HasDerivAt (s1ContactPath h k ω dca) (s1GeomDeriv h k ω dca) 0 := by
  have hvref := hasDerivAt_s1RefVert_along h (s1Cv k) (s1Ck k) dca
  have huref := hasDerivAt_s1RefVert_along h (s1Cu k) (s1Cuk k) dca
  have hwref := hasDerivAt_s1RefVert_along h (s1Cw k) (s1Cwk k) dca
  have hv := hasDerivAt_rotVec_comp (ω (s1Cv k)) hvref
  have hu := hasDerivAt_rotVec_comp (ω (s1Cu k)) huref
  have hw := hasDerivAt_rotVec_comp (ω (s1Cw k)) hwref
  have hg := hasDerivAt_dot hv (hasDerivAt_cross hu hw)
  have hpath : s1ContactPath h k ω dca =
      fun t =>
        dot (rotVec (ω (s1Cv k)) t
          (s1RefVert (s1Cv k) (s1Ck k) (saddle1CA c + t * dca)))
          (cross (rotVec (ω (s1Cu k)) t
            (s1RefVert (s1Cu k) (s1Cuk k) (saddle1CA c + t * dca)))
            (rotVec (ω (s1Cw k)) t
              (s1RefVert (s1Cw k) (s1Cwk k) (saddle1CA c + t * dca)))) := rfl
  rw [hpath]
  convert hg using 1
  simp [s1GeomDeriv, rotVec_zero_time, s1RefVert_saddle h]

/-- The `ca`-partial of the raw contact at the packing is the `dca` coefficient
    of `s1LinContact`. -/
theorem s1_dca_variation {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5) :
    dot (s1RefVertDeriv c (s1Cv k) (s1Ck k))
        (cross (s1PackVert c (s1Cu k) (s1Cuk k))
          (s1PackVert c (s1Cw k) (s1Cwk k))) +
      dot (s1PackVert c (s1Cv k) (s1Ck k))
        (cross (s1RefVertDeriv c (s1Cu k) (s1Cuk k))
          (s1PackVert c (s1Cw k) (s1Cwk k)) +
          cross (s1PackVert c (s1Cu k) (s1Cuk k))
            (s1RefVertDeriv c (s1Cw k) (s1Cwk k))) =
      s1LinContact c k (fun _ => (0 : Vec3)) 1 := by
  have hv := hasDerivAt_s1RefVert_saddle h (s1Cv k) (s1Ck k)
  have hu := hasDerivAt_s1RefVert_saddle h (s1Cu k) (s1Cuk k)
  have hw := hasDerivAt_s1RefVert_saddle h (s1Cw k) (s1Cwk k)
  have hg := hasDerivAt_dot hv (hasDerivAt_cross hu hw)
  have huniq := HasDerivAt.unique hg (hasDerivAt_s1RefContact h k)
  simpa [s1RefVert_saddle h] using huniq

/-- so(3) first variation of the NP contact. -/
theorem s1_omega_NP {c : ℝ} (h : Saddle1Hyp c) (ω0 ω1 : Vec3) :
    dot (cross ω1 (s1PackVert c 1 0))
        (cross (s1PackVert c 0 2) (s1PackVert c 0 0)) +
      dot (s1PackVert c 1 0)
        (cross (cross ω0 (s1PackVert c 0 2)) (s1PackVert c 0 0) +
          cross (s1PackVert c 0 2) (cross ω0 (s1PackVert c 0 0))) =
      -saddle1SA c * ω0 0 + saddle1SA c * ω1 0 := by
  have hgroup := cross_same_axis_deriv ω0 (s1PackVert c 0 2) (s1PackVert c 0 0)
  rw [hgroup]
  simp [s1PackVert, v_S1T0, v_S1T1, cross, dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- so(3) first variation of the south contact. -/
theorem s1_omega_south {c : ℝ} (h : Saddle1Hyp c) (ω0 ω1 : Vec3) :
    dot (cross ω1 (s1PackVert c 1 1))
        (cross (s1PackVert c 0 2) (s1PackVert c 0 0)) +
      dot (s1PackVert c 1 1)
        (cross (cross ω0 (s1PackVert c 0 2)) (s1PackVert c 0 0) +
          cross (s1PackVert c 0 2) (cross ω0 (s1PackVert c 0 0))) =
      (c * saddle1SA c / (c - 1)) * ω0 0 + (saddle1SA c) ^ 2 * ω0 2 -
        (c * saddle1SA c / (c - 1)) * ω1 0 - (saddle1SA c) ^ 2 * ω1 2 := by
  have hgroup := cross_same_axis_deriv ω0 (s1PackVert c 0 2) (s1PackVert c 0 0)
  rw [hgroup]
  have hcm1 : c - 1 ≠ 0 := s1_c_sub_one_ne h
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  simp [s1PackVert, v_S1T0, v_S1T1, cross, dot, s1CA_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  field_simp [hcm1, hden1]
  try ring
  try (ring_nf; field_simp; ring)

/-- so(3) first variation of the apex contact. -/
theorem s1_omega_apex {c : ℝ} (h : Saddle1Hyp c) (ω0 ω2 : Vec3) :
    dot (cross ω2 (s1PackVert c 2 0))
        (cross (s1PackVert c 0 0) (s1PackVert c 0 1)) +
      dot (s1PackVert c 2 0)
        (cross (cross ω0 (s1PackVert c 0 0)) (s1PackVert c 0 1) +
          cross (s1PackVert c 0 0) (cross ω0 (s1PackVert c 0 1))) =
      -saddle1SA c * ω0 2 + saddle1SA c * ω2 2 := by
  have hgroup := cross_same_axis_deriv ω0 (s1PackVert c 0 0) (s1PackVert c 0 1)
  rw [hgroup]
  simp [s1PackVert, v_S1T0, v_S1T2, cross, dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring_nf
  rw [s1S_sq h]
  ring

/-- Outward normal of T₂'s vertical edge. -/
theorem s1T2_edge0_normal (c : ℝ) :
    cross (s1PackVert c 2 1) (s1PackVert c 2 2) =
      ![-2 * saddle1Y c * saddle1Z c, 2 * saddle1Z c * saddle1X c, 0] := by
  simp [s1PackVert, v_S1T2, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  repeat' (first | constructor | ring | rfl)

/-- Outward normal of T₁'s eastern meridian. -/
theorem s1T1_edge1_normal (c : ℝ) :
    cross (s1PackVert c 1 2) (s1PackVert c 1 0) =
      ![saddle1SA c * saddle1S c, -saddle1SA c * c, 0] := by
  simp [s1PackVert, v_S1T1, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  repeat' (first | constructor | ring | rfl)

/-- `c x + s y = ca / (2c² − 1)` from the closed forms of the T₂ base. -/
theorem s1_cx_add_sy {c : ℝ} (h : Saddle1Hyp c) :
    c * saddle1X c + saddle1S c * saddle1Y c =
      saddle1CA c / (2 * c ^ 2 - 1) := by
  unfold saddle1X saddle1Y
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  field_simp [h2]
  rw [s1S_sq h]
  ring

theorem s1_cx_add_sy_reduced {c : ℝ} (h : Saddle1Hyp c) :
    c * saddle1X c + saddle1S c * saddle1Y c =
      -c / ((c - 1) * (2 * c ^ 2 - 1)) := by
  rw [s1_cx_add_sy h, s1CA_eq]
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hcm1 : c - 1 ≠ 0 := s1_c_sub_one_ne h
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  field_simp [h2, hcm1, hden1]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1_x_mul_ca {c : ℝ} (h : Saddle1Hyp c) :
    saddle1X c * saddle1CA c =
      c ^ 3 / ((c - 1) ^ 2 * (2 * c ^ 2 - 1)) := by
  unfold saddle1X
  rw [s1CA_eq]
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hcm1 : c - 1 ≠ 0 := s1_c_sub_one_ne h
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  field_simp [h2, hcm1, hden1]
  try ring
  try (ring_nf; field_simp; ring)

theorem s1_y_mul_ca {c : ℝ} (h : Saddle1Hyp c) :
    saddle1Y c * saddle1CA c =
      c ^ 2 * saddle1S c / ((c - 1) ^ 2 * (2 * c ^ 2 - 1)) := by
  unfold saddle1Y
  rw [s1CA_eq]
  have h2 : 2 * c ^ 2 - 1 ≠ 0 := s1_two_c_sq_sub_one_ne h
  have hcm1 : c - 1 ≠ 0 := s1_c_sub_one_ne h
  have hden1 : (1 - c) ≠ 0 := ne_of_gt (s1_one_sub_c_pos h)
  field_simp [h2, hcm1, hden1]
  try ring
  try (ring_nf; field_simp; ring)

/-- so(3) first variation of the east-vertex contact (coefficients of `ω₁ − ω₂`). -/
theorem s1_omega_east {c : ℝ} (h : Saddle1Hyp c) (ω : Vec3) :
    dot (cross ω (s1PackVert c 1 2))
        (cross (s1PackVert c 2 1) (s1PackVert c 2 2)) =
      s1East_ω1x c * ω 0 + s1East_ω1y c * ω 1 + s1East_ω1z c * ω 2 := by
  have hdot :
      dot (cross ω (s1PackVert c 1 2))
          (cross (s1PackVert c 2 1) (s1PackVert c 2 2)) =
        (-2 * saddle1CA c * saddle1Z c * saddle1X c) * ω 0 +
          (-2 * saddle1CA c * saddle1Y c * saddle1Z c) * ω 1 +
            (2 * saddle1SA c * saddle1Z c *
              (c * saddle1X c + saddle1S c * saddle1Y c)) * ω 2 := by
    rw [s1T2_edge0_normal]
    simp [s1PackVert, v_S1T1, cross, dot,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [hdot]
  unfold s1East_ω1x s1East_ω1y s1East_ω1z
  have hx := s1_x_mul_ca h
  have hy := s1_y_mul_ca h
  have hxy := s1_cx_add_sy_reduced h
  -- rewrite products `x ca` / `y ca` in either association
  have hx' : saddle1CA c * saddle1X c =
      c ^ 3 / ((c - 1) ^ 2 * (2 * c ^ 2 - 1)) := by
    rw [mul_comm, hx]
  have hy' : saddle1CA c * saddle1Y c =
      c ^ 2 * saddle1S c / ((c - 1) ^ 2 * (2 * c ^ 2 - 1)) := by
    rw [mul_comm, hy]
  have hassoc :
      -2 * saddle1CA c * saddle1Z c * saddle1X c * ω 0 +
          -2 * saddle1CA c * saddle1Y c * saddle1Z c * ω 1 +
            2 * saddle1SA c * saddle1Z c *
              (c * saddle1X c + saddle1S c * saddle1Y c) * ω 2 =
        -2 * (saddle1CA c * saddle1X c) * saddle1Z c * ω 0 +
          -2 * (saddle1CA c * saddle1Y c) * saddle1Z c * ω 1 +
            2 * saddle1SA c * saddle1Z c *
              (c * saddle1X c + saddle1S c * saddle1Y c) * ω 2 := by
    ring
  rw [hassoc, hx', hy', hxy]
  ring

/-- so(3) first variation of the north-edge contact (coefficients of `ω₁ − ω₂`). -/
theorem s1_omega_north {c : ℝ} (h : Saddle1Hyp c) (ω : Vec3) :
    dot (cross ω (s1PackVert c 2 1))
        (cross (s1PackVert c 1 2) (s1PackVert c 1 0)) =
      -s1North_ω1x c * ω 0 - s1North_ω1y c * ω 1 - s1North_ω1z c * ω 2 := by
  have hdot :
      dot (cross ω (s1PackVert c 2 1))
          (cross (s1PackVert c 1 2) (s1PackVert c 1 0)) =
        (saddle1Z c * saddle1SA c * c) * ω 0 +
          (saddle1Z c * saddle1SA c * saddle1S c) * ω 1 +
            (-saddle1SA c * (c * saddle1X c + saddle1S c * saddle1Y c)) * ω 2 := by
    rw [s1T1_edge1_normal]
    simp [s1PackVert, v_S1T2, cross, dot,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [hdot]
  unfold s1North_ω1x s1North_ω1y s1North_ω1z
  rw [s1_cx_add_sy_reduced h]
  ring

theorem s1GeomDeriv_eq_linContact {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5)
    (ω : Fin 3 → Vec3) (dca : ℝ) :
    s1GeomDeriv h k ω dca = s1LinContact c k ω dca := by
  dsimp only [s1GeomDeriv]
  rw [dot_add_left]
  have hsmul_left (r : ℝ) (a b : Vec3) : dot (r • a) b = r * dot a b := by
    unfold dot
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsmul_left]
  rw [cross_add_left, cross_add_right, cross_smul_left, cross_smul_right]
  have hgroup :
      cross (cross (ω (s1Cu k)) (s1PackVert c (s1Cu k) (s1Cuk k)))
          (s1PackVert c (s1Cw k) (s1Cwk k)) +
        dca • cross (s1RefVertDeriv c (s1Cu k) (s1Cuk k))
          (s1PackVert c (s1Cw k) (s1Cwk k)) +
      (cross (s1PackVert c (s1Cu k) (s1Cuk k))
          (cross (ω (s1Cw k)) (s1PackVert c (s1Cw k) (s1Cwk k))) +
        dca • cross (s1PackVert c (s1Cu k) (s1Cuk k))
          (s1RefVertDeriv c (s1Cw k) (s1Cwk k))) =
      (cross (cross (ω (s1Cu k)) (s1PackVert c (s1Cu k) (s1Cuk k)))
          (s1PackVert c (s1Cw k) (s1Cwk k)) +
        cross (s1PackVert c (s1Cu k) (s1Cuk k))
          (cross (ω (s1Cw k)) (s1PackVert c (s1Cw k) (s1Cwk k)))) +
      dca • (cross (s1RefVertDeriv c (s1Cu k) (s1Cuk k))
          (s1PackVert c (s1Cw k) (s1Cwk k)) +
        cross (s1PackVert c (s1Cu k) (s1Cuk k))
          (s1RefVertDeriv c (s1Cw k) (s1Cwk k))) := by
    simp [smul_add]
    abel
  rw [hgroup, dot_add_right, dot_smul_right]
  have hdca := s1_dca_variation h k
  have hsplit (a p b q : ℝ) :
      a + dca * p + (b + dca * q) = (a + b) + dca * (p + q) := by ring
  have hsplit' (a p b q : ℝ) :
      a + dca * p + (-b + dca * q) = (a - b) + dca * (p + q) := by ring
  fin_cases k
  · simp only [s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk] at *
    have hω := s1_omega_NP h (ω 0) (ω 1)
    rw [hsplit, hω, hdca]
    simp [s1LinContact, Pi.zero_apply]
    try ring
  · simp only [s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk] at *
    have hω := s1_omega_south h (ω 0) (ω 1)
    rw [hsplit, hω, hdca]
    simp [s1LinContact, Pi.zero_apply]
    try ring
  · simp only [s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk] at *
    have hω := s1_omega_apex h (ω 0) (ω 2)
    rw [hsplit, hω, hdca]
    simp [s1LinContact, Pi.zero_apply]
    try ring
  · simp only [s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk] at *
    have hω1 := s1_omega_east h (ω 1)
    have hω2 := s1_omega_east h (ω 2)
    have haxis := cross_same_axis_deriv (ω 2)
      (s1PackVert c 2 1) (s1PackVert c 2 2)
    rw [haxis]
    have : dot (s1PackVert c 1 2)
        (cross (ω 2) (cross (s1PackVert c 2 1) (s1PackVert c 2 2))) =
        -dot (cross (ω 2) (s1PackVert c 1 2))
          (cross (s1PackVert c 2 1) (s1PackVert c 2 2)) := by
      simpa using
        (dot_cross_cycle (s1PackVert c 1 2) (ω 2)
          (cross (s1PackVert c 2 1) (s1PackVert c 2 2)))
    rw [this, hsplit', hω1, hω2, hdca]
    simp [s1LinContact, Pi.zero_apply]
    try ring
  · simp only [s1Cv, s1Ck, s1Cu, s1Cuk, s1Cw, s1Cwk] at *
    have hω1 := s1_omega_north h (ω 1)
    have hω2 := s1_omega_north h (ω 2)
    have haxis := cross_same_axis_deriv (ω 1)
      (s1PackVert c 1 2) (s1PackVert c 1 0)
    rw [haxis]
    have : dot (s1PackVert c 2 1)
        (cross (ω 1) (cross (s1PackVert c 1 2) (s1PackVert c 1 0))) =
        -dot (cross (ω 1) (s1PackVert c 2 1))
          (cross (s1PackVert c 1 2) (s1PackVert c 1 0)) := by
      simpa using
        (dot_cross_cycle (s1PackVert c 2 1) (ω 1)
          (cross (s1PackVert c 1 2) (s1PackVert c 1 0)))
    rw [this, hsplit', hω2, hω1, hdca]
    simp [s1LinContact, Pi.zero_apply]
    try ring

/-- The closed form `s1LinContact` is the derivative of the raw contact path
    `s1ContactPath` (Rodrigues action `exp(t [ω i]_×)` together with the
    smooth T₂ line–circle family) at the packing. -/
theorem saddle1_linContact_hasDerivAt {c : ℝ} (h : Saddle1Hyp c) (k : Fin 5)
    (ω : Fin 3 → Vec3) (dca : ℝ) :
    HasDerivAt (s1ContactPath h k ω dca) (s1LinContact c k ω dca) 0 := by
  have hgd := s1GeomDeriv_hasDerivAt h k ω dca
  rw [s1GeomDeriv_eq_linContact h] at hgd
  exact hgd


end

end SphereTriangles
