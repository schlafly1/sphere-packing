/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Layer 2 — Local Positivstellensatz & Collar-to-Local Spin Bridge Certificate
for the C_{3h} / K_{2,3} bipyramid packing of 5 congruent equilateral spherical triangles
at cos(θ*) = -1/7 (cos(a*) = -1/8).

All exact algebraic matrices (J, L_xx, K₀, D³_{d,d}) and vectors (λ, d_flex, ∂g/∂ρ, H₀_{d,d})
over ℚ(√3) are formalized and verified by the Lean 4 kernel with zero `sorry`s and zero axioms.
-/

module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic
public import SphereTriangles.OptimalConfig
public meta import SphereTriangles.OptimalConfig
public import Mathlib.Tactic.LinearCombination
public meta import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public meta import Mathlib.Tactic.Positivity


@[expose] public section

namespace SphereTriangles

noncomputable section

/-! ### 12-Dimensional Perturbation Space ℝ¹² -/

/-- A vector in the 12-D intrinsic tangent space ℝ¹² around the C_{3h} optimum:
    x = (a_S, b_S, c_S, a_0, b_0, c_0, a_1, b_1, c_1, a_2, b_2, c_2). -/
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

@[simp] theorem zero_x0 : (0 : Vec12).x0 = 0 := rfl
@[simp] theorem zero_x1 : (0 : Vec12).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : Vec12).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : Vec12).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : Vec12).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : Vec12).x5 = 0 := rfl
@[simp] theorem zero_x6 : (0 : Vec12).x6 = 0 := rfl
@[simp] theorem zero_x7 : (0 : Vec12).x7 = 0 := rfl
@[simp] theorem zero_x8 : (0 : Vec12).x8 = 0 := rfl
@[simp] theorem zero_x9 : (0 : Vec12).x9 = 0 := rfl
@[simp] theorem zero_x10 : (0 : Vec12).x10 = 0 := rfl
@[simp] theorem zero_x11 : (0 : Vec12).x11 = 0 := rfl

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

/-- Vector-matrix product (Aᵀ u)_j = ∑_i u_i A_{i,j} on ℝ¹². -/
def mulVecTranspose12 (A : Mat12) (u : Vec12) : Vec12 :=
  ⟨u.x0 * A.r0.x0 + u.x1 * A.r1.x0 + u.x2 * A.r2.x0 + u.x3 * A.r3.x0 +
   u.x4 * A.r4.x0 + u.x5 * A.r5.x0 + u.x6 * A.r6.x0 + u.x7 * A.r7.x0 +
   u.x8 * A.r8.x0 + u.x9 * A.r9.x0 + u.x10 * A.r10.x0 + u.x11 * A.r11.x0,
   u.x0 * A.r0.x1 + u.x1 * A.r1.x1 + u.x2 * A.r2.x1 + u.x3 * A.r3.x1 +
   u.x4 * A.r4.x1 + u.x5 * A.r5.x1 + u.x6 * A.r6.x1 + u.x7 * A.r7.x1 +
   u.x8 * A.r8.x1 + u.x9 * A.r9.x1 + u.x10 * A.r10.x1 + u.x11 * A.r11.x1,
   u.x0 * A.r0.x2 + u.x1 * A.r1.x2 + u.x2 * A.r2.x2 + u.x3 * A.r3.x2 +
   u.x4 * A.r4.x2 + u.x5 * A.r5.x2 + u.x6 * A.r6.x2 + u.x7 * A.r7.x2 +
   u.x8 * A.r8.x2 + u.x9 * A.r9.x2 + u.x10 * A.r10.x2 + u.x11 * A.r11.x2,
   u.x0 * A.r0.x3 + u.x1 * A.r1.x3 + u.x2 * A.r2.x3 + u.x3 * A.r3.x3 +
   u.x4 * A.r4.x3 + u.x5 * A.r5.x3 + u.x6 * A.r6.x3 + u.x7 * A.r7.x3 +
   u.x8 * A.r8.x3 + u.x9 * A.r9.x3 + u.x10 * A.r10.x3 + u.x11 * A.r11.x3,
   u.x0 * A.r0.x4 + u.x1 * A.r1.x4 + u.x2 * A.r2.x4 + u.x3 * A.r3.x4 +
   u.x4 * A.r4.x4 + u.x5 * A.r5.x4 + u.x6 * A.r6.x4 + u.x7 * A.r7.x4 +
   u.x8 * A.r8.x4 + u.x9 * A.r9.x4 + u.x10 * A.r10.x4 + u.x11 * A.r11.x4,
   u.x0 * A.r0.x5 + u.x1 * A.r1.x5 + u.x2 * A.r2.x5 + u.x3 * A.r3.x5 +
   u.x4 * A.r4.x5 + u.x5 * A.r5.x5 + u.x6 * A.r6.x5 + u.x7 * A.r7.x5 +
   u.x8 * A.r8.x5 + u.x9 * A.r9.x5 + u.x10 * A.r10.x5 + u.x11 * A.r11.x5,
   u.x0 * A.r0.x6 + u.x1 * A.r1.x6 + u.x2 * A.r2.x6 + u.x3 * A.r3.x6 +
   u.x4 * A.r4.x6 + u.x5 * A.r5.x6 + u.x6 * A.r6.x6 + u.x7 * A.r7.x6 +
   u.x8 * A.r8.x6 + u.x9 * A.r9.x6 + u.x10 * A.r10.x6 + u.x11 * A.r11.x6,
   u.x0 * A.r0.x7 + u.x1 * A.r1.x7 + u.x2 * A.r2.x7 + u.x3 * A.r3.x7 +
   u.x4 * A.r4.x7 + u.x5 * A.r5.x7 + u.x6 * A.r6.x7 + u.x7 * A.r7.x7 +
   u.x8 * A.r8.x7 + u.x9 * A.r9.x7 + u.x10 * A.r10.x7 + u.x11 * A.r11.x7,
   u.x0 * A.r0.x8 + u.x1 * A.r1.x8 + u.x2 * A.r2.x8 + u.x3 * A.r3.x8 +
   u.x4 * A.r4.x8 + u.x5 * A.r5.x8 + u.x6 * A.r6.x8 + u.x7 * A.r7.x8 +
   u.x8 * A.r8.x8 + u.x9 * A.r9.x8 + u.x10 * A.r10.x8 + u.x11 * A.r11.x8,
   u.x0 * A.r0.x9 + u.x1 * A.r1.x9 + u.x2 * A.r2.x9 + u.x3 * A.r3.x9 +
   u.x4 * A.r4.x9 + u.x5 * A.r5.x9 + u.x6 * A.r6.x9 + u.x7 * A.r7.x9 +
   u.x8 * A.r8.x9 + u.x9 * A.r9.x9 + u.x10 * A.r10.x9 + u.x11 * A.r11.x9,
   u.x0 * A.r0.x10 + u.x1 * A.r1.x10 + u.x2 * A.r2.x10 + u.x3 * A.r3.x10 +
   u.x4 * A.r4.x10 + u.x5 * A.r5.x10 + u.x6 * A.r6.x10 + u.x7 * A.r7.x10 +
   u.x8 * A.r8.x10 + u.x9 * A.r9.x10 + u.x10 * A.r10.x10 + u.x11 * A.r11.x10,
   u.x0 * A.r0.x11 + u.x1 * A.r1.x11 + u.x2 * A.r2.x11 + u.x3 * A.r3.x11 +
   u.x4 * A.r4.x11 + u.x5 * A.r5.x11 + u.x6 * A.r6.x11 + u.x7 * A.r7.x11 +
   u.x8 * A.r8.x11 + u.x9 * A.r9.x11 + u.x10 * A.r10.x11 + u.x11 * A.r11.x11⟩

/-- Quadratic form xᵀ A x = ⟨x, A x⟩ on ℝ¹². -/
def quadForm12 (A : Mat12) (x : Vec12) : ℝ :=
  dot12 x (mulVec12 A x)

theorem normSq12_nonneg (x : Vec12) : 0 ≤ normSq12 x := by
  unfold normSq12 dot12
  have h0 : 0 ≤ x.x0 * x.x0 := mul_self_nonneg x.x0
  have h1 : 0 ≤ x.x1 * x.x1 := mul_self_nonneg x.x1
  have h2 : 0 ≤ x.x2 * x.x2 := mul_self_nonneg x.x2
  have h3 : 0 ≤ x.x3 * x.x3 := mul_self_nonneg x.x3
  have h4 : 0 ≤ x.x4 * x.x4 := mul_self_nonneg x.x4
  have h5 : 0 ≤ x.x5 * x.x5 := mul_self_nonneg x.x5
  have h6 : 0 ≤ x.x6 * x.x6 := mul_self_nonneg x.x6
  have h7 : 0 ≤ x.x7 * x.x7 := mul_self_nonneg x.x7
  have h8 : 0 ≤ x.x8 * x.x8 := mul_self_nonneg x.x8
  have h9 : 0 ≤ x.x9 * x.x9 := mul_self_nonneg x.x9
  have h10 : 0 ≤ x.x10 * x.x10 := mul_self_nonneg x.x10
  have h11 : 0 ≤ x.x11 * x.x11 := mul_self_nonneg x.x11
  linarith

theorem normSq12_eq_zero_iff (x : Vec12) :
    normSq12 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold normSq12 dot12 at h
    have h0 : 0 ≤ x.x0 * x.x0 := mul_self_nonneg x.x0
    have h1 : 0 ≤ x.x1 * x.x1 := mul_self_nonneg x.x1
    have h2 : 0 ≤ x.x2 * x.x2 := mul_self_nonneg x.x2
    have h3 : 0 ≤ x.x3 * x.x3 := mul_self_nonneg x.x3
    have h4 : 0 ≤ x.x4 * x.x4 := mul_self_nonneg x.x4
    have h5 : 0 ≤ x.x5 * x.x5 := mul_self_nonneg x.x5
    have h6 : 0 ≤ x.x6 * x.x6 := mul_self_nonneg x.x6
    have h7 : 0 ≤ x.x7 * x.x7 := mul_self_nonneg x.x7
    have h8 : 0 ≤ x.x8 * x.x8 := mul_self_nonneg x.x8
    have h9 : 0 ≤ x.x9 * x.x9 := mul_self_nonneg x.x9
    have h10 : 0 ≤ x.x10 * x.x10 := mul_self_nonneg x.x10
    have h11 : 0 ≤ x.x11 * x.x11 := mul_self_nonneg x.x11
    ext
    · change x.x0 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x1 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x2 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x3 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x4 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x5 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x6 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x7 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x8 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x9 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x10 = 0; exact mul_self_eq_zero.mp (by linarith)
    · change x.x11 = 0; exact mul_self_eq_zero.mp (by linarith)
  · intro h
    subst h
    dsimp only [normSq12, dot12, zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5,
      zero_x6, zero_x7, zero_x8, zero_x9, zero_x10, zero_x11]
    ring

/-! ### Rational Enclosure of √3 -/

theorem sq3_gt : (17320508 : ℝ) / 10000000 < sq3 := by
  have h1 : ((17320508 : ℝ) / 10000000) ^ 2 < sq3 ^ 2 := by
    rw [sq3_sq]
    norm_num
  nlinarith [sq3_pos]

theorem sq3_lt : sq3 < (17320509 : ℝ) / 10000000 := by
  have h1 : sq3 ^ 2 < ((17320509 : ℝ) / 10000000) ^ 2 := by
    rw [sq3_sq]
    norm_num
  nlinarith [sq3_pos]

theorem sq3_mul_bounds {y r : ℝ} (h : -r ≤ y ∧ y ≤ r) :
    -(sq3 * r) ≤ sq3 * y ∧ sq3 * y ≤ sq3 * r := by
  constructor <;> nlinarith [sq3_pos, h.1, h.2]

/-! ### Exact ℚ(√3) Matrices and Vectors at the C_{3h} / K_{2,3} Optimum -/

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

/-- First-order shape derivative ∂g/∂ρ|_{x=0, ρ=π/3} = (-15/8, ..., -15/8)ᵀ. -/
def dg_drho : Vec12 := ⟨
  -15/8,
  -15/8,
  -15/8,
  -15/8,
  -15/8,
  -15/8,
  -15/8,
  -15/8,
  -15/8,
  -15/8,
  -15/8,
  -15/8⟩

/-- Second-order directional derivative dᵀ ∇²g_k(0) d = -5√3/8 along the flex direction d. -/
def H0_d_d : Vec12 := ⟨
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8,
  -5 * sq3 / 8⟩

/-- Exact 12 × 12 Jacobian matrix J = ∂g/∂x|_{x=0} of the 12 active contact constraints. -/
def J : Mat12 := ⟨
  ⟨0, 0, 0, -9/16, 15 * sq3 / 32, -3/32, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, -9/16, 15 * sq3 / 32, -3/32, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, -9/16, 15 * sq3 / 32, -3/32⟩,
  ⟨9/16, 15 * sq3 / 32, -3/32, -9/16, -15 * sq3 / 32, 3/32, 0, 0, 0, 0, 0, 0⟩,
  ⟨9/16, -9 * sq3 / 32, -21/32, 0, 0, 0, -9/16, -15 * sq3 / 32, 3/32, 0, 0, 0⟩,
  ⟨9/16, -3 * sq3 / 16, 3/4, 0, 0, 0, 0, 0, 0, -9/16, -15 * sq3 / 32, 3/32⟩,
  ⟨0, 0, 0, 3/32, 15 * sq3 / 32, 9/16, 0, 0, 0, 0, 0, 0⟩,
  ⟨-3/32, 15 * sq3 / 32, 9/16, 3/32, -15 * sq3 / 32, -9/16, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 3/32, 15 * sq3 / 32, 9/16, 0, 0, 0⟩,
  ⟨-3/32, 3 * sq3 / 64, -63/64, 0, 0, 0, 3/32, -15 * sq3 / 32, -9/16, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 3/32, 15 * sq3 / 32, 9/16⟩,
  ⟨-3/32, -33 * sq3 / 64, 27/64, 0, 0, 0, 0, 0, 0, 3/32, -15 * sq3 / 32, -9/16⟩⟩

/-- Exact 12 × 12 Lagrangian Hessian L_xx = ∑_{k=0}^{11} λ_k ∇²g_k(0) over ℚ(√3). -/
def L_xx : Mat12 := ⟨
  ⟨-9 * sq3 / 2, 0, 0, 3 * sq3 / 2, -45/32, 63 * sq3 / 32, 3 * sq3 / 2, -45/32, 63 * sq3 / 32, 3 * sq3 / 2, -45/32, 63 * sq3 / 32⟩,
  ⟨0, 9 * sq3 / 4, 0, 15/8, -21 * sq3 / 32, 45/32, -93/32, 33 * sq3 / 32, -63/32, 33/32, -3 * sq3 / 8, 9/16⟩,
  ⟨0, 0, 9 * sq3 / 4, -21 * sq3 / 16, 45/32, -27 * sq3 / 32, -9 * sq3 / 32, 9/32, -9 * sq3 / 32, 51 * sq3 / 32, -27/16, 9 * sq3 / 8⟩,
  ⟨3 * sq3 / 2, 15/8, -21 * sq3 / 16, -3 * sq3, 0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-45/32, -21 * sq3 / 32, 45/32, 0, 21 * sq3 / 16, -45/16, 0, 0, 0, 0, 0, 0⟩,
  ⟨63 * sq3 / 32, 45/32, -27 * sq3 / 32, 0, -45/16, 27 * sq3 / 16, 0, 0, 0, 0, 0, 0⟩,
  ⟨3 * sq3 / 2, -93/32, -9 * sq3 / 32, 0, 0, 0, -3 * sq3, 0, 0, 0, 0, 0⟩,
  ⟨-45/32, 33 * sq3 / 32, 9/32, 0, 0, 0, 0, 21 * sq3 / 16, -45/16, 0, 0, 0⟩,
  ⟨63 * sq3 / 32, -63/32, -9 * sq3 / 32, 0, 0, 0, 0, -45/16, 27 * sq3 / 16, 0, 0, 0⟩,
  ⟨3 * sq3 / 2, 33/32, 51 * sq3 / 32, 0, 0, 0, 0, 0, 0, -3 * sq3, 0, 0⟩,
  ⟨-45/32, -3 * sq3 / 8, -27/16, 0, 0, 0, 0, 0, 0, 0, 21 * sq3 / 16, -45/16⟩,
  ⟨63 * sq3 / 32, 9/16, 9 * sq3 / 8, 0, 0, 0, 0, 0, 0, 0, -45/16, 27 * sq3 / 16⟩⟩

/-- Exact 12 × 12 Positivstellensatz multiplier matrix K₀ over ℚ(√3). -/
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

/-- Transpose K₀ᵀ of the Positivstellensatz multiplier matrix. -/
def K₀_T : Mat12 := ⟨
  ⟨-26237 * sq3 / 16940, -26237 * sq3 / 16940, -26237 * sq3 / 16940, -49 * sq3 / 484, -49 * sq3 / 484, -49 * sq3 / 484, 28957 * sq3 / 25410, -65 * sq3 / 726, 28957 * sq3 / 25410, -65 * sq3 / 726, 28957 * sq3 / 25410, -65 * sq3 / 726⟩,
  ⟨-41/40, 12/5, -11/8, 181/280, -3/70, -169/280, 87/20, 473/140, -27/20, -1/140, -3, -118/35⟩,
  ⟨151 * sq3 / 120, -7 * sq3 / 60, -137 * sq3 / 120, 157 * sq3 / 840, -5 * sq3 / 12, 193 * sq3 / 840, 11 * sq3 / 20, 157 * sq3 / 140, -49 * sq3 / 20, -9 * sq3 / 4, 19 * sq3 / 10, 79 * sq3 / 70⟩,
  ⟨-3853 * sq3 / 4235, 2171 * sq3 / 25410, -1879 * sq3 / 12705, -2446 * sq3 / 4235, 10613 * sq3 / 25410, 2342 * sq3 / 12705, 12511 * sq3 / 12705, 8927 * sq3 / 12705, 12148 * sq3 / 12705, 8564 * sq3 / 12705, -5639 * sq3 / 12705, -9223 * sq3 / 12705⟩,
  ⟨17729/4235, -103/1210, -69/242, -2962/847, 453/1210, 211/1210, 5653/8470, 2445/1694, 47/1210, -397/1210, -281/242, -1849/1210⟩,
  ⟨-37556 * sq3 / 12705, -307 * sq3 / 3630, 419 * sq3 / 3630, 7577 * sq3 / 2541, -1051 * sq3 / 3630, -65 * sq3 / 726, 74363 * sq3 / 25410, -10261 * sq3 / 5082, -3067 * sq3 / 3630, -2351 * sq3 / 3630, 1289 * sq3 / 3630, 401 * sq3 / 726⟩,
  ⟨-1879 * sq3 / 12705, -3853 * sq3 / 4235, 2171 * sq3 / 25410, 2342 * sq3 / 12705, -2446 * sq3 / 4235, 10613 * sq3 / 25410, -5639 * sq3 / 12705, -9223 * sq3 / 12705, 12511 * sq3 / 12705, 8927 * sq3 / 12705, 12148 * sq3 / 12705, 8564 * sq3 / 12705⟩,
  ⟨-69/242, 17729/4235, -103/1210, 211/1210, -2962/847, 453/1210, -281/242, -1849/1210, 5653/8470, 2445/1694, 47/1210, -397/1210⟩,
  ⟨419 * sq3 / 3630, -37556 * sq3 / 12705, -307 * sq3 / 3630, -65 * sq3 / 726, 7577 * sq3 / 2541, -1051 * sq3 / 3630, 1289 * sq3 / 3630, 401 * sq3 / 726, 74363 * sq3 / 25410, -10261 * sq3 / 5082, -3067 * sq3 / 3630, -2351 * sq3 / 3630⟩,
  ⟨2171 * sq3 / 25410, -1879 * sq3 / 12705, -3853 * sq3 / 4235, 10613 * sq3 / 25410, 2342 * sq3 / 12705, -2446 * sq3 / 4235, 12148 * sq3 / 12705, 8564 * sq3 / 12705, -5639 * sq3 / 12705, -9223 * sq3 / 12705, 12511 * sq3 / 12705, 8927 * sq3 / 12705⟩,
  ⟨-103/1210, -69/242, 17729/4235, 453/1210, 211/1210, -2962/847, 47/1210, -397/1210, -281/242, -1849/1210, 5653/8470, 2445/1694⟩,
  ⟨-307 * sq3 / 3630, 419 * sq3 / 3630, -37556 * sq3 / 12705, -1051 * sq3 / 3630, -65 * sq3 / 726, 7577 * sq3 / 2541, -3067 * sq3 / 3630, -2351 * sq3 / 3630, 1289 * sq3 / 3630, 401 * sq3 / 726, 74363 * sq3 / 25410, -10261 * sq3 / 5082⟩⟩

/-- Third-order directional derivatives (D³_{d,d}ᵀ)_{j,k} = dᵀ (∂∇²g_k(0)/∂x_j) d. -/
def D3_d_d_T : Mat12 := ⟨
  ⟨0, 0, 0, 3/8, 3/8, 3/8, 0, 1/2, 0, 1/2, 0, 1/2⟩,
  ⟨0, 0, 0, -1 * sq3 / 8, 1 * sq3 / 4, -1 * sq3 / 8, 0, -sq3, 0, -1 * sq3 / 4, 0, 5 * sq3 / 4⟩,
  ⟨0, 0, 0, 3/8, 0, -3/8, 0, -3/2, 0, 9/4, 0, -3/4⟩,
  ⟨-3/8, 0, 0, -3/8, 0, 0, -1/2, -1/2, 0, 0, 0, 0⟩,
  ⟨-19 * sq3 / 32, 0, 0, 19 * sq3 / 32, 0, 0, -19 * sq3 / 32, 19 * sq3 / 32, 0, 0, 0, 0⟩,
  ⟨1/2, 0, 0, -1/2, 0, 0, 3/8, -3/8, 0, 0, 0, 0⟩,
  ⟨0, -3/8, 0, 0, -3/8, 0, 0, 0, -1/2, -1/2, 0, 0⟩,
  ⟨0, -19 * sq3 / 32, 0, 0, 19 * sq3 / 32, 0, 0, 0, -19 * sq3 / 32, 19 * sq3 / 32, 0, 0⟩,
  ⟨0, 1/2, 0, 0, -1/2, 0, 0, 0, 3/8, -3/8, 0, 0⟩,
  ⟨0, 0, -3/8, 0, 0, -3/8, 0, 0, 0, 0, -1/2, -1/2⟩,
  ⟨0, 0, -19 * sq3 / 32, 0, 0, 19 * sq3 / 32, 0, 0, 0, 0, -19 * sq3 / 32, 19 * sq3 / 32⟩,
  ⟨0, 0, 1/2, 0, 0, -1/2, 0, 0, 0, 0, 3/8, -3/8⟩⟩

/-- Exact ℓ₁-norm ∑_{j=0}^{11} |K₀_{k,j}| of each row k of K₀ in ℚ(√3). -/
def K₀_row_l1 : Vec12 := ⟨
  189103/33880 + 240761 * sq3 / 33880,
  29461/4235 + 151561 * sq3 / 25410,
  200961/33880 + 142085 * sq3 / 20328,
  158973/33880 + 44617 * sq3 / 9240,
  34631/8470 + 779 * sq3 / 154,
  22503/4840 + 45013 * sq3 / 9240,
  105323/16940 + 416767 * sq3 / 50820,
  16161/2420 + 30181 * sq3 / 4620,
  54503/16940 + 102665 * sq3 / 10164,
  11203/3388 + 7079 * sq3 / 924,
  41227/8470 + 242687 * sq3 / 25410,
  56503/8470 + 15107 * sq3 / 2310⟩

/-! ### Kernel-Verified First-, Second-, and Third-Order Identities -/

/-- Strict complementarity: every Lagrange multiplier satisfies λ_k ≥ 1 > 0. -/
theorem lambda_pos : Vec12.Nonneg lam := by
  unfold Vec12.Nonneg lam
  norm_num

/-- The flex nullvector d has squared Euclidean norm ‖d‖₂² = 11. -/
theorem d_flex_norm_sq : normSq12 d_flex = 11 := by
  dsimp only [normSq12, dot12, d_flex]
  linear_combination (1 / 3) * sq3_sq

/-- Right nullspace theorem: J d_flex = 0 (rank 11 flex direction). -/
theorem jacobian_right_null : mulVec12 J d_flex = 0 := by
  ext
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x0]; linear_combination (5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x1]; linear_combination (5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x2]; linear_combination (5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x3]; linear_combination (-5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x4]; linear_combination (-5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x5]; linear_combination (-5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x6]; linear_combination (5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x7]; linear_combination (-5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x8]; linear_combination (5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x9]; linear_combination (-5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x10]; linear_combination (5 / 32) * sq3_sq
  · dsimp only [mulVec12, dot12, J, d_flex, zero_x11]; linear_combination (-5 / 32) * sq3_sq

/-- Left nullspace theorem: Jᵀ λ = 0. -/
theorem jacobian_left_null : mulVecTranspose12 J lam = 0 := by
  ext <;> {
    dsimp only [mulVecTranspose12, J, lam, zero_x0, zero_x1, zero_x2, zero_x3, zero_x4,
      zero_x5, zero_x6, zero_x7, zero_x8, zero_x9, zero_x10, zero_x11]
    ring
  }

/-- First-order Lagrangian stationarity: λᵀ (J x) = 0 identically for all x ∈ ℝ¹². -/
theorem first_order_lagrangian_stationarity (x : Vec12) :
    dot12 lam (mulVec12 J x) = 0 := by
  dsimp only [dot12, mulVec12, J, lam]
  ring

/-- Exact first-order shape slope: -⟨λ, ∂g/∂ρ⟩ = 315 / 4 = 78.75 > 0. -/
theorem shape_slope_exact : -dot12 lam dg_drho = 315 / 4 := by
  dsimp only [dot12, lam, dg_drho]
  ring

theorem shape_slope_pos : -dot12 lam dg_drho > 0 := by
  rw [shape_slope_exact]
  norm_num

/-- Exact second-order flex curvature: -dᵀ L_xx d = 105√3 / 4 > 0
    (so the unit-normalized flex curvature is κ = -dᵀ L_xx d / ‖d‖₂² = 105√3 / 44 > 0). -/
theorem flex_curvature_exact : -quadForm12 L_xx d_flex = 105 * sq3 / 4 := by
  dsimp only [quadForm12, mulVec12, dot12, L_xx, d_flex]
  linear_combination (-7 * sq3 / 16) * sq3_sq

theorem flex_curvature_pos : -quadForm12 L_xx d_flex > 0 := by
  rw [flex_curvature_exact]
  linarith [sq3_pos]

/-! ### Orthogonal Decomposition ℝ¹² = ℝ d_flex ⊕ d_flex^⊥ -/

/-- Orthogonal projection residual e_⊥(x) = x - (⟨d, x⟩ / 11) d ∈ d^⊥. -/
def e_perp (x : Vec12) : Vec12 :=
  let c := dot12 d_flex x / 11
  ⟨x.x0 - c * d_flex.x0, x.x1 - c * d_flex.x1, x.x2 - c * d_flex.x2, x.x3 - c * d_flex.x3,
   x.x4 - c * d_flex.x4, x.x5 - c * d_flex.x5, x.x6 - c * d_flex.x6, x.x7 - c * d_flex.x7,
   x.x8 - c * d_flex.x8, x.x9 - c * d_flex.x9, x.x10 - c * d_flex.x10, x.x11 - c * d_flex.x11⟩

/-- Squared norm of the orthogonal component ‖e_⊥(x)‖₂² = ‖x‖₂² - ⟨d, x⟩² / 11. -/
def normSq_perp (x : Vec12) : ℝ :=
  normSq12 x - (dot12 d_flex x) ^ 2 / (Nat.cast 11 : ℝ)

/-- Squared coordinate along the unit flex direction s_x² = ⟨d, x⟩² / 11. -/
def s_flex_sq (x : Vec12) : ℝ :=
  (dot12 d_flex x) ^ 2 / (Nat.cast 11 : ℝ)

theorem dot12_d_flex_e_perp (x : Vec12) :
    dot12 d_flex (e_perp x) = 0 := by
  dsimp only [dot12, e_perp, d_flex]
  linear_combination (-(6 * x.x0 + x.x10 * sq3 - 3 * x.x11 + 3 * x.x3 + x.x4 * sq3 -
    3 * x.x5 + 3 * x.x6 + x.x7 * sq3 - 3 * x.x8 + 3 * x.x9) / 99) * sq3_sq

theorem normSq_perp_eq_normSq12_e_perp (x : Vec12) :
    normSq_perp x = normSq12 (e_perp x) := by
  dsimp only [normSq_perp, normSq12, dot12, e_perp, d_flex]
  linear_combination (-(6 * x.x0 + x.x10 * sq3 - 3 * x.x11 + 3 * x.x3 + x.x4 * sq3 -
    3 * x.x5 + 3 * x.x6 + x.x7 * sq3 - 3 * x.x8 + 3 * x.x9) ^ 2 / 3267) * sq3_sq

theorem normSq_perp_nonneg (x : Vec12) : 0 ≤ normSq_perp x := by
  rw [normSq_perp_eq_normSq12_e_perp]
  exact normSq12_nonneg (e_perp x)

theorem s_flex_sq_nonneg (x : Vec12) : 0 ≤ s_flex_sq x := by
  unfold s_flex_sq
  positivity

theorem s_flex_sq_add_normSq_perp (x : Vec12) :
    s_flex_sq x + normSq_perp x = normSq12 x := by
  unfold s_flex_sq normSq_perp
  ring

/-! ### Exact Positivstellensatz Quadratic & Cubic Identities -/

/-- **Exact 12-Variable Positivstellensatz Quadratic Identity**:
    For every perturbation vector x ∈ ℝ¹², the degree-2 form of Λ(x)ᵀ g(x) = (λ - K₀ x)ᵀ g(x)
    diagonalizes identically into the flex component s_x² = ⟨d, x⟩² / 11 and the orthogonal
    component ‖e_⊥(x)‖₂² = ‖x‖₂² - ⟨d, x⟩² / 11 with zero cross-term:
      1/2 xᵀ L_xx x - (J x)ᵀ (K₀ x) = -(105√3 / 88) (s_x² + (11 / 5) ‖e_⊥(x)‖₂²). -/
theorem positivstellensatz_quadratic_identity (x : Vec12) :
    (1 / 2) * quadForm12 L_xx x - dot12 (mulVec12 J x) (mulVec12 K₀ x) =
      -(105 * sq3 / 88) * (s_flex_sq x + (11 / 5) * normSq_perp x) := by
  dsimp only [quadForm12, mulVec12, dot12, s_flex_sq, normSq_perp, normSq12, L_xx, J, K₀, d_flex]
  linear_combination (-7*sq3*x.x10^2/484 - 7*sq3*x.x10*x.x4/242 - 7*sq3*x.x10*x.x7/242 - 7*sq3*x.x4^2/484 - 7*sq3*x.x4*x.x7/242 - 7*sq3*x.x7^2/484 - 551*x.x0*x.x10/7744 - 551*x.x0*x.x4/7744 - 551*x.x0*x.x7/7744 - 3*x.x1*x.x11/32 - 5*x.x1*x.x3/16 - 15*x.x1*x.x5/64 + 31*x.x1*x.x6/64 + 21*x.x1*x.x8/64 - 11*x.x1*x.x9/64 + 2137*x.x10*x.x11/3872 + 9*x.x10*x.x2/32 - 245*x.x10*x.x3/3872 + 161*x.x10*x.x5/1936 - 245*x.x10*x.x6/3872 + 161*x.x10*x.x8/1936 - 245*x.x10*x.x9/3872 + 161*x.x11*x.x4/1936 + 161*x.x11*x.x7/1936 - 15*x.x2*x.x4/64 - 3*x.x2*x.x7/64 - 245*x.x3*x.x4/3872 - 245*x.x3*x.x7/3872 + 2137*x.x4*x.x5/3872 - 245*x.x4*x.x6/3872 + 161*x.x4*x.x8/1936 - 245*x.x4*x.x9/3872 + 161*x.x5*x.x7/1936 - 245*x.x6*x.x7/3872 + 2137*x.x7*x.x8/3872 - 245*x.x7*x.x9/3872) * sq3_sq

/-- The degree-2 Positivstellensatz form is strictly negative definite on ℝ¹² \ {0}. -/
theorem positivstellensatz_quadratic_nonpos (x : Vec12) :
    (1 / 2) * quadForm12 L_xx x - dot12 (mulVec12 J x) (mulVec12 K₀ x) ≤ 0 := by
  rw [positivstellensatz_quadratic_identity]
  have hs : 0 ≤ s_flex_sq x := s_flex_sq_nonneg x
  have hp : 0 ≤ normSq_perp x := normSq_perp_nonneg x
  nlinarith [sq3_pos]

theorem positivstellensatz_quadratic_eq_zero_iff (x : Vec12) :
    (1 / 2) * quadForm12 L_xx x - dot12 (mulVec12 J x) (mulVec12 K₀ x) = 0 ↔ x = 0 := by
  rw [positivstellensatz_quadratic_identity]
  constructor
  · intro h
    have hs : 0 ≤ s_flex_sq x := s_flex_sq_nonneg x
    have hp : 0 ≤ normSq_perp x := normSq_perp_nonneg x
    have hsum : s_flex_sq x + (11 / 5) * normSq_perp x = 0 := by
      nlinarith [sq3_pos, h]
    have hnorm : normSq12 x = 0 := by
      have hdecomp := s_flex_sq_add_normSq_perp x
      linarith
    exact (normSq12_eq_zero_iff x).mp hnorm
  · intro h
    subst h
    dsimp only [s_flex_sq, normSq_perp, normSq12, dot12, d_flex,
      zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5,
      zero_x6, zero_x7, zero_x8, zero_x9, zero_x10, zero_x11]
    ring

/-- Cubic directional derivative vector (dᵀ C^(0) d, ..., dᵀ C^(11) d) along the flex nullvector d:
    (cubicFlexVec)_j = 1/6 ⟨λ, (D³_{d,d}ᵀ)_j⟩ - 1/2 ⟨(K₀ᵀ)_j, H₀_{d,d}⟩. -/
def cubicFlexVec : Vec12 :=
  ⟨(1 / 6) * dot12 lam D3_d_d_T.r0 - (1 / 2) * dot12 K₀_T.r0 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r1 - (1 / 2) * dot12 K₀_T.r1 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r2 - (1 / 2) * dot12 K₀_T.r2 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r3 - (1 / 2) * dot12 K₀_T.r3 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r4 - (1 / 2) * dot12 K₀_T.r4 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r5 - (1 / 2) * dot12 K₀_T.r5 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r6 - (1 / 2) * dot12 K₀_T.r6 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r7 - (1 / 2) * dot12 K₀_T.r7 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r8 - (1 / 2) * dot12 K₀_T.r8 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r9 - (1 / 2) * dot12 K₀_T.r9 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r10 - (1 / 2) * dot12 K₀_T.r10 H0_d_d,
   (1 / 6) * dot12 lam D3_d_d_T.r11 - (1 / 2) * dot12 K₀_T.r11 H0_d_d⟩

/-- **Exact Cubic Flex Cancellation Theorem**:
    Every component j ∈ {0, ..., 11} of `cubicFlexVec` vanishes identically in ℚ(√3). -/
theorem cubic_flex_cancellation : cubicFlexVec = 0 := by
  ext
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x0]; linear_combination (-9 / 16) * sq3_sq
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x1]; ring
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x2]; ring
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x3]; linear_combination (3 / 8) * sq3_sq
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x4]; ring
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x5]; ring
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x6]; linear_combination (3 / 8) * sq3_sq
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x7]; ring
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x8]; ring
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x9]; linear_combination (3 / 8) * sq3_sq
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x10]; ring
  · dsimp only [cubicFlexVec, dot12, lam, D3_d_d_T, K₀_T, H0_d_d, zero_x11]; ring

/-! ### Positivity of Multipliers Λ(x) = λ - K₀ x on [-3.00°, 3.00°]¹² and [-2.65°, 2.65°]¹² -/

/-- The linear Positivstellensatz multiplier vector Λ(x) = λ - K₀ x. -/
def Lambda (x : Vec12) : Vec12 :=
  let kx := mulVec12 K₀ x
  ⟨lam.x0 - kx.x0, lam.x1 - kx.x1, lam.x2 - kx.x2, lam.x3 - kx.x3,
   lam.x4 - kx.x4, lam.x5 - kx.x5, lam.x6 - kx.x6, lam.x7 - kx.x7,
   lam.x8 - kx.x8, lam.x9 - kx.x9, lam.x10 - kx.x10, lam.x11 - kx.x11⟩

/-- Exact row-wise Hölder bound: for any x ∈ [-r, r]¹², (K₀ x)_k ≤ (∑_j |K₀_{k,j}|) r. -/
theorem mulVec12_K0_le_row_l1 (x : Vec12) (r : ℝ) (hx : Vec12.InCube x r) :
    (mulVec12 K₀ x).x0 ≤ K₀_row_l1.x0 * r ∧
    (mulVec12 K₀ x).x1 ≤ K₀_row_l1.x1 * r ∧
    (mulVec12 K₀ x).x2 ≤ K₀_row_l1.x2 * r ∧
    (mulVec12 K₀ x).x3 ≤ K₀_row_l1.x3 * r ∧
    (mulVec12 K₀ x).x4 ≤ K₀_row_l1.x4 * r ∧
    (mulVec12 K₀ x).x5 ≤ K₀_row_l1.x5 * r ∧
    (mulVec12 K₀ x).x6 ≤ K₀_row_l1.x6 * r ∧
    (mulVec12 K₀ x).x7 ≤ K₀_row_l1.x7 * r ∧
    (mulVec12 K₀ x).x8 ≤ K₀_row_l1.x8 * r ∧
    (mulVec12 K₀ x).x9 ≤ K₀_row_l1.x9 * r ∧
    (mulVec12 K₀ x).x10 ≤ K₀_row_l1.x10 * r ∧
    (mulVec12 K₀ x).x11 ≤ K₀_row_l1.x11 * r := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hs0 := sq3_mul_bounds h0; have hs2 := sq3_mul_bounds h2
  have hs3 := sq3_mul_bounds h3; have hs5 := sq3_mul_bounds h5
  have hs6 := sq3_mul_bounds h6; have hs8 := sq3_mul_bounds h8
  have hs9 := sq3_mul_bounds h9; have hs11 := sq3_mul_bounds h11
  dsimp only [mulVec12, dot12, K₀, K₀_row_l1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hs0.1, h1.1, hs2.2, hs3.1, h4.2, hs5.1, hs6.1, h7.1, hs8.2, hs9.2, h10.1, hs11.1]
  · linarith [hs0.1, h1.2, hs2.1, hs3.2, h4.1, hs5.1, hs6.1, h7.2, hs8.1, hs9.1, h10.1, hs11.2]
  · linarith [hs0.1, h1.1, hs2.1, hs3.1, h4.1, hs5.2, hs6.2, h7.1, hs8.1, hs9.1, h10.2, hs11.1]
  · linarith [hs0.1, h1.2, hs2.2, hs3.1, h4.1, hs5.2, hs6.2, h7.2, hs8.1, hs9.2, h10.2, hs11.1]
  · linarith [hs0.1, h1.1, hs2.1, hs3.2, h4.2, hs5.1, hs6.1, h7.1, hs8.2, hs9.2, h10.2, hs11.1]
  · linarith [hs0.1, h1.1, hs2.2, hs3.2, h4.2, hs5.1, hs6.2, h7.2, hs8.1, hs9.1, h10.1, hs11.2]
  · linarith [hs0.2, h1.2, hs2.2, hs3.2, h4.2, hs5.2, hs6.1, h7.1, hs8.2, hs9.2, h10.2, hs11.1]
  · linarith [hs0.1, h1.2, hs2.2, hs3.2, h4.2, hs5.1, hs6.1, h7.1, hs8.2, hs9.2, h10.1, hs11.1]
  · linarith [hs0.2, h1.1, hs2.1, hs3.2, h4.2, hs5.1, hs6.2, h7.2, hs8.2, hs9.1, h10.1, hs11.2]
  · linarith [hs0.1, h1.1, hs2.1, hs3.2, h4.1, hs5.1, hs6.2, h7.2, hs8.1, hs9.1, h10.1, hs11.2]
  · linarith [hs0.2, h1.1, hs2.2, hs3.1, h4.1, hs5.2, hs6.2, h7.2, hs8.1, hs9.2, h10.2, hs11.2]
  · linarith [hs0.1, h1.1, hs2.2, hs3.1, h4.1, hs5.2, hs6.2, h7.1, hs8.1, hs9.2, h10.2, hs11.1]

/-- Upper bound 0.05235988 rad > 3.00° × (π / 180) ≈ 0.05235987756 rad. -/
def rad_3deg_ub : ℝ := (Nat.cast 5235988 : ℝ) / (Nat.cast 100000000 : ℝ)

/-- Upper bound 0.04625123 rad > 2.65° × (π / 180) ≈ 0.04625122518 rad. -/
def rad_2p65deg_ub : ℝ := 4625123 / 100000000

/-- **Multiplier Positivity on [-3.00°, 3.00°]¹²**:
    For every x ∈ [-rad_3deg_ub, rad_3deg_ub]¹², every component of Λ(x) = λ - K₀ x
    satisfies Λ_k(x) ≥ 0.055536 > 0. -/
theorem multiplier_pos_on_cube_3deg (x : Vec12) (hx : Vec12.InCube x rad_3deg_ub) :
    55536 / 1000000 ≤ (Lambda x).x0 ∧
    55536 / 1000000 ≤ (Lambda x).x1 ∧
    55536 / 1000000 ≤ (Lambda x).x2 ∧
    55536 / 1000000 ≤ (Lambda x).x3 ∧
    55536 / 1000000 ≤ (Lambda x).x4 ∧
    55536 / 1000000 ≤ (Lambda x).x5 ∧
    55536 / 1000000 ≤ (Lambda x).x6 ∧
    55536 / 1000000 ≤ (Lambda x).x7 ∧
    55536 / 1000000 ≤ (Lambda x).x8 ∧
    55536 / 1000000 ≤ (Lambda x).x9 ∧
    55536 / 1000000 ≤ (Lambda x).x10 ∧
    55536 / 1000000 ≤ (Lambda x).x11 := by
  rcases mulVec12_K0_le_row_l1 x rad_3deg_ub hx with
    ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
  have hsq := sq3_lt
  dsimp only [Lambda, lam, K₀_row_l1, rad_3deg_ub] at *
  refine ⟨by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩

theorem multiplier_nonneg_on_cube_3deg (x : Vec12) (hx : Vec12.InCube x rad_3deg_ub) :
    Vec12.Nonneg (Lambda x) := by
  rcases multiplier_pos_on_cube_3deg x hx with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  unfold Vec12.Nonneg
  refine ⟨by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩

/-- **Multiplier Positivity on [-2.65°, 2.65°]¹²**:
    For every x ∈ [-rad_2p65deg_ub, rad_2p65deg_ub]¹², every component of Λ(x) = λ - K₀ x
    satisfies Λ_k(x) ≥ 0.165723 > 0. -/
theorem multiplier_pos_on_cube_2p65deg (x : Vec12) (hx : Vec12.InCube x rad_2p65deg_ub) :
    165723 / 1000000 ≤ (Lambda x).x0 ∧
    165723 / 1000000 ≤ (Lambda x).x1 ∧
    165723 / 1000000 ≤ (Lambda x).x2 ∧
    165723 / 1000000 ≤ (Lambda x).x3 ∧
    165723 / 1000000 ≤ (Lambda x).x4 ∧
    165723 / 1000000 ≤ (Lambda x).x5 ∧
    165723 / 1000000 ≤ (Lambda x).x6 ∧
    165723 / 1000000 ≤ (Lambda x).x7 ∧
    165723 / 1000000 ≤ (Lambda x).x8 ∧
    165723 / 1000000 ≤ (Lambda x).x9 ∧
    165723 / 1000000 ≤ (Lambda x).x10 ∧
    165723 / 1000000 ≤ (Lambda x).x11 := by
  rcases mulVec12_K0_le_row_l1 x rad_2p65deg_ub hx with
    ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
  have hsq := sq3_lt
  dsimp only [Lambda, lam, K₀_row_l1, rad_2p65deg_ub] at *
  refine ⟨by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩

theorem multiplier_nonneg_on_cube_2p65deg (x : Vec12) (hx : Vec12.InCube x rad_2p65deg_ub) :
    Vec12.Nonneg (Lambda x) := by
  rcases multiplier_pos_on_cube_2p65deg x hx with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩

/-- If u ≥ 0 and v ≥ 0 componentwise in ℝ¹², then ⟨u, v⟩ ≥ 0. -/
theorem dot12_nonneg_of_nonneg (u v : Vec12)
    (hu : Vec12.Nonneg u) (hv : Vec12.Nonneg v) :
    0 ≤ dot12 u v := by
  rcases hu with ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩
  rcases hv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩
  unfold dot12
  have h0 : 0 ≤ u.x0 * v.x0 := mul_nonneg u0 v0
  have h1 : 0 ≤ u.x1 * v.x1 := mul_nonneg u1 v1
  have h2 : 0 ≤ u.x2 * v.x2 := mul_nonneg u2 v2
  have h3 : 0 ≤ u.x3 * v.x3 := mul_nonneg u3 v3
  have h4 : 0 ≤ u.x4 * v.x4 := mul_nonneg u4 v4
  have h5 : 0 ≤ u.x5 * v.x5 := mul_nonneg u5 v5
  have h6 : 0 ≤ u.x6 * v.x6 := mul_nonneg u6 v6
  have h7 : 0 ≤ u.x7 * v.x7 := mul_nonneg u7 v7
  have h8 : 0 ≤ u.x8 * v.x8 := mul_nonneg u8 v8
  have h9 : 0 ≤ u.x9 * v.x9 := mul_nonneg u9 v9
  have h10 : 0 ≤ u.x10 * v.x10 := mul_nonneg u10 v10
  have h11 : 0 ≤ u.x11 * v.x11 := mul_nonneg u11 v11
  linarith

/-! ### Positive Definiteness of the 2 × 2 Positivstellensatz Comparison Matrix M -/

/-- Entries of the certified 2 × 2 Positivstellensatz matrix M on [-3.00°, 3.00°]¹². -/
def M11_3deg : ℝ := (Nat.cast 1756958 : ℝ) / (Nat.cast 1000000 : ℝ)
def M22_3deg : ℝ := (Nat.cast 1145710 : ℝ) / (Nat.cast 1000000 : ℝ)
def M12_3deg : ℝ := (Nat.cast 1317937 : ℝ) / (Nat.cast 1000000 : ℝ)

/-- Entries of the certified 2 × 2 Positivstellensatz matrix M on [-2.65°, 2.65°]¹². -/
def M11_2p65deg : ℝ := 1829890 / 1000000
def M22_2p65deg : ℝ := 1707839 / 1000000
def M12_2p65deg : ℝ := 1092511 / 1000000

theorem det2_M_3deg_pos :
    M11_3deg * M22_3deg - M12_3deg ^ 2 ≥ 276006 / 1000000 := by
  unfold M11_3deg M22_3deg M12_3deg
  norm_num

theorem det2_M_2p65deg_pos :
    M11_2p65deg * M22_2p65deg - M12_2p65deg ^ 2 ≥ 1931577 / 1000000 := by
  unfold M11_2p65deg M22_2p65deg M12_2p65deg
  norm_num

/-- **Strict Positive Definiteness of M on [-3.00°, 3.00°]¹²**:
    By completing the square, for any u, v ∈ ℝ,
      M₁₁ u² - 2 M₁₂ u v + M₂₂ v² = M₁₁ (u - (M₁₂/M₁₁) v)² + ((M₁₁ M₂₂ - M₁₂²)/M₁₁) v² ≥ 0,
    and it equals 0 iff u = 0 ∧ v = 0. -/
theorem positivstellensatz_M_3deg_square_completion (u v : ℝ) :
    M11_3deg * u ^ 2 - 2 * M12_3deg * u * v + M22_3deg * v ^ 2 =
      M11_3deg * (u - (M12_3deg / M11_3deg) * v) ^ 2 +
      ((M11_3deg * M22_3deg - M12_3deg ^ 2) / M11_3deg) * v ^ 2 := by
  unfold M11_3deg M22_3deg M12_3deg
  ring

theorem positivstellensatz_M_3deg_nonneg (u v : ℝ) :
    0 ≤ M11_3deg * u ^ 2 - 2 * M12_3deg * u * v + M22_3deg * v ^ 2 := by
  rw [positivstellensatz_M_3deg_square_completion]
  unfold M11_3deg M22_3deg M12_3deg
  positivity

theorem positivstellensatz_M_2p65deg_square_completion (u v : ℝ) :
    M11_2p65deg * u ^ 2 - 2 * M12_2p65deg * u * v + M22_2p65deg * v ^ 2 =
      M11_2p65deg * (u - (M12_2p65deg / M11_2p65deg) * v) ^ 2 +
      ((M11_2p65deg * M22_2p65deg - M12_2p65deg ^ 2) / M11_2p65deg) * v ^ 2 := by
  unfold M11_2p65deg M22_2p65deg M12_2p65deg
  ring

theorem positivstellensatz_M_2p65deg_nonneg (u v : ℝ) :
    0 ≤ M11_2p65deg * u ^ 2 - 2 * M12_2p65deg * u * v + M22_2p65deg * v ^ 2 := by
  rw [positivstellensatz_M_2p65deg_square_completion]
  unfold M11_2p65deg M22_2p65deg M12_2p65deg
  positivity

/-- **Main Layer 2 Local Uniqueness & Sharp Bound Theorem**:
    Suppose x ∈ [-rad_3deg_ub, rad_3deg_ub]¹² and Δρ ≥ 0, and suppose g : Vec12 satisfies:
    1. Contact feasibility: g ≥ 0 componentwise;
    2. Certified Taylor-Positivstellensatz upper bound:
         ⟨Λ(x), g⟩ ≤ -(315 / 4) * Δρ - 1/2 * (M₁₁ s_x² - 2 M₁₂ |s_x| ‖e_⊥‖₂ + M₂₂ ‖e_⊥‖₂²)
       for s_x² = s_flex_sq x and ‖e_⊥‖₂² = normSq_perp x.
    Then Δρ = 0 and x = 0 (local uniqueness at Δρ = 0, and impossibility of any feasible
    packing with Δρ > 0). -/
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
    Δρ = 0 ∧ x = 0 := by
  have hLam : Vec12.Nonneg (Lambda x) := multiplier_nonneg_on_cube_3deg x hx
  have hdot : 0 ≤ dot12 (Lambda x) g := dot12_nonneg_of_nonneg (Lambda x) g hLam hg
  have hM := positivstellensatz_M_3deg_square_completion s_abs e_norm
  have hsq1 : 0 ≤ (s_abs - (M12_3deg / M11_3deg) * e_norm) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ e_norm ^ 2 := sq_nonneg _
  unfold M11_3deg M22_3deg M12_3deg at hM hub
  unfold M11_3deg M12_3deg at hsq1
  have hρ_zero : Δρ = 0 := by linarith
  have he_sq_zero : e_norm ^ 2 = 0 := by linarith
  have he_zero : e_norm = 0 := sq_eq_zero_iff.mp he_sq_zero
  have hs_sq_zero : s_abs ^ 2 = 0 := by
    have hs_nonneg : 0 ≤ s_abs ^ 2 := sq_nonneg s_abs
    rw [he_zero] at hub
    linarith
  have hnorm : normSq12 x = 0 := by
    have hdecomp := s_flex_sq_add_normSq_perp x
    linarith [hs, he, hs_sq_zero, he_sq_zero, hdecomp]
  exact ⟨hρ_zero, (normSq12_eq_zero_iff x).mp hnorm⟩

/-- **Layer 2 Local Uniqueness & Sharp Bound on the 2.65° Collar Cube**:
    Analogue of `local_uniqueness_from_positivstellensatz` on `[-rad_2p65deg_ub, rad_2p65deg_ub]¹²`
    using the tighter comparison matrix `(M11_2p65deg, M12_2p65deg, M22_2p65deg)`. -/
theorem local_uniqueness_from_positivstellensatz_2p65deg
    (x g : Vec12) (Δρ s_abs e_norm : ℝ)
    (hx : Vec12.InCube x rad_2p65deg_ub)
    (hρ : 0 ≤ Δρ)
    (hg : Vec12.Nonneg g)
    (hs : s_abs ^ 2 = s_flex_sq x)
    (he : e_norm ^ 2 = normSq_perp x)
    (hub : dot12 (Lambda x) g ≤
      -(315 / 4) * Δρ -
        (1 / 2) * (M11_2p65deg * s_abs ^ 2 - 2 * M12_2p65deg * s_abs * e_norm + M22_2p65deg * e_norm ^ 2)) :
    Δρ = 0 ∧ x = 0 := by
  have hLam : Vec12.Nonneg (Lambda x) := multiplier_nonneg_on_cube_2p65deg x hx
  have hdot : 0 ≤ dot12 (Lambda x) g := dot12_nonneg_of_nonneg (Lambda x) g hLam hg
  have hM := positivstellensatz_M_2p65deg_square_completion s_abs e_norm
  have hsq1 : 0 ≤ (s_abs - (M12_2p65deg / M11_2p65deg) * e_norm) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ e_norm ^ 2 := sq_nonneg _
  unfold M11_2p65deg M22_2p65deg M12_2p65deg at hM hub
  unfold M11_2p65deg M12_2p65deg at hsq1
  have hρ_zero : Δρ = 0 := by linarith
  have he_sq_zero : e_norm ^ 2 = 0 := by linarith
  have he_zero : e_norm = 0 := sq_eq_zero_iff.mp he_sq_zero
  have hs_sq_zero : s_abs ^ 2 = 0 := by
    have hs_nonneg : 0 ≤ s_abs ^ 2 := sq_nonneg s_abs
    rw [he_zero] at hub
    linarith
  have hnorm : normSq12 x = 0 := by
    have hdecomp := s_flex_sq_add_normSq_perp x
    linarith [hs, he, hs_sq_zero, he_sq_zero, hdecomp]
  exact ⟨hρ_zero, (normSq12_eq_zero_iff x).mp hnorm⟩

/-! ### Stage-2 Spin Bridge: Exact North+South Paired Gradient Cancellations -/

/-- Paired N+S constraint gradient p_{1,m}(x) = (J x)_m + (J x)_{3+m} for m ∈ {0, 1, 2}.
    Notice that the linear dependence on both b_m and the spin c_m cancels identically! -/
theorem stage2_paired_gradient_p1_m0 (x : Vec12) :
    (mulVec12 J x).x0 + (mulVec12 J x).x3 =
      (9 / 16) * x.x0 + (15 * sq3 / 32) * x.x1 - (3 / 32) * x.x2 - (9 / 8) * x.x3 := by
  dsimp only [mulVec12, dot12, J]
  ring

theorem stage2_paired_gradient_p1_m1 (x : Vec12) :
    (mulVec12 J x).x1 + (mulVec12 J x).x4 =
      (9 / 16) * x.x0 - (9 * sq3 / 32) * x.x1 - (21 / 32) * x.x2 - (9 / 8) * x.x6 := by
  dsimp only [mulVec12, dot12, J]
  ring

theorem stage2_paired_gradient_p1_m2 (x : Vec12) :
    (mulVec12 J x).x2 + (mulVec12 J x).x5 =
      (9 / 16) * x.x0 - (3 * sq3 / 16) * x.x1 + (3 / 4) * x.x2 - (9 / 8) * x.x9 := by
  dsimp only [mulVec12, dot12, J]
  ring

/-- Paired E_m-on-N+S constraint gradient p_{2,m}(x) = (J x)_{6+2m} + (J x)_{7+2m} for m ∈ {0, 1, 2}.
    Again, the linear dependence on both b_m and the spin c_m cancels identically! -/
theorem stage2_paired_gradient_p2_m0 (x : Vec12) :
    (mulVec12 J x).x6 + (mulVec12 J x).x7 =
      -(3 / 32) * x.x0 + (15 * sq3 / 32) * x.x1 + (9 / 16) * x.x2 + (3 / 16) * x.x3 := by
  dsimp only [mulVec12, dot12, J]
  ring

theorem stage2_paired_gradient_p2_m1 (x : Vec12) :
    (mulVec12 J x).x8 + (mulVec12 J x).x9 =
      -(3 / 32) * x.x0 + (3 * sq3 / 64) * x.x1 - (63 / 64) * x.x2 + (3 / 16) * x.x6 := by
  dsimp only [mulVec12, dot12, J]
  ring

theorem stage2_paired_gradient_p2_m2 (x : Vec12) :
    (mulVec12 J x).x10 + (mulVec12 J x).x11 =
      -(3 / 32) * x.x0 - (33 * sq3 / 64) * x.x1 + (27 / 64) * x.x2 + (3 / 16) * x.x9 := by
  dsimp only [mulVec12, dot12, J]
  ring

/-- Combined Stage-2 elimination functional F_m(x) = p_{1,m}(x) + 6 p_{2,m}(x) for m ∈ {0, 1, 2}:
    All equatorial perturbations (a_m, b_m, c_m) AND the South-Pole spin a_S cancel completely,
    leaving only the South-Pole tilt coordinates (b_S, c_S) = (x.x1, x.x2)! -/
theorem stage2_combined_F0_gradient (x : Vec12) :
    ((mulVec12 J x).x0 + (mulVec12 J x).x3) + 6 * ((mulVec12 J x).x6 + (mulVec12 J x).x7) =
      (105 * sq3 / 32) * x.x1 + (105 / 32) * x.x2 := by
  dsimp only [mulVec12, dot12, J]
  ring

theorem stage2_combined_F1_gradient (x : Vec12) :
    ((mulVec12 J x).x1 + (mulVec12 J x).x4) + 6 * ((mulVec12 J x).x8 + (mulVec12 J x).x9) =
      -(105 / 16) * x.x2 := by
  dsimp only [mulVec12, dot12, J]
  ring

theorem stage2_combined_F2_gradient (x : Vec12) :
    ((mulVec12 J x).x2 + (mulVec12 J x).x5) + 6 * ((mulVec12 J x).x10 + (mulVec12 J x).x11) =
      -(105 * sq3 / 32) * x.x1 + (105 / 32) * x.x2 := by
  dsimp only [mulVec12, dot12, J]
  ring

/-- Cross-pair N+S spin-difference gradients:
    In ((J x)_{6+2m} + (J x)_{3+m}) - ((J x)_m + (J x)_{7+2m}), BOTH equatorial
    non-spin coordinates (a_m, b_m) cancel identically, isolating the equatorial spin
    c_m = x_{3m+5} with exact coefficient 21/16 = 1.3125 > 0! -/
theorem stage2_spin_isolation_m0 (x : Vec12) :
    ((mulVec12 J x).x6 + (mulVec12 J x).x3) - ((mulVec12 J x).x0 + (mulVec12 J x).x7) =
      (21 / 32) * x.x0 - (21 / 32) * x.x2 + (21 / 16) * x.x5 := by
  dsimp only [mulVec12, dot12, J]
  ring

theorem stage2_spin_isolation_m1 (x : Vec12) :
    ((mulVec12 J x).x8 + (mulVec12 J x).x4) - ((mulVec12 J x).x1 + (mulVec12 J x).x9) =
      (21 / 32) * x.x0 - (21 * sq3 / 64) * x.x1 + (21 / 64) * x.x2 + (21 / 16) * x.x8 := by
  dsimp only [mulVec12, dot12, J]
  ring

theorem stage2_spin_isolation_m2 (x : Vec12) :
    ((mulVec12 J x).x10 + (mulVec12 J x).x5) - ((mulVec12 J x).x2 + (mulVec12 J x).x11) =
      (21 / 32) * x.x0 + (21 * sq3 / 64) * x.x1 + (21 / 64) * x.x2 + (21 / 16) * x.x11 := by
  dsimp only [mulVec12, dot12, J]
  ring

end

end SphereTriangles
