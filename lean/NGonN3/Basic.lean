/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Basic vector algebra on ℝ³ (raw `Vec3 := Fin 3 → ℝ`), in the style of the
three-triangle and three-pentagon formalizations: dot and cross products, the scalar triple product,
Lagrange's identity, the vector Cramer identity, and coordinates in an orthonormal frame.
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public meta import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Sqrt
public meta import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public meta import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public meta import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public meta import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public meta import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

namespace NGonN3

/-- A point of Euclidean 3-space. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Standard Euclidean dot product on ℝ³. -/
def dot (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product `u × v`. -/
def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Scalar triple product `det(u, v, w) = ⟨u × v, w⟩`. -/
def det3 (u v w : Vec3) : ℝ := dot (cross u v) w

/-- The unit sphere `S² ⊂ ℝ³`. -/
def UnitSphere : Set Vec3 := {x | dot x x = 1}

/-- The vector `x a + y b + z c`. -/
def comb (x y z : ℝ) (a b c : Vec3) : Vec3 := fun i => x * a i + y * b i + z * c i

@[simp] lemma cross_apply_zero (u v : Vec3) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma cross_apply_one (u v : Vec3) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma cross_apply_two (u v : Vec3) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma dot_comm (u v : Vec3) : dot u v = dot v u := by unfold dot; ring

lemma dot_self_nonneg (u : Vec3) : 0 ≤ dot u u := by
  unfold dot; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma dot_add_right (u v w : Vec3) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply]; ring

lemma dot_smul_right (u v : Vec3) (s : ℝ) : dot u (s • v) = s * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_smul_left (u v : Vec3) (s : ℝ) : dot (s • u) v = s * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_neg_left (u v : Vec3) : dot (-u) v = -dot u v := by
  simp only [dot, Pi.neg_apply]; ring

lemma dot_neg_right (u v : Vec3) : dot u (-v) = -dot u v := by
  simp only [dot, Pi.neg_apply]; ring

lemma cross_swap (u v : Vec3) : cross v u = -cross u v := by
  funext i; fin_cases i <;> simp [cross] <;> ring

lemma dot_cross_swap (n u v : Vec3) : dot n (cross v u) = -dot n (cross u v) := by
  rw [cross_swap, dot_neg_right]

/-- Cyclic symmetry of the triple product: `⟨a × b, c⟩ = ⟨a, b × c⟩`. -/
lemma det3_eq_dot_cross (a b c : Vec3) : det3 a b c = dot a (cross b c) := by
  simp [det3, dot, cross]; ring

/-- Lagrange's identity `⟨a × b, c × d⟩ = ⟨a, c⟩⟨b, d⟩ - ⟨a, d⟩⟨b, c⟩`. -/
lemma lagrange (a b c d : Vec3) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  simp [dot, cross]; ring

/-- `(a × b) × (b × c) = det(a, b, c) b`. -/
lemma cross_cross_shared (a b c : Vec3) :
    cross (cross a b) (cross b c) = det3 a b c • b := by
  funext i; fin_cases i <;> simp [cross, det3, dot] <;> ring

/-- Vector Cramer identity:
`det(a, b, c) n = ⟨n, b × c⟩ a + ⟨n, c × a⟩ b + ⟨n, a × b⟩ c`. -/
lemma cramer (a b c n : Vec3) :
    det3 a b c • n = dot n (cross b c) • a + dot n (cross c a) • b + dot n (cross a b) • c := by
  funext i; fin_cases i <;> simp [cross, det3, dot] <;> ring

lemma eq_zero_of_dot_self_eq_zero (v : Vec3) (h : dot v v = 0) : v = 0 := by
  unfold dot at h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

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

/-- Inner products of vectors written in an orthonormal frame. -/
lemma dot_comb_comb (F : Frame) (x y z x' y' z' : ℝ) :
    dot (comb x y z F.a F.b F.c) (comb x' y' z' F.a F.b F.c) = x * x' + y * y' + z * z' := by
  have h1 := F.aa; have h2 := F.bb; have h3 := F.cc
  have h4 := F.ab; have h5 := F.bc; have h6 := F.ac
  unfold dot comb at *
  linear_combination (x * x') * h1 + (y * y') * h2 + (z * z') * h3 + (x * y' + y * x') * h4 +
    (y * z' + z * y') * h5 + (x * z' + z * x') * h6

/-- Triple products of vectors written in a frame. -/
lemma det3_comb (a b c : Vec3) (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    det3 (comb x₀ y₀ z₀ a b c) (comb x₁ y₁ z₁ a b c) (comb x₂ y₂ z₂ a b c) =
      (x₀ * (y₁ * z₂ - z₁ * y₂) - y₀ * (x₁ * z₂ - z₁ * x₂) + z₀ * (x₁ * y₂ - y₁ * x₂)) *
        det3 a b c := by
  simp [det3, dot, cross, comb]; ring

lemma comb_c (F : Frame) : comb 0 0 1 F.a F.b F.c = F.c := by
  funext i; simp [comb]

/-- Rescaling a nonzero vector to the unit sphere. -/
lemma normalize_unit (w : Vec3) (hw : 0 < dot w w) :
    dot ((Real.sqrt (dot w w))⁻¹ • w) ((Real.sqrt (dot w w))⁻¹ • w) = 1 := by
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hw.le]
  exact inv_mul_cancel₀ hw.ne'

noncomputable section

namespace Frame

variable (G F : Frame)

/-- The rotation `x ↦ x₀ a + x₁ b + x₂ c` given by the frame `G = (a, b, c)`. -/
def act (x : Vec3) : Vec3 := comb (x 0) (x 1) (x 2) G.a G.b G.c

lemma act_add (x y : Vec3) : G.act (x + y) = G.act x + G.act y := by
  funext i; simp only [act, comb, Pi.add_apply]; ring

lemma act_smul (r : ℝ) (x : Vec3) : G.act (r • x) = r • G.act x := by
  funext i; simp only [act, comb, Pi.smul_apply, smul_eq_mul]; ring

lemma act_neg (x : Vec3) : G.act (-x) = -G.act x := by
  funext i; simp only [act, comb, Pi.neg_apply]; ring

lemma act_sub (x y : Vec3) : G.act (x - y) = G.act x - G.act y := by
  funext i; simp only [act, comb, Pi.sub_apply]; ring

/-- Rotations preserve inner products. -/
lemma act_dot (x y : Vec3) : dot (G.act x) (G.act y) = dot x y := by
  unfold act; rw [dot_comb_comb]; rfl

lemma cross_ab : cross G.a G.b = G.c := by
  have haa := G.aa; have hbb := G.bb; have hcc := G.cc; have hab := G.ab
  have hpos := G.pos
  unfold dot at haa hbb hcc hab
  simp only [det3, dot, cross_apply_zero, cross_apply_one, cross_apply_two] at hpos
  apply eq_of_sub_eq_zero
  apply eq_zero_of_dot_self_eq_zero
  simp only [dot, Pi.sub_apply, cross_apply_zero, cross_apply_one, cross_apply_two]
  linear_combination (G.b 0 * G.b 0 + G.b 1 * G.b 1 + G.b 2 * G.b 2) * haa + hbb -
    (G.a 0 * G.b 0 + G.a 1 * G.b 1 + G.a 2 * G.b 2) * hab - 2 * hpos + hcc

lemma cross_bc : cross G.b G.c = G.a := by
  have haa := G.aa; have hbb := G.bb; have hcc := G.cc; have hbc := G.bc
  have hpos := G.pos
  unfold dot at haa hbb hcc hbc
  simp only [det3, dot, cross_apply_zero, cross_apply_one, cross_apply_two] at hpos
  apply eq_of_sub_eq_zero
  apply eq_zero_of_dot_self_eq_zero
  simp only [dot, Pi.sub_apply, cross_apply_zero, cross_apply_one, cross_apply_two]
  linear_combination (G.c 0 * G.c 0 + G.c 1 * G.c 1 + G.c 2 * G.c 2) * hbb + hcc -
    (G.b 0 * G.c 0 + G.b 1 * G.c 1 + G.b 2 * G.c 2) * hbc - 2 * hpos + haa

lemma cross_ca : cross G.c G.a = G.b := by
  have haa := G.aa; have hbb := G.bb; have hcc := G.cc; have hac := G.ac
  have hpos := G.pos
  unfold dot at haa hbb hcc hac
  simp only [det3, dot, cross_apply_zero, cross_apply_one, cross_apply_two] at hpos
  apply eq_of_sub_eq_zero
  apply eq_zero_of_dot_self_eq_zero
  simp only [dot, Pi.sub_apply, cross_apply_zero, cross_apply_one, cross_apply_two]
  linear_combination (G.a 0 * G.a 0 + G.a 1 * G.a 1 + G.a 2 * G.a 2) * hcc + haa -
    (G.a 0 * G.c 0 + G.a 1 * G.c 1 + G.a 2 * G.c 2) * hac - 2 * hpos + hbb

lemma cross_comb (x y : Vec3) (a b c : Vec3) :
    cross (comb (x 0) (x 1) (x 2) a b c) (comb (y 0) (y 1) (y 2) a b c) =
      (x 1 * y 2 - x 2 * y 1) • cross b c + (x 2 * y 0 - x 0 * y 2) • cross c a +
        (x 0 * y 1 - x 1 * y 0) • cross a b := by
  funext i; fin_cases i <;> simp [cross, comb] <;> ring

/-- Rotations preserve cross products. -/
lemma act_cross (x y : Vec3) : G.act (cross x y) = cross (G.act x) (G.act y) := by
  unfold act
  rw [cross_comb, G.cross_ab, G.cross_bc, G.cross_ca]
  funext i; simp only [comb, cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

lemma act_det3 (x y z : Vec3) : det3 (G.act x) (G.act y) (G.act z) = det3 x y z := by
  unfold det3; rw [← act_cross, act_dot]

/-- Composition of rotations: `(G.comp F).act = G.act ∘ F.act`. -/
def comp : Frame where
  a := G.act F.a
  b := G.act F.b
  c := G.act F.c
  aa := by rw [act_dot]; exact F.aa
  bb := by rw [act_dot]; exact F.bb
  cc := by rw [act_dot]; exact F.cc
  ab := by rw [act_dot]; exact F.ab
  bc := by rw [act_dot]; exact F.bc
  ac := by rw [act_dot]; exact F.ac
  pos := by rw [act_det3]; exact F.pos

lemma act_comp (x : Vec3) : (G.comp F).act x = G.act (F.act x) := by
  funext i; simp only [comp, act, comb]; ring

/-- The matrix of the rotation (columns `a, b, c`). -/
def toMatrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![G.a, G.b, G.c] j i

lemma act_eq_mulVec (x : Vec3) : G.act x = G.toMatrix.mulVec x := by
  funext i
  simp only [act, comb, toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- **The matrix of a frame lies in `SO(3)`.** So `Frame.act` ranges exactly over rotations. -/
lemma toMatrix_mem_specialOrthogonalGroup :
    G.toMatrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  have haa := G.aa; have hbb := G.bb; have hcc := G.cc
  have hab := G.ab; have hbc := G.bc; have hac := G.ac; have hpos := G.pos
  unfold dot at haa hbb hcc hab hbc hac
  simp only [det3, dot, cross_apply_zero, cross_apply_one, cross_apply_two] at hpos
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    simp only [toMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons] <;> linarith
  · rw [Matrix.det_fin_three]
    simp only [toMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination hpos

end Frame


lemma fin3_cases' {motive : Fin 3 → Prop} (i : Fin 3) (h0 : motive 0) (h1 : motive 1)
    (h2 : motive 2) : motive i := by
  fin_cases i <;> assumption

/-- The identity rotation. -/
def frameId : Frame where
  a := ![1, 0, 0]
  b := ![0, 1, 0]
  c := ![0, 0, 1]
  aa := by simp [dot]
  bb := by simp [dot]
  cc := by simp [dot]
  ab := by simp [dot]
  bc := by simp [dot]
  ac := by simp [dot]
  pos := by simp [det3, dot, cross]

lemma act_frameId (x : Vec3) : frameId.act x = x := by
  funext i; induction i using fin3_cases' <;>
    simp [Frame.act, comb, frameId]

/-- The rotation by the angle `θ` about the `z`-axis. -/
def rotZ (θ : ℝ) : Frame where
  a := ![Real.cos θ, Real.sin θ, 0]
  b := ![-Real.sin θ, Real.cos θ, 0]
  c := ![0, 0, 1]
  aa := by simp [dot]; nlinarith [Real.sin_sq_add_cos_sq θ]
  bb := by simp [dot]; nlinarith [Real.sin_sq_add_cos_sq θ]
  cc := by simp [dot]
  ab := by simp [dot]; ring
  bc := by simp [dot]
  ac := by simp [dot]
  pos := by simp [det3, dot, cross]; nlinarith [Real.sin_sq_add_cos_sq θ]

lemma Frame.act_add3 (G : Frame) (x y z : Vec3) : G.act (x + y + z) = G.act x + G.act y + G.act z := by
  rw [Frame.act_add, Frame.act_add]

end

end NGonN3
