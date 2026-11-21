/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Rotations of ℝ³, images of pentagons and packings under a rotation, and congruence of packings.

A positively oriented orthonormal frame `G = (a, b, c)` *is* a rotation: `G.act x = x₀ a + x₁ b + x₂ c`
is multiplication by the matrix with columns `a, b, c`, which lies in `SO(3)`
(`Frame.toMatrix_mem_specialOrthogonalGroup`). We prove that `G.act` preserves inner products and
cross products, define the composition of rotations, and the image of a pentagon / packing.
-/
module

public import PentagonN3.Icosahedron
public meta import PentagonN3.Icosahedron
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public meta import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public meta import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

namespace PentagonN3

open Fin.CommRing

noncomputable section

open RegularPentagon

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
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons] <;> linarith
  · rw [Matrix.det_fin_three]
    simp only [toMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination hpos

end Frame

/-- The standard pentagon of circumradius `R`: center the north pole, vertex `0` in the
`xz`-plane (the frame `frameN` is the identity). -/
def stdPent (R : ℝ) : RegularPentagon R := ⟨frameN⟩

namespace RegularPentagon

variable {R : ℝ}

/-- The image of a pentagon under the rotation `G`. -/
def rotate (G : Frame) (P : RegularPentagon R) : RegularPentagon R := ⟨G.comp P.frame⟩

lemma vertex_rotate (G : Frame) (P : RegularPentagon R) (k : Fin 5) :
    (P.rotate G).vertex k = G.act (P.vertex k) := by
  funext i; simp only [vertex, rotate, Frame.comp, Frame.act, comb]; ring

lemma normal_rotate (G : Frame) (P : RegularPentagon R) (k : Fin 5) :
    (P.rotate G).normal k = G.act (P.normal k) := by
  simp only [normal, vertex_rotate, Frame.act_cross]

lemma center_rotate (G : Frame) (P : RegularPentagon R) :
    (P.rotate G).center = G.act P.center := rfl

/-- Every pentagon is the image of the standard one under its own frame. -/
lemma vertex_eq_act (P : RegularPentagon R) (k : Fin 5) :
    P.vertex k = P.frame.act ((stdPent R).vertex k) := by
  funext i
  simp only [vertex, stdPent, frameN, Frame.act, comb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma normal_eq_act (P : RegularPentagon R) (k : Fin 5) :
    P.normal k = P.frame.act ((stdPent R).normal k) := by
  simp only [normal, vertex_eq_act P, Frame.act_cross]

lemma center_eq_act (P : RegularPentagon R) : P.center = P.frame.act (stdPent R).center := by
  funext i
  simp only [center, stdPent, frameN, Frame.act, comb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The vertices sum to `5 cos R` times the center. -/
lemma sum_vertex (P : RegularPentagon R) : ∑ k, P.vertex k = (5 * Real.cos R) • P.center := by
  funext i
  simp only [Finset.sum_apply, Fin.sum_univ_five, vertex, comb, center, Pi.smul_apply,
    smul_eq_mul, cx0, cx1, cx2, cx3, cx4, sy0, sy1, sy2, sy3, sy4, c1, c2, s2]
  ring

lemma sum_vertex_shift (P : RegularPentagon R) (s : Fin 5) :
    ∑ k, P.vertex (k + s) = (5 * Real.cos R) • P.center := by
  rw [← sum_vertex]
  exact Equiv.sum_comp (Equiv.addRight s) (fun k => P.vertex k)

end RegularPentagon

lemma Frame.act_sum (G : Frame) (v : Fin 5 → Vec3) : G.act (∑ k, v k) = ∑ k, G.act (v k) := by
  simp only [Fin.sum_univ_five, Frame.act_add]

/-! ### Images and congruence of packings -/

namespace ThreePentagonPacking

variable {R : ℝ}

/-- `Q` is the image of `P` under the rotation `G ∈ SO(3)` (the *same* rotation for all three
pentagons), after relabeling the pentagons by `σ` and cyclically relabeling the vertices of
pentagon `i` by `s i`:
`(Q.pent i).vertex (k + s i) = G (vertex k of P.pent (σ i))` for all `i, k`. -/
def IsImage (Q P : ThreePentagonPacking R) (G : Frame) (σ : Equiv.Perm (Fin 3))
    (s : Fin 3 → Fin 5) : Prop :=
  ∀ i k, (Q.pent i).vertex (k + s i) = G.act ((P.pent (σ i)).vertex k)

/-- `Q` is congruent to `P`: it is the image of `P` under some rotation in `SO(3)`, up to
relabeling the three pentagons and cyclically relabeling vertices. -/
def Congruent (Q P : ThreePentagonPacking R) : Prop :=
  ∃ (G : Frame) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Fin 5), Q.IsImage P G σ s

lemma IsImage.trans {Q P T : ThreePentagonPacking R} {G G' : Frame} {σ σ' : Equiv.Perm (Fin 3)}
    {s s' : Fin 3 → Fin 5} (h : Q.IsImage P G σ s) (h' : P.IsImage T G' σ' s') :
    Q.IsImage T (G.comp G') (σ.trans σ') (fun i => s' (σ i) + s i) := by
  intro i k
  rw [← add_assoc, h i (k + s' (σ i)), h' (σ i) k, Frame.act_comp]
  rfl

lemma Congruent.trans {Q P T : ThreePentagonPacking R} (h : Q.Congruent P) (h' : P.Congruent T) :
    Q.Congruent T := by
  obtain ⟨G, σ, s, h⟩ := h
  obtain ⟨G', σ', s', h'⟩ := h'
  exact ⟨_, _, _, h.trans h'⟩

/-- Images map centers to centers. -/
lemma IsImage.center {Q P : ThreePentagonPacking R} {G : Frame} {σ : Equiv.Perm (Fin 3)}
    {s : Fin 3 → Fin 5} (h : Q.IsImage P G σ s) (hc : Real.cos R ≠ 0) (i : Fin 3) :
    (Q.pent i).center = G.act ((P.pent (σ i)).center) := by
  have e1 := (Q.pent i).sum_vertex_shift (s i)
  have e2 : ∑ k, (Q.pent i).vertex (k + s i) = ∑ k, G.act ((P.pent (σ i)).vertex k) :=
    Finset.sum_congr rfl (fun k _ => h i k)
  rw [← Frame.act_sum, sum_vertex, Frame.act_smul, e1] at e2
  exact smul_right_injective Vec3 (mul_ne_zero (by norm_num) hc) e2

/-- Congruence preserves the inner products of the centers (after relabeling). -/
lemma IsImage.center_dot {Q P : ThreePentagonPacking R} {G : Frame} {σ : Equiv.Perm (Fin 3)}
    {s : Fin 3 → Fin 5} (h : Q.IsImage P G σ s) (hc : Real.cos R ≠ 0) (i j : Fin 3) :
    dot (Q.pent i).center (Q.pent j).center =
      dot (P.pent (σ i)).center (P.pent (σ j)).center := by
  rw [h.center hc, h.center hc, Frame.act_dot]

end ThreePentagonPacking

end

end PentagonN3
