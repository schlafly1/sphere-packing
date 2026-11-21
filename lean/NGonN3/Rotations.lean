/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Explicit rotations used in the constructions:

* `rot120 B x = -x/2 + B × x + 2⟨B, x⟩ B`: for `|B|² = 3/4` this is the rotation by `120°` about
  the axis `B` (Rodrigues' formula with `cos 120° = -1/2` and `sin 120° · B/|B| = B`).
* `halfTurn w c x = c⟨w, x⟩ w - x`: for `c |w|² = 2` this is the half-turn about the axis `w`.

Both are shown to preserve inner products and to have determinant `1`, so they are frames
(rotations in `SO(3)`, `Frame.toMatrix_mem_specialOrthogonalGroup`). The algebraic identities are
polynomial identities modulo `|B|² = 3/4` (resp. `c |w|² = 2`), proved by `linear_combination`.
-/
module

public import NGonN3.Bound
public meta import NGonN3.Bound

@[expose] public section

namespace NGonN3

noncomputable section

/-- Standard basis vectors. -/
def e0 : Vec3 := ![1, 0, 0]
def e1 : Vec3 := ![0, 1, 0]
def e2 : Vec3 := ![0, 0, 1]

/-- A frame from a map `T` that preserves inner products and has `det(Te₀, Te₁, Te₂) = 1`. -/
def Frame.ofMap (T : Vec3 → Vec3) (hdot : ∀ x y, dot (T x) (T y) = dot x y)
    (hdet : det3 (T e0) (T e1) (T e2) = 1) : Frame where
  a := T e0
  b := T e1
  c := T e2
  aa := by rw [hdot]; simp [dot, e0]
  bb := by rw [hdot]; simp [dot, e1]
  cc := by rw [hdot]; simp [dot, e2]
  ab := by rw [hdot]; simp [dot, e0, e1]
  bc := by rw [hdot]; simp [dot, e1, e2]
  ac := by rw [hdot]; simp [dot, e0, e2]
  pos := hdet

lemma Frame.ofMap_act (T : Vec3 → Vec3) (hdot : ∀ x y, dot (T x) (T y) = dot x y)
    (hdet : det3 (T e0) (T e1) (T e2) = 1)
    (hlin : ∀ x, T x = comb (x 0) (x 1) (x 2) (T e0) (T e1) (T e2)) (x : Vec3) :
    (Frame.ofMap T hdot hdet).act x = T x := by
  rw [hlin x]; rfl

/-! ### Rotation by `120°` -/

/-- `rot120 B x = -x/2 + B × x + 2⟨B, x⟩ B`. -/
def rot120 (B x : Vec3) : Vec3 := (-1 / 2 : ℝ) • x + cross B x + (2 * dot B x) • B

lemma rot120_lin (B x : Vec3) :
    rot120 B x = comb (x 0) (x 1) (x 2) (rot120 B e0) (rot120 B e1) (rot120 B e2) := by
  funext i; induction i using fin3_cases' <;>
    simp only [rot120, comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    simp [cross, dot, e0, e1, e2] <;> ring

lemma rot120_dot (B : Vec3) (hB : dot B B = 3 / 4) (x y : Vec3) :
    dot (rot120 B x) (rot120 B y) = dot x y := by
  have hB' := hB
  simp only [dot] at hB' ⊢
  simp only [rot120, cross, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2) +
    4 * (B 0 * x 0 + B 1 * x 1 + B 2 * x 2) * (B 0 * y 0 + B 1 * y 1 + B 2 * y 2)) * hB'

lemma rot120_det (B : Vec3) (hB : dot B B = 3 / 4) :
    det3 (rot120 B e0) (rot120 B e1) (rot120 B e2) = 1 := by
  have hB' := hB
  simp only [dot] at hB'
  simp only [rot120, det3, cross, dot, e0, e1, e2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  linear_combination (2 * ((B 0 * B 0 + B 1 * B 1 + B 2 * B 2) + 3 / 4)) * hB'

/-- The rotation by `120°` about `B` (`|B|² = 3/4`) as a frame. -/
def rotFrame (B : Vec3) (hB : dot B B = 3 / 4) : Frame :=
  Frame.ofMap (rot120 B) (rot120_dot B hB) (rot120_det B hB)

lemma rotFrame_act (B : Vec3) (hB : dot B B = 3 / 4) (x : Vec3) :
    (rotFrame B hB).act x = rot120 B x :=
  Frame.ofMap_act _ _ _ (rot120_lin B) x

/-! ### Half-turns -/

/-- `halfTurn w c x = c⟨w, x⟩ w - x`. -/
def halfTurn (w : Vec3) (c : ℝ) (x : Vec3) : Vec3 := (c * dot w x) • w - x

lemma halfTurn_lin (w : Vec3) (c : ℝ) (x : Vec3) :
    halfTurn w c x = comb (x 0) (x 1) (x 2) (halfTurn w c e0) (halfTurn w c e1) (halfTurn w c e2) := by
  funext i; induction i using fin3_cases' <;>
    simp only [halfTurn, comb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    simp [dot, e0, e1, e2] <;> ring

lemma halfTurn_dot (w : Vec3) (c : ℝ) (hc : c * dot w w = 2) (x y : Vec3) :
    dot (halfTurn w c x) (halfTurn w c y) = dot x y := by
  have hc' := hc
  simp only [dot] at hc' ⊢
  simp only [halfTurn, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (c * (w 0 * x 0 + w 1 * x 1 + w 2 * x 2) *
    (w 0 * y 0 + w 1 * y 1 + w 2 * y 2)) * hc'

lemma halfTurn_det (w : Vec3) (c : ℝ) (hc : c * dot w w = 2) :
    det3 (halfTurn w c e0) (halfTurn w c e1) (halfTurn w c e2) = 1 := by
  have hc' := hc
  simp only [dot] at hc'
  simp only [halfTurn, det3, cross, dot, e0, e1, e2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  linear_combination hc'

/-- The half-turn about `w` (`c |w|² = 2`) as a frame. -/
def halfFrame (w : Vec3) (c : ℝ) (hc : c * dot w w = 2) : Frame :=
  Frame.ofMap (halfTurn w c) (halfTurn_dot w c hc) (halfTurn_det w c hc)

lemma halfFrame_act (w : Vec3) (c : ℝ) (hc : c * dot w w = 2) (x : Vec3) :
    (halfFrame w c hc).act x = halfTurn w c x :=
  Frame.ofMap_act _ _ _ (halfTurn_lin w c) x

/-! ### Vector identities -/

/-- `a × (b × c) = ⟨a, c⟩ b - ⟨a, b⟩ c`. -/
lemma cross_cross_right (a b c : Vec3) : cross a (cross b c) = dot a c • b - dot a b • c := by
  funext i; induction i using fin3_cases' <;> simp [cross, dot] <;> ring

/-- `(a × b) × c = ⟨a, c⟩ b - ⟨b, c⟩ a`. -/
lemma cross_cross_left (a b c : Vec3) : cross (cross a b) c = dot a c • b - dot b c • a := by
  funext i; induction i using fin3_cases' <;> simp [cross, dot] <;> ring

lemma dot_cross_self_left (a b : Vec3) : dot a (cross a b) = 0 := by
  simp [dot, cross]; ring

lemma dot_cross_self_right (a b : Vec3) : dot b (cross a b) = 0 := by
  simp [dot, cross]; ring

lemma dot_add_left (u v w : Vec3) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply]; ring

lemma dot_sub_left (u v w : Vec3) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply]; ring

lemma dot_sub_right (u v w : Vec3) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply]; ring

lemma cross_smul_left (s : ℝ) (a b : Vec3) : cross (s • a) b = s • cross a b := by
  funext i; induction i using fin3_cases' <;> simp [cross] <;> ring

lemma cross_add_left (a b c : Vec3) : cross (a + b) c = cross a c + cross b c := by
  funext i; induction i using fin3_cases' <;> simp [cross] <;> ring

lemma cross_add_right (a b c : Vec3) : cross a (b + c) = cross a b + cross a c := by
  funext i; induction i using fin3_cases' <;> simp [cross] <;> ring

lemma cross_neg_right (a b : Vec3) : cross a (-b) = -cross a b := by
  funext i; induction i using fin3_cases' <;> simp [cross] <;> ring

lemma cross_sub_right (a b c : Vec3) : cross a (b - c) = cross a b - cross a c := by
  funext i; induction i using fin3_cases' <;> simp [cross] <;> ring

lemma cross_self (a : Vec3) : cross a a = 0 := by
  funext i; induction i using fin3_cases' <;> simp [cross] <;> ring

/-- Lagrange: `|a × b|² = |a|²|b|² - ⟨a, b⟩²`. -/
lemma cross_dot_self (a b : Vec3) :
    dot (cross a b) (cross a b) = dot a a * dot b b - dot a b ^ 2 := by
  rw [lagrange]; rw [dot_comm b a]; ring

/-- Gram determinant identity: `det(a, b, c)² = det Gram(a, b, c)`. -/
lemma det3_sq_gram (a b c : Vec3) :
    det3 a b c ^ 2 =
      dot a a * (dot b b * dot c c - dot b c ^ 2) - dot a b * (dot a b * dot c c - dot b c * dot a c)
        + dot a c * (dot a b * dot b c - dot b b * dot a c) := by
  simp only [det3, dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

end

end NGonN3
