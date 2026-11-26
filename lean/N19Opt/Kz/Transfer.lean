/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Tightness transfer (vector algebra). At a configuration where one alternative of a disjunction of
  `Constraints` is tight, so is the other:
  * shared edge: if both endpoints `b₁, b₂` of an edge lie on the great circle of the edge `a₁ a₂`
    (`a₁ × a₂ ≠ 0`), then `a₁, a₂` lie on the great circle of `b₁ b₂`;
  * vertex to vertex: if `x` and `y` both lie on two distinct great circles (normals `n₁, n₂`,
    `n₁ × n₂ ≠ 0`), then `det(x, z, y) = 0` for every `z`.
-/
module

public import N19Opt.Statement
public meta import N19Opt.Statement

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

lemma dot_self_pos (n : Vec3) (h : n ≠ 0) : 0 < dot n n := by
  unfold dot
  by_contra hle
  push Not at hle
  apply h; funext i
  have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  have h2 : n 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  fin_cases i <;> simp [h0, h1, h2]

/-- Shared edge transfer. -/
theorem tt_sh (a1 a2 b1 b2 : Vec3) (hn : cross a1 a2 ≠ 0) (h1 : dot (cross a1 a2) b1 = 0)
    (h2 : dot (cross a1 a2) b2 = 0) : dot (cross b1 b2) a1 = 0 ∧ dot (cross b1 b2) a2 = 0 := by
  have hpos := dot_self_pos _ hn
  have key : ∀ a : Vec3, dot (cross a1 a2) a = 0 →
      dot (cross b1 b2) a * dot (cross a1 a2) (cross a1 a2) = 0 := by
    intro a ha
    linear_combination (norm := (simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring))
      dot b2 (cross a (cross a1 a2)) * h1 - dot b1 (cross a (cross a1 a2)) * h2 +
        dot (cross b1 b2) (cross a1 a2) * ha
  have e1 : dot (cross a1 a2) a1 = 0 := by
    simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring
  have e2 : dot (cross a1 a2) a2 = 0 := by
    simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring
  exact ⟨(mul_eq_zero.1 (key a1 e1)).resolve_right hpos.ne', (mul_eq_zero.1 (key a2 e2)).resolve_right hpos.ne'⟩

/-- Vertex-to-vertex transfer. -/
theorem tt_vv (n1 n2 x y z : Vec3) (hm : cross n1 n2 ≠ 0) (h1 : dot n1 x = 0) (h2 : dot n2 x = 0)
    (h3 : dot n1 y = 0) (h4 : dot n2 y = 0) : dot (cross x z) y = 0 := by
  set m := cross n1 n2 with hmdef
  have hpos := dot_self_pos _ hm
  have hx : ∀ i, dot m m * x i - dot x m * m i = 0 := by
    intro i
    have e : dot m m * x i - dot x m * m i = cross n2 m i * dot n1 x - cross n1 m i * dot n2 x := by
      rw [hmdef]; fin_cases i <;>
        simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
    rw [e, h1, h2]; ring
  have hy : ∀ i, dot m m * y i - dot y m * m i = 0 := by
    intro i
    have e : dot m m * y i - dot y m * m i = cross n2 m i * dot n1 y - cross n1 m i * dot n2 y := by
      rw [hmdef]; fin_cases i <;>
        simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
    rw [e, h3, h4]; ring
  have key : dot (cross x z) y * dot m m ^ 2 = 0 := by
    linear_combination (norm := (simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring))
      dot m m * cross z y 0 * hx 0 + dot m m * cross z y 1 * hx 1 + dot m m * cross z y 2 * hx 2 +
      dot x m * cross m z 0 * hy 0 + dot x m * cross m z 1 * hy 1 + dot x m * cross m z 2 * hy 2
  exact (mul_eq_zero.1 key).resolve_right (pow_ne_zero 2 hpos.ne')

end Kz
end N19Opt
end SphereTriangles
