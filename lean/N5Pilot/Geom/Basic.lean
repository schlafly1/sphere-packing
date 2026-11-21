/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.PolyArith
/-!
# Vectors, generic ring operations, and the Cayley rotation numerator
-/
namespace N5Pilot.Geom
open N5Pilot

structure V3 (α : Type) where
  x : α
  y : α
  z : α

/-- a bundle of ring operations, so that one definition serves both real numbers and `Ex` syntax trees -/
structure Ops (α : Type) where
  add : α → α → α
  mul : α → α → α
  neg : α → α
  K : ℤ → ℤ → α

def Ops.sub {α : Type} (o : Ops α) (a b : α) : α := o.add a (o.neg b)

section generic
variable {α : Type} (o : Ops α)
def gadd (u v : V3 α) : V3 α := ⟨o.add u.x v.x, o.add u.y v.y, o.add u.z v.z⟩
def gsmul (c : α) (v : V3 α) : V3 α := ⟨o.mul c v.x, o.mul c v.y, o.mul c v.z⟩
def gdot (u v : V3 α) : α := o.add (o.add (o.mul u.x v.x) (o.mul u.y v.y)) (o.mul u.z v.z)
def gcross (u v : V3 α) : V3 α :=
  ⟨o.sub (o.mul u.y v.z) (o.mul u.z v.y), o.sub (o.mul u.z v.x) (o.mul u.x v.z), o.sub (o.mul u.x v.y) (o.mul u.y v.x)⟩
/-- homogenized Cayley numerator: (w² - r·r) v + 2 (r·v) r + 2 w (r × v) -/
def gcnum (w : α) (r v : V3 α) : V3 α :=
  gadd o (gadd o (gsmul o (o.sub (o.mul w w) (gdot o r r)) v) (gsmul o (o.mul (o.K 2 0) (gdot o r v)) r))
    (gsmul o (o.mul (o.K 2 0) w) (gcross o r v))
def pget (l : List (ℤ × ℤ)) (i : ℕ) : ℤ × ℤ := l.getD i (0, 0)
def gvecK (l : List (ℤ × ℤ)) : V3 α :=
  ⟨o.K (pget l 0).1 (pget l 0).2, o.K (pget l 1).1 (pget l 1).2, o.K (pget l 2).1 (pget l 2).2⟩
def gmatV (M : List (List (ℤ × ℤ))) (v : V3 α) : V3 α :=
  ⟨gdot o (gvecK o (M.getD 0 [])) v, gdot o (gvecK o (M.getD 1 [])) v, gdot o (gvecK o (M.getD 2 [])) v⟩
end generic

def opsE : Ops Ex := ⟨Ex.add, Ex.mul, Ex.neg, Ex.cst⟩
noncomputable def opsR : Ops ℝ := ⟨(· + ·), (· * ·), (- ·), val⟩

/-! ### Plain real vector algebra (for the human-readable statements) -/
noncomputable section
def dot (u v : V3 ℝ) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z
def cross (u v : V3 ℝ) : V3 ℝ := ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
def smul (c : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨c * v.x, c * v.y, c * v.z⟩
def vadd (u v : V3 ℝ) : V3 ℝ := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
/-- Cayley numerator applied to v: `Cnum(r) v = (1 - |r|²) v + 2 (r·v) r + 2 r × v`, where
`Cnum(r) = (1 + |r|²) · R(r)` and `R(r)` is the rotation with Cayley vector `r = tan(θ/2) · axis`. -/
def cayleyNum (r v : V3 ℝ) : V3 ℝ := vadd (vadd (smul (1 - dot r r) v) (smul (2 * dot r v) r)) (smul 2 (cross r v))
/-- the Cayley rotation `R(r) v = Cnum(r) v / (1 + |r|²)` -/
def rotC (r v : V3 ℝ) : V3 ℝ := smul (1 + dot r r)⁻¹ (cayleyNum r v)

lemma dot_self_nonneg (r : V3 ℝ) : 0 ≤ dot r r := by
  unfold dot; nlinarith [mul_self_nonneg r.x, mul_self_nonneg r.y, mul_self_nonneg r.z]

lemma dot_smul_smul (a b : ℝ) (u v : V3 ℝ) : dot (smul a u) (smul b v) = a * b * dot u v := by
  unfold dot smul; ring

/-- `R(r)` is orthogonal: it preserves dot products -/
lemma rotC_dot (r u v : V3 ℝ) : dot (rotC r u) (rotC r v) = dot u v := by
  have h : 0 < 1 + dot r r := by linarith [dot_self_nonneg r]
  unfold rotC
  rw [dot_smul_smul]
  have key : dot (cayleyNum r u) (cayleyNum r v) = (1 + dot r r) ^ 2 * dot u v := by
    unfold cayleyNum dot vadd smul cross; ring
  rw [key]; field_simp
end

end N5Pilot.Geom
