/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Geom.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!
# Half-angle (Cayley) form of the Euler rotations `Rz(a) Ry(b) Rx(c)`

With `ta = tan(a/2)`, `tb = tan(b/2)`, `tc = tan(c/2)` and `w = 1 + ta tb tc ≠ 0`, the Cayley vector
`r = ((tc - ta tb)/w, (tb + ta tc)/w, (ta - tb tc)/w)` (x, y, z components) satisfies
`Cnum(r) v = (1 + |r|²) · Rz(a) Ry(b) Rx(c) v`. Here the rotations are written with
`cos θ = (1 - t²)/(1 + t²)`, `sin θ = 2t/(1 + t²)`, which equal the trigonometric ones for `|θ| < π` (`cos_half`, `sin_half`).
-/
namespace N5Pilot.Geom
open N5Pilot

noncomputable section
def cT (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
def sT (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)
def RzT (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨cT t * v.x - sT t * v.y, sT t * v.x + cT t * v.y, v.z⟩
def RyT (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨cT t * v.x + sT t * v.z, v.y, - sT t * v.x + cT t * v.z⟩
def RxT (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨v.x, cT t * v.y - sT t * v.z, sT t * v.y + cT t * v.z⟩

/-- the Cayley vector of `Rz(a) Ry(b) Rx(c)` in half-angle tangents -/
def eulerCay (ta tb tc : ℝ) : V3 ℝ :=
  let w := 1 + ta * tb * tc
  ⟨(tc - ta * tb) / w, (tb + ta * tc) / w, (ta - tb * tc) / w⟩

theorem cayley_euler (ta tb tc : ℝ) (hw : 1 + ta * tb * tc ≠ 0) (v : V3 ℝ) :
    cayleyNum (eulerCay ta tb tc) v =
      smul (1 + dot (eulerCay ta tb tc) (eulerCay ta tb tc)) (RzT ta (RyT tb (RxT tc v))) := by
  have h1 : (1 + ta ^ 2) ≠ 0 := by positivity
  have h2 : (1 + tb ^ 2) ≠ 0 := by positivity
  have h3 : (1 + tc ^ 2) ≠ 0 := by positivity
  simp only [cayleyNum, eulerCay, smul, vadd, dot, cross, RzT, RyT, RxT, cT, sT]
  generalize hW : 1 + ta * tb * tc = w at *
  congr 1 <;> (field_simp; rw [← hW]; ring)

/-- `cos θ = (1 - tan²(θ/2)) / (1 + tan²(θ/2))` for `|θ| < π` -/
lemma cos_half (θ : ℝ) (h : |θ| < Real.pi) : Real.cos θ = cT (Real.tan (θ / 2)) := by
  have hc : 0 < Real.cos (θ / 2) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> [linarith [neg_abs_le θ]; linarith [le_abs_self θ]]
  have e : θ = 2 * (θ / 2) := by ring
  unfold cT; rw [Real.tan_eq_sin_div_cos]
  conv_lhs => rw [e, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (θ / 2)
  field_simp
  nlinarith [this]

/-- `sin θ = 2 tan(θ/2) / (1 + tan²(θ/2))` for `|θ| < π` -/
lemma sin_half (θ : ℝ) (h : |θ| < Real.pi) : Real.sin θ = sT (Real.tan (θ / 2)) := by
  have hc : 0 < Real.cos (θ / 2) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> [linarith [neg_abs_le θ]; linarith [le_abs_self θ]]
  have e : θ = 2 * (θ / 2) := by ring
  unfold sT; rw [Real.tan_eq_sin_div_cos]
  conv_lhs => rw [e, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq (θ / 2)
  field_simp
  linear_combination (Real.sin (θ / 2)) * this
end

end N5Pilot.Geom
