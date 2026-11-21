/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Shift
/-! Item 1, layer 3b: faster dense Taylor shift (one axis at a time, 27 dense coefficients in `E27` order). -/
namespace N5Pilot
namespace AC

open Finset

abbrev Dense := List (ℤ × ℤ)
def dget (D : Dense) (i j k : ℕ) : ℤ × ℤ := D.getD (9 * i + 3 * j + k) 0
noncomputable def evalD (D : Dense) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, zval (dget D i j k) * (x 0 ^ (i : ℕ) * x 1 ^ (j : ℕ) * x 2 ^ (k : ℕ))

def zsm (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (c * p.1, c * p.2)
lemma zval_zsm (c : ℤ) (p : ℤ × ℤ) : zval (zsm c p) = c * zval p := by unfold zsm zval; push_cast; ring
def sum3 (f : ℕ → ℤ × ℤ) : ℤ × ℤ := f 0 + f 1 + f 2
lemma zval_sum3 (f : ℕ → ℤ × ℤ) : zval (sum3 f) = ∑ i : Fin 3, zval (f i) := by
  simp [sum3, zval_add, Fin.sum_univ_three]

def sh0 (a : Ax) (D : Dense) : Dense := E27.map fun o => sum3 fun i => zsm (w1 a i o.1) (dget D i o.2.1 o.2.2)
def sh1 (a : Ax) (D : Dense) : Dense := E27.map fun o => sum3 fun i => zsm (w1 a i o.2.1) (dget D o.1 i o.2.2)
def sh2 (a : Ax) (D : Dense) : Dense := E27.map fun o => sum3 fun i => zsm (w1 a i o.2.2) (dget D o.1 o.2.1 i)

lemma dget_E27map (f : ℕ × ℕ × ℕ → ℤ × ℤ) (i j k : Fin 3) : dget (E27.map f) i j k = f (i, j, k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma w1s (a : Ax) (i : Fin 3) (x : ℝ) : ∑ p : Fin 3, (w1 a i p : ℝ) * x ^ (p : ℕ) = 4 ^ a.1 * tAx a x ^ (i : ℕ) :=
  w1_sum a i (by omega) x

theorem sh0_eval (a : Ax) (D : Dense) (x : Fin 3 → ℝ) :
    evalD (sh0 a D) x = 4 ^ a.1 * evalD D (Function.update x 0 (tAx a (x 0))) := by
  have h0 := w1s a 0 (x 0); have h1 := w1s a 1 (x 0); have h2 := w1s a 2 (x 0)
  unfold evalD sh0
  simp only [dget_E27map, zval_sum3, zval_zsm, Function.update_self]
  simp only [show Function.update x 0 (tAx a (x 0)) 1 = x 1 from rfl, show Function.update x 0 (tAx a (x 0)) 2 = x 2 from rfl]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at *
  set c : ℕ → ℝ := fun i => zval (dget D i 0 0) * (x 1 ^ 0 * x 2 ^ 0) + zval (dget D i 0 1) * (x 1 ^ 0 * x 2 ^ 1)
    + zval (dget D i 0 2) * (x 1 ^ 0 * x 2 ^ 2) + zval (dget D i 1 0) * (x 1 ^ 1 * x 2 ^ 0) + zval (dget D i 1 1) * (x 1 ^ 1 * x 2 ^ 1)
    + zval (dget D i 1 2) * (x 1 ^ 1 * x 2 ^ 2) + zval (dget D i 2 0) * (x 1 ^ 2 * x 2 ^ 0) + zval (dget D i 2 1) * (x 1 ^ 2 * x 2 ^ 1)
    + zval (dget D i 2 2) * (x 1 ^ 2 * x 2 ^ 2) with hc
  linear_combination c 0 * h0 + c 1 * h1 + c 2 * h2

theorem sh1_eval (a : Ax) (D : Dense) (x : Fin 3 → ℝ) :
    evalD (sh1 a D) x = 4 ^ a.1 * evalD D (Function.update x 1 (tAx a (x 1))) := by
  have h0 := w1s a 0 (x 1); have h1 := w1s a 1 (x 1); have h2 := w1s a 2 (x 1)
  unfold evalD sh1
  simp only [dget_E27map, zval_sum3, zval_zsm, Function.update_self]
  simp only [show Function.update x 1 (tAx a (x 1)) 0 = x 0 from rfl, show Function.update x 1 (tAx a (x 1)) 2 = x 2 from rfl]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at *
  set c : ℕ → ℝ := fun j => zval (dget D 0 j 0) * (x 0 ^ 0 * x 2 ^ 0) + zval (dget D 0 j 1) * (x 0 ^ 0 * x 2 ^ 1)
    + zval (dget D 0 j 2) * (x 0 ^ 0 * x 2 ^ 2) + zval (dget D 1 j 0) * (x 0 ^ 1 * x 2 ^ 0) + zval (dget D 1 j 1) * (x 0 ^ 1 * x 2 ^ 1)
    + zval (dget D 1 j 2) * (x 0 ^ 1 * x 2 ^ 2) + zval (dget D 2 j 0) * (x 0 ^ 2 * x 2 ^ 0) + zval (dget D 2 j 1) * (x 0 ^ 2 * x 2 ^ 1)
    + zval (dget D 2 j 2) * (x 0 ^ 2 * x 2 ^ 2) with hc
  linear_combination c 0 * h0 + c 1 * h1 + c 2 * h2

theorem sh2_eval (a : Ax) (D : Dense) (x : Fin 3 → ℝ) :
    evalD (sh2 a D) x = 4 ^ a.1 * evalD D (Function.update x 2 (tAx a (x 2))) := by
  have h0 := w1s a 0 (x 2); have h1 := w1s a 1 (x 2); have h2 := w1s a 2 (x 2)
  unfold evalD sh2
  simp only [dget_E27map, zval_sum3, zval_zsm, Function.update_self]
  simp only [show Function.update x 2 (tAx a (x 2)) 0 = x 0 from rfl, show Function.update x 2 (tAx a (x 2)) 1 = x 1 from rfl]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at *
  set c : ℕ → ℝ := fun k => zval (dget D 0 0 k) * (x 0 ^ 0 * x 1 ^ 0) + zval (dget D 0 1 k) * (x 0 ^ 0 * x 1 ^ 1)
    + zval (dget D 0 2 k) * (x 0 ^ 0 * x 1 ^ 2) + zval (dget D 1 0 k) * (x 0 ^ 1 * x 1 ^ 0) + zval (dget D 1 1 k) * (x 0 ^ 1 * x 1 ^ 1)
    + zval (dget D 1 2 k) * (x 0 ^ 1 * x 1 ^ 2) + zval (dget D 2 0 k) * (x 0 ^ 2 * x 1 ^ 0) + zval (dget D 2 1 k) * (x 0 ^ 2 * x 1 ^ 1)
    + zval (dget D 2 2 k) * (x 0 ^ 2 * x 1 ^ 2) with hc
  linear_combination c 0 * h0 + c 1 * h1 + c 2 * h2

def shD (ax : Fin 3 → Ax) (D : Dense) : Dense := sh2 (ax 2) (sh1 (ax 1) (sh0 (ax 0) D))

theorem shD_eval (ax : Fin 3 → Ax) (D : Dense) (u : Fin 3 → ℝ) :
    evalD (shD ax D) u = 4 ^ ((ax 0).1 + (ax 1).1 + (ax 2).1) * evalD D (tOf ax u) := by
  unfold shD; rw [sh2_eval, sh1_eval, sh0_eval, pow_add, pow_add]
  have : Function.update (Function.update (Function.update u 2 (tAx (ax 2) (u 2))) 1
      (tAx (ax 1) (Function.update u 2 (tAx (ax 2) (u 2)) 1))) 0
      (tAx (ax 0) (Function.update (Function.update u 2 (tAx (ax 2) (u 2))) 1
        (tAx (ax 1) (Function.update u 2 (tAx (ax 2) (u 2)) 1)) 0)) = tOf ax u := by
    funext d; fin_cases d <;> rfl
  rw [this]; ring

/-- dense polynomial as a `PolyU` (exponents `E27`). -/
def toU (D : Dense) : PolyU := E27.zip D
lemma evalU_toU (D : Dense) (hD : D.length = 27) (x : Fin 3 → ℝ) : evalU (toU D) x = evalD D x := by
  match D, hD with
  | [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26], _ =>
    simp [toU, evalU, evalD, E27, dget, mono, Fin.sum_univ_three]; ring

lemma shD_len (ax : Fin 3 → Ax) (D : Dense) : (shD ax D).length = 27 := by simp [shD, sh2, E27]

/-- box check with the dense shift. -/
def boxTMD (sc : ℤ) (ax : Fin 3 → Ax) (T : TM) (P : Fin 3 → Dense) : Bool :=
  chkTM sc ((4 ^ ((ax 0).1 + (ax 1).1 + (ax 2).1) : ℕ) : ℤ) T (fun c => toU (shD ax (P c)))

theorem boxTMD_sound (sc : ℤ) (ax : Fin 3 → Ax) (T : TM) (P : Fin 3 → Dense) (h : boxTMD sc ax T P = true) :
    Encl T (fun u c => sc * evalD (P c) (tOf ax u)) := by
  have E := chkTM_sound _ _ _ _ h
  intro u hu c
  have := E u hu c
  simp only at this ⊢
  rw [evalU_toU _ (shD_len _ _), shD_eval] at this
  have h4 : (0 : ℝ) < 4 ^ ((ax 0).1 + (ax 1).1 + (ax 2).1) := by positivity
  push_cast at this
  rwa [div_mul_eq_mul_div, mul_comm (4 ^ _ : ℝ), ← mul_assoc, mul_div_assoc, div_self h4.ne', mul_one] at this

end AC
end N5Pilot
