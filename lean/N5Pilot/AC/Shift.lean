/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.TMCheck
/-! Item 1, layer 3: exact Taylor shift `t_d = (M_d + R_d u_d) / 2^K_d` of a polynomial of degree ≤ 2 in each variable,
computed by the kernel.  `evalU (shiftP ax P) u = 4^(K0+K1+K2) * evalU P (tOf ax u)`. -/
namespace N5Pilot
namespace AC

open Finset

/-- an axis `(K, M, R)`: `t = (M + R u) / 2^K`. -/
abbrev Ax := ℕ × ℤ × ℤ
noncomputable def tAx (a : Ax) (x : ℝ) : ℝ := (a.2.1 + a.2.2 * x) / 2 ^ a.1
noncomputable def tOf (ax : Fin 3 → Ax) (u : Fin 3 → ℝ) : Fin 3 → ℝ := fun d => tAx (ax d) (u d)

/-- coefficient of `u^p` in `2^(K (2 - i)) (M + R u)^i` (`i ≤ 2`). -/
def w1 (a : Ax) (i p : ℕ) : ℤ :=
  match i, p with
  | 0, 0 => ((4 ^ a.1 : ℕ) : ℤ)
  | 1, 0 => ((2 ^ a.1 : ℕ) : ℤ) * a.2.1
  | 1, 1 => ((2 ^ a.1 : ℕ) : ℤ) * a.2.2
  | 2, 0 => a.2.1 * a.2.1
  | 2, 1 => 2 * a.2.1 * a.2.2
  | 2, 2 => a.2.2 * a.2.2
  | _, _ => 0

lemma w1_sum (a : Ax) (i : ℕ) (hi : i ≤ 2) (x : ℝ) :
    ∑ p : Fin 3, (w1 a i p : ℝ) * x ^ (p : ℕ) = 4 ^ a.1 * tAx a x ^ i := by
  have h2 : (2 : ℝ) ^ a.1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ a.1 = 2 ^ a.1 * 2 ^ a.1 := by rw [← mul_pow]; norm_num
  interval_cases i <;> simp [Fin.sum_univ_three, w1, tAx, h4] <;> field_simp <;> ring_nf

def E27 : List (ℕ × ℕ × ℕ) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),
   (1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),
   (2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,2,2)]

lemma E27_sum {β : Type} [AddCommMonoid β] (f : ℕ × ℕ × ℕ → β) :
    (E27.map f).sum = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, f (p, q, r) := by
  simp [E27, Fin.sum_univ_three, add_assoc]

def wt (ax : Fin 3 → Ax) (e o : ℕ × ℕ × ℕ) : ℤ := w1 (ax 0) e.1 o.1 * w1 (ax 1) e.2.1 o.2.1 * w1 (ax 2) e.2.2 o.2.2
def shiftCoef (ax : Fin 3 → Ax) (P : PolyU) (o : ℕ × ℕ × ℕ) : ℤ × ℤ :=
  (P.map fun t => (wt ax t.1 o * t.2.1, wt ax t.1 o * t.2.2)).sum
def shiftP (ax : Fin 3 → Ax) (P : PolyU) : PolyU := E27.map fun o => (o, shiftCoef ax P o)
def degOK (P : PolyU) : Bool := P.all fun t => decide (t.1.1 ≤ 2 ∧ t.1.2.1 ≤ 2 ∧ t.1.2.2 ≤ 2)

lemma zval_list_sum (L : List (ℤ × ℤ)) : zval L.sum = (L.map zval).sum := by
  induction L with
  | nil => simp [zval_zero]
  | cons a L ih => simp [zval_add, ih]

lemma term_shift (ax : Fin 3 → Ax) (e : ℕ × ℕ × ℕ) (he : e.1 ≤ 2 ∧ e.2.1 ≤ 2 ∧ e.2.2 ≤ 2) (u : Fin 3 → ℝ) :
    ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, (wt ax e (p, q, r) : ℝ) * mono (p, q, r) u
      = 4 ^ ((ax 0).1 + (ax 1).1 + (ax 2).1) * mono e (tOf ax u) := by
  have h := (w1_sum (ax 0) e.1 he.1 (u 0))
  have h' := (w1_sum (ax 1) e.2.1 he.2.1 (u 1))
  have h'' := (w1_sum (ax 2) e.2.2 he.2.2 (u 2))
  have : ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, (wt ax e (p, q, r) : ℝ) * mono (p, q, r) u
      = (∑ p : Fin 3, (w1 (ax 0) e.1 p : ℝ) * u 0 ^ (p : ℕ)) * (∑ q : Fin 3, (w1 (ax 1) e.2.1 q : ℝ) * u 1 ^ (q : ℕ))
        * (∑ r : Fin 3, (w1 (ax 2) e.2.2 r : ℝ) * u 2 ^ (r : ℕ)) := by
    simp only [wt, mono, Fin.sum_univ_three]; push_cast; ring
  rw [this, h, h', h'']; simp only [mono, tOf, pow_add]; ring

theorem shiftP_eval (ax : Fin 3 → Ax) (P : PolyU) (hP : degOK P = true) (u : Fin 3 → ℝ) :
    evalU (shiftP ax P) u = 4 ^ ((ax 0).1 + (ax 1).1 + (ax 2).1) * evalU P (tOf ax u) := by
  simp only [degOK, List.all_eq_true, decide_eq_true_eq] at hP
  have lhs : evalU (shiftP ax P) u = (P.map fun t => zval t.2 *
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, (wt ax t.1 (p, q, r) : ℝ) * mono (p, q, r) u).sum := by
    simp only [evalU, shiftP, List.map_map, Function.comp_def, shiftCoef, zval_list_sum]
    rw [E27_sum]
    clear hP
    induction P with
    | nil => simp
    | cons t P ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih, mul_sum]
      congr 1
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
      rw [zval_smul]; ring
  rw [lhs, evalU, ← List.sum_map_mul_left]
  congr 1; refine List.map_congr_left fun t ht => ?_
  rw [term_shift ax t.1 (hP t ht)]; ring


/-- box check: the TM `T` (scale `sc`) encloses `sc * P(t)` over the box `ax`. -/
def boxTM (sc : ℤ) (ax : Fin 3 → Ax) (T : TM) (P : Fin 3 → PolyU) : Bool :=
  degOK (P 0) && degOK (P 1) && degOK (P 2) &&
  chkTM sc ((4 ^ ((ax 0).1 + (ax 1).1 + (ax 2).1) : ℕ) : ℤ) T (fun c => shiftP ax (P c))

theorem boxTM_sound (sc : ℤ) (ax : Fin 3 → Ax) (T : TM) (P : Fin 3 → PolyU) (h : boxTM sc ax T P = true) :
    Encl T (fun u c => sc * evalU (P c) (tOf ax u)) := by
  simp only [boxTM, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, hc⟩ := h
  have E := chkTM_sound _ _ _ _ hc
  intro u hu c
  have hd : degOK (P c) = true := by fin_cases c <;> assumption
  have := E u hu c
  simp only [shiftP_eval ax (P c) hd u] at this
  have h4 : (0 : ℝ) < 4 ^ ((ax 0).1 + (ax 1).1 + (ax 2).1) := by positivity
  push_cast at this
  rwa [div_mul_eq_mul_div, mul_comm (4 ^ _ : ℝ), ← mul_assoc, mul_div_assoc, div_self h4.ne', mul_one] at this

end AC
end N5Pilot
