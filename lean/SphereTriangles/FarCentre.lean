/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 4 (cont.): `CentreBound` from the box data. For a box t ∈ [tlo, thi], |ψ − ψm| ≤ wp, the
  replay bounds the distance from cen t ψ to the reference centre C = cen tm ψm by
  Dc = arccos g_min, g_min = min(g tlo, g thi), g s = cos tm cos s + cos(min wp π) sin tm sin s
  (used only when g_min ≥ 0), or by the south-pole cap Dc = π − tlo with C = −N
  (`filter_and_tighten` of the former Python far search `n5_far.py`; see docs/HISTORY.md). Reference centres are exact reals here.
  Not covered: the `hypot(wt, max_sin·wp)` branch taken when g_min < 0.
-/
module

public import SphereTriangles.FarCoords
public meta import SphereTriangles.FarCoords


@[expose] public section

namespace SphereTriangles.Far

noncomputable def gfun (tm cw s : ℝ) : ℝ := Real.cos tm * Real.cos s + cw * Real.sin tm * Real.sin s

/-- Sinusoid interpolation identity. -/
lemma gfun_interp (tm cw a b t : ℝ) :
    Real.sin (b - a) * gfun tm cw t =
      Real.sin (b - t) * gfun tm cw a + Real.sin (t - a) * gfun tm cw b := by
  simp only [gfun, Real.sin_sub]; ring

lemma sin_add_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ Real.pi) :
    Real.sin (u + v) ≤ Real.sin u + Real.sin v := by
  rw [Real.sin_add]
  have su := Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith)
  have sv := Real.sin_nonneg_of_nonneg_of_le_pi hv (by linarith)
  nlinarith [Real.cos_le_one u, Real.cos_le_one v]

/-- On an interval of length < π, a nonnegative lower bound at both endpoints holds inside. -/
lemma gfun_ge_min {tm cw a b t m : ℝ} (hπ : b - a < Real.pi) (ht : a ≤ t ∧ t ≤ b)
    (hm : 0 ≤ m) (ha : m ≤ gfun tm cw a) (hb : m ≤ gfun tm cw b) : m ≤ gfun tm cw t := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hab | hab
  · have : t = a := le_antisymm (hab ▸ ht.2) ht.1
    rw [this]; exact ha
  have hs : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hπ
  have i := gfun_interp tm cw a b t
  have s1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b - t) (by linarith)
  have s2 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t - a) (by linarith)
  have sa := sin_add_ge (by linarith : 0 ≤ b - t) (by linarith : 0 ≤ t - a) (by linarith)
  rw [show b - t + (t - a) = b - a by ring] at sa
  by_contra hc; push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left ha s1, mul_le_mul_of_nonneg_left hb s2]

lemma dot_cen (t ψ tm ψm : ℝ) :
    dot (cen t ψ) (cen tm ψm) =
      Real.cos t * Real.cos tm + Real.sin t * Real.sin tm * Real.cos (ψ - ψm) := by
  simp only [dot, cen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Real.cos_sub]; ring

lemma cos_ge_cw {d wp : ℝ} (hd : |d| ≤ wp) : Real.cos (min wp Real.pi) ≤ Real.cos d := by
  rw [← Real.cos_abs d]
  rcases le_total wp Real.pi with h | h
  · rw [min_eq_left h]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) h hd
  · rw [min_eq_right h, Real.cos_pi]; exact Real.neg_one_le_cos _

lemma dot_cen_ge {t ψ tm ψm wp : ℝ} (ht : 0 ≤ t ∧ t ≤ Real.pi) (htm : 0 ≤ tm ∧ tm ≤ Real.pi)
    (hψ : |ψ - ψm| ≤ wp) :
    gfun tm (Real.cos (min wp Real.pi)) t ≤ dot (cen t ψ) (cen tm ψm) := by
  rw [dot_cen, gfun]
  have s := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi htm.1 htm.2)
  nlinarith [mul_le_mul_of_nonneg_left (cos_ge_cw hψ) s]

lemma arccos_anti {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.arccos b ≤ Real.arccos a :=
  Real.strictAntiOn_arccos.antitoneOn ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab

/-- Concavity branch: Dc = arccos(min(g tlo, g thi)) when that minimum is ≥ 0. -/
theorem centre_bound_arccos {t ψ tm ψm tlo thi wp m : ℝ}
    (hb : 0 ≤ tlo ∧ thi ≤ Real.pi) (hπ : thi - tlo < Real.pi) (ht : tlo ≤ t ∧ t ≤ thi)
    (htm : 0 ≤ tm ∧ tm ≤ Real.pi) (hψ : |ψ - ψm| ≤ wp) (hm : 0 ≤ m)
    (hlo : m ≤ gfun tm (Real.cos (min wp Real.pi)) tlo)
    (hhi : m ≤ gfun tm (Real.cos (min wp Real.pi)) thi) :
    sdist (cen t ψ) (cen tm ψm) ≤ Real.arccos m := by
  have g := gfun_ge_min hπ ht hm hlo hhi
  have d := dot_cen_ge (t := t) (ψ := ψ) ⟨by linarith, by linarith⟩ htm hψ
  have u := (dot_mem (cen_unit t ψ) (cen_unit tm ψm)).2
  exact arccos_anti (by linarith) (by linarith) u

def S : Vec3 := ![0, 0, -1]

/-- South-pole branch: with C = −N, Dc = π − tlo. -/
theorem centre_bound_south {t ψ tlo : ℝ} (ht : tlo ≤ t ∧ t ≤ Real.pi) (h0 : 0 ≤ tlo) :
    sdist (cen t ψ) S ≤ Real.pi - tlo := by
  have : dot (cen t ψ) S = Real.cos (Real.pi - t) := by
    simp [dot, cen, S, Real.cos_pi_sub]
  rw [sdist, this, Real.arccos_cos (by linarith) (by linarith)]; linarith

end SphereTriangles.Far
