/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import N5Far.Comp
/-!
# Fixed-point interval arithmetic (kernel-computable, no floats)

A number is an integer `a` read as the real `a / S` with `S = 2 ^ 80`. An interval `⟨lo, hi⟩` stands for the
real interval `[lo / S, hi / S]`. Every operation rounds outward (floor for lower ends, ceiling for upper ends,
via `Int` Euclidean division by a positive divisor), and each operation has a soundness lemma `mem_*`:
if the arguments contain `x`, `y`, the result contains `f x y`. Everything is plain `Int` arithmetic, so the
kernel evaluates it with its built-in big-number support (`decide +kernel`; no compiled evaluation is trusted).
-/
namespace N5Far


lemma S_eq : S = 2 ^ 80 := by norm_num [S]
lemma S_posZ : 0 < S := by norm_num [S]
lemma S_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_posZ

/-- the real number represented by a fixed-point integer -/
noncomputable def R (a : Int) : ℝ := (a : ℝ) / S

lemma R_le_R {a b : Int} (h : a ≤ b) : R a ≤ R b := by
  unfold R; exact div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

lemma R_lt_R {a b : Int} (h : a < b) : R a < R b := by
  unfold R; exact div_lt_div_of_pos_right (by exact_mod_cast h) S_pos

lemma R_add (a b : Int) : R (a + b) = R a + R b := by unfold R; push_cast; ring
lemma R_neg (a : Int) : R (-a) = -R a := by unfold R; push_cast; ring
lemma R_sub (a b : Int) : R (a - b) = R a - R b := by unfold R; push_cast; ring
lemma R_S : R S = 1 := by unfold R; exact div_self S_pos.ne'
lemma R_zero : R 0 = 0 := by simp [R]

/-- floor division by a positive integer, as a real inequality -/
lemma ediv_le (a d : Int) (hd : 0 < d) : ((a / d : Int) : ℝ) ≤ (a : ℝ) / d := by
  have h := Int.ediv_mul_le a (ne_of_gt hd)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']; exact_mod_cast h


lemma le_cdiv (a d : Int) (hd : 0 < d) : (a : ℝ) / d ≤ ((cdiv a d : Int) : ℝ) := by
  have := ediv_le (-a) d hd
  unfold cdiv; push_cast at this ⊢; rw [neg_div] at this; linarith

/-- the corner bound for a product of two real intervals -/
lemma mul_corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  have m1 := min_le_left (min (a * c) (a * d)) (min (b * c) (b * d))
  have m2 := min_le_right (min (a * c) (a * d)) (min (b * c) (b * d))
  have m11 := min_le_left (a * c) (a * d); have m12 := min_le_right (a * c) (a * d)
  have m21 := min_le_left (b * c) (b * d); have m22 := min_le_right (b * c) (b * d)
  have M1 := le_max_left (max (a * c) (a * d)) (max (b * c) (b * d))
  have M2 := le_max_right (max (a * c) (a * d)) (max (b * c) (b * d))
  have M11 := le_max_left (a * c) (a * d); have M12 := le_max_right (a * c) (a * d)
  have M21 := le_max_left (b * c) (b * d); have M22 := le_max_right (b * c) (b * d)
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have h1 : a * y ≤ x * y := by nlinarith
      rcases le_total 0 a with ha | ha
      · have : a * c ≤ a * y := by nlinarith
        linarith
      · have : a * d ≤ a * y := by nlinarith
        linarith
    · have h1 : b * y ≤ x * y := by nlinarith
      rcases le_total 0 b with hb | hb
      · have : b * c ≤ b * y := by nlinarith
        linarith
      · have : b * d ≤ b * y := by nlinarith
        linarith
  · rcases le_total 0 y with hy0 | hy0
    · have h1 : x * y ≤ b * y := by nlinarith
      rcases le_total 0 b with hb | hb
      · have : b * y ≤ b * d := by nlinarith
        linarith
      · have : b * y ≤ b * c := by nlinarith
        linarith
    · have h1 : x * y ≤ a * y := by nlinarith
      rcases le_total 0 a with ha | ha
      · have : a * y ≤ a * d := by nlinarith
        linarith
      · have : a * y ≤ a * c := by nlinarith
        linarith


namespace Iv

/-- `x` lies in the interval -/
def Mem (I : Iv) (x : ℝ) : Prop := R I.lo ≤ x ∧ x ≤ R I.hi


lemma mem_add {I J : Iv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (add I J).Mem (x + y) := by
  unfold Mem at *; simp only [add, R_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mem_neg {I : Iv} {x : ℝ} (hx : I.Mem x) : (neg I).Mem (-x) := by
  unfold Mem at *; simp only [neg, R_neg]; constructor <;> linarith [hx.1, hx.2]

lemma mem_sub {I J : Iv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (sub I J).Mem (x - y) := by
  unfold Mem at *; simp only [sub, R_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma R_mul_R (a b : Int) : R a * R b = ((a * b : Int) : ℝ) / S / S := by
  unfold R; push_cast; field_simp

lemma R_ediv_S (a : Int) : R (a / S) ≤ (a : ℝ) / S / S := by
  unfold R; exact div_le_div_of_nonneg_right (ediv_le a S S_posZ) S_pos.le

lemma R_cdiv_S (a : Int) : (a : ℝ) / S / S ≤ R (cdiv a S) := by
  unfold R; exact div_le_div_of_nonneg_right (le_cdiv a S S_posZ) S_pos.le

lemma monoSS : Monotone (fun t : Int => (t : ℝ) / S / S) := by
  intro a b h; simp only
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le) S_pos.le

lemma mem_mul {I J : Iv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (mul I J).Mem (x * y) := by
  have h := mul_corners hx hy
  simp only [R_mul_R] at h
  have e1 := monoSS.map_min (a := min (I.lo * J.lo) (I.lo * J.hi)) (b := min (I.hi * J.lo) (I.hi * J.hi))
  have e2 := monoSS.map_min (a := I.lo * J.lo) (b := I.lo * J.hi)
  have e3 := monoSS.map_min (a := I.hi * J.lo) (b := I.hi * J.hi)
  have f1 := monoSS.map_max (a := max (I.lo * J.lo) (I.lo * J.hi)) (b := max (I.hi * J.lo) (I.hi * J.hi))
  have f2 := monoSS.map_max (a := I.lo * J.lo) (b := I.lo * J.hi)
  have f3 := monoSS.map_max (a := I.hi * J.lo) (b := I.hi * J.hi)
  rw [e2, e3] at e1; rw [f2, f3] at f1
  unfold Mem mul; simp only
  constructor
  · exact (R_ediv_S _).trans (e1 ▸ h.1)
  · exact (f1 ▸ h.2).trans (R_cdiv_S _)

lemma mem_sq {I : Iv} {x : ℝ} (hx : I.Mem x) : (sq I).Mem (x ^ 2) := by
  obtain ⟨h1, h2⟩ := hx
  have q := fun a b : Int => R_mul_R a b
  unfold sq Mem
  split_ifs with ha hb
  · have h0 : 0 ≤ R I.lo := by unfold R; exact div_nonneg (by exact_mod_cast ha) S_pos.le
    constructor
    · refine (R_ediv_S _).trans ?_; rw [← q]; nlinarith
    · refine le_trans ?_ (R_cdiv_S _); rw [← q]; nlinarith
  · have h0 : R I.hi ≤ 0 := by unfold R; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb) S_pos.le
    constructor
    · refine (R_ediv_S _).trans ?_; rw [← q]; nlinarith
    · refine le_trans ?_ (R_cdiv_S _); rw [← q]; nlinarith
  · constructor
    · simp [R_zero]; positivity
    · refine le_trans ?_ (R_cdiv_S _)
      have := monoSS.map_max (a := I.lo * I.lo) (b := I.hi * I.hi); rw [this, ← q, ← q]
      rcases le_total 0 x with h | h
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)

lemma mem_smul (n : Int) {I : Iv} {x : ℝ} (hx : I.Mem x) : (smul n I).Mem ((n : ℝ) * x) := by
  obtain ⟨h1, h2⟩ := hx
  have e : ∀ a : Int, R (n * a) = (n : ℝ) * R a := fun a => by unfold R; push_cast; ring
  unfold smul Mem
  split_ifs with hn
  · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [e]; constructor <;> nlinarith
  · have : (n : ℝ) ≤ 0 := by push Not at hn; exact_mod_cast hn.le
    simp only [e]; constructor <;> nlinarith

lemma mem_divInt {I : Iv} {x : ℝ} (hx : I.Mem x) {d : Int} (hd : 0 < d) : (divInt I d).Mem (x / d) := by
  obtain ⟨h1, h2⟩ := hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold divInt Mem R at *
  constructor
  · refine le_trans (div_le_div_of_nonneg_right (ediv_le _ d hd) S_pos.le) ?_
    rw [div_div, mul_comm, ← div_div]; exact div_le_div_of_nonneg_right h1 hd'.le
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdiv _ d hd) S_pos.le)
    rw [div_div, mul_comm, ← div_div]; exact div_le_div_of_nonneg_right h2 hd'.le

lemma mem_meet {I J : Iv} {x : ℝ} (hI : I.Mem x) (hJ : J.Mem x) : (meet I J).Mem x := by
  unfold Mem meet at *; simp only
  constructor
  · rcases le_total I.lo J.lo with h | h
    · rw [max_eq_right h]; exact hJ.1
    · rw [max_eq_left h]; exact hI.1
  · rcases le_total I.hi J.hi with h | h
    · rw [min_eq_left h]; exact hI.2
    · rw [min_eq_right h]; exact hJ.2

lemma mem_widen {I : Iv} {x : ℝ} (hx : I.Mem x) {e : Int} (he : 0 ≤ e) : (widen I e).Mem x := by
  unfold Mem widen at *; simp only [R_sub, R_add]
  have : 0 ≤ R e := by unfold R; exact div_nonneg (by exact_mod_cast he) S_pos.le
  constructor <;> linarith [hx.1, hx.2]

lemma mem_pt (a : Int) : (pt a).Mem (R a) := ⟨le_rfl, le_rfl⟩

lemma mem_one : one.Mem 1 := by unfold one Mem; rw [R_S]; exact ⟨le_rfl, le_rfl⟩

lemma mem_ofRat (p q : Int) (hq : 0 < q) : (ofRat p q).Mem ((p : ℝ) / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold ofRat Mem R
  have e : (p : ℝ) / q = ((p * S : Int) : ℝ) / q / S := by
    have := S_pos.ne'; push_cast; field_simp
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (ediv_le _ q hq) S_pos.le,
    div_le_div_of_nonneg_right (le_cdiv _ q hq) S_pos.le⟩

lemma pos_of_mem {I : Iv} {x : ℝ} (hx : I.Mem x) (h : 0 < I.lo) : 0 < x :=
  lt_of_lt_of_le (by rw [← R_zero]; exact R_lt_R h) hx.1

/-- the hull of an interval with a point (used for bounds that are only known up to a constant) -/
lemma Mem.le_hi {I : Iv} {x : ℝ} (hx : I.Mem x) : x ≤ R I.hi := hx.2
lemma Mem.lo_le {I : Iv} {x : ℝ} (hx : I.Mem x) : R I.lo ≤ x := hx.1

end Iv
end N5Far

namespace N5Far.Iv
lemma mem_widen_of_near {I : Iv} {v x : ℝ} (hv : I.Mem v) {e : Int} (h : |x - v| ≤ R e) : (widen I e).Mem x := by
  unfold Mem widen at *; simp only [R_sub, R_add]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith [hv.1, hv.2]
end N5Far.Iv
