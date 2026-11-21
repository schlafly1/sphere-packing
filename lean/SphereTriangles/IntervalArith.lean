/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Verified rational interval arithmetic, cos/sin enclosures on |q| ≤ 4 (covers [0, π]) by
  double-angle range reduction, and the rounding check `roundOK` that discharges the
  ρ-hypothesis of `cell_not_disjoint` for the mid-pose vertex `Ry(d₀)Rz(σ₀)x`.
-/
module

public import SphereTriangles.IntervalTrig
public meta import SphereTriangles.IntervalTrig
public import SphereTriangles.PoseCell
public meta import SphereTriangles.PoseCell


@[expose] public section

namespace SphereTriangles.IV
open IntervalTrig

structure I where
  lo : ℚ
  hi : ℚ

def mem (x : ℝ) (a : I) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ a.hi

def const (q : ℚ) : I := ⟨q, q⟩
def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : I) : I := ⟨-a.hi, -a.lo⟩
def sub (a b : I) : I := add a (neg b)
def mul (a b : I) : I :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

lemma mem_const (q : ℚ) : mem q (const q) := ⟨le_rfl, le_rfl⟩

lemma mem_add {x y : ℝ} {a b : I} (hx : mem x a) (hy : mem y b) : mem (x + y) (add a b) := by
  simp only [mem, add, Rat.cast_add] at *; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mem_neg {x : ℝ} {a : I} (hx : mem x a) : mem (-x) (neg a) := by
  simp only [mem, neg, Rat.cast_neg] at *; constructor <;> linarith [hx.1, hx.2]

lemma mem_sub {x y : ℝ} {a b : I} (hx : mem x a) (hy : mem y b) : mem (x - y) (sub a b) := by
  rw [sub_eq_add_neg]; exact mem_add hx (mem_neg hy)

lemma mul_lo {a b c d x y : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  have key : min (a * y) (b * y) ≤ x * y := by
    rcases le_total 0 y with h | h
    · exact min_le_of_left_le (by nlinarith)
    · exact min_le_of_right_le (by nlinarith)
  have ha : min (a * c) (a * d) ≤ a * y := by
    rcases le_total 0 a with h | h
    · exact min_le_of_left_le (by nlinarith)
    · exact min_le_of_right_le (by nlinarith)
  have hb : min (b * c) (b * d) ≤ b * y := by
    rcases le_total 0 b with h | h
    · exact min_le_of_left_le (by nlinarith)
    · exact min_le_of_right_le (by nlinarith)
  exact (min_le_min ha hb).trans key

lemma mul_hi {a b c d x y : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have key : x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have ha : a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have hb : b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  exact key.trans (max_le_max ha hb)

lemma mem_mul {x y : ℝ} {a b : I} (hx : mem x a) (hy : mem y b) : mem (x * y) (mul a b) := by
  simp only [mem, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul] at *
  exact ⟨mul_lo hx.1 hx.2 hy.1 hy.2, mul_hi hx.1 hx.2 hy.1 hy.2⟩

/-! ### cos / sin on |q| ≤ 4 -/

def cos1 (q : ℚ) : I := ⟨cosLo q, cosHi q⟩
def sin1 (q : ℚ) : I := ⟨sinLo q, sinHi q⟩
/-- `cos 2t = 2 cos² t − 1` on intervals. -/
def dbl (c : I) : I := sub (mul (const 2) (mul c c)) (const 1)
def cos4 (q : ℚ) : I := dbl (dbl (cos1 (q / 4)))
/-- `sin 4t = 2·(2 sin t cos t)·(2cos² t − 1)`. -/
def sin4 (q : ℚ) : I :=
  mul (const 2) (mul (mul (const 2) (mul (sin1 (q / 4)) (cos1 (q / 4)))) (dbl (cos1 (q / 4))))

lemma mem_dbl {t : ℝ} {c : I} (h : mem (Real.cos t) c) : mem (Real.cos (2 * t)) (dbl c) := by
  rw [Real.cos_two_mul]
  have := mem_sub (mem_mul (mem_const 2) (mem_mul h h)) (mem_const 1)
  simpa [dbl, sq] using this

lemma q4 {q : ℚ} (hq : |q| ≤ 4) : |q / 4| ≤ 1 := by
  rw [abs_div]; norm_num; linarith

theorem cos4_mem (q : ℚ) (hq : |q| ≤ 4) : mem (Real.cos q) (cos4 q) := by
  have h1 : mem (Real.cos ((q / 4 : ℚ) : ℝ)) (cos1 (q / 4)) := cos_mem _ (q4 hq)
  have h2 := mem_dbl (mem_dbl h1)
  have e : (2 * (2 * ((q / 4 : ℚ) : ℝ))) = q := by push_cast; ring
  rw [e] at h2; exact h2

theorem sin4_mem (q : ℚ) (hq : |q| ≤ 4) : mem (Real.sin q) (sin4 q) := by
  have hc : mem (Real.cos ((q / 4 : ℚ) : ℝ)) (cos1 (q / 4)) := cos_mem _ (q4 hq)
  have hs : mem (Real.sin ((q / 4 : ℚ) : ℝ)) (sin1 (q / 4)) := sin_mem _ (q4 hq)
  set t : ℝ := ((q / 4 : ℚ) : ℝ)
  have e : Real.sin q = 2 * ((2 * (Real.sin t * Real.cos t)) * Real.cos (2 * t)) := by
    have : (q : ℝ) = 2 * (2 * t) := by simp only [t]; push_cast; ring
    rw [this, Real.sin_two_mul, Real.sin_two_mul]; ring
  rw [e]
  exact mem_mul (mem_const 2) (mem_mul (mem_mul (mem_const 2) (mem_mul hs hc)) (mem_dbl hc))

/-! ### Rotated-vertex enclosure and the rounding check -/

/-- Enclosure of `Rz(σ)x` from enclosures of `x` and of `cos σ`, `sin σ`. -/
def rotZI (c s : I) (X : Fin 3 → I) : Fin 3 → I :=
  ![sub (mul c (X 0)) (mul s (X 1)), add (mul s (X 0)) (mul c (X 1)), X 2]
/-- Enclosure of `Ry(d)x`. -/
def rotYI (c s : I) (X : Fin 3 → I) : Fin 3 → I :=
  ![add (mul c (X 0)) (mul s (X 2)), X 1, sub (mul (neg s) (X 0)) (mul c (X 2))] |>
  fun v => ![v 0, v 1, add (mul (neg s) (X 0)) (mul c (X 2))]

lemma mem_rotZ {σ : ℝ} {x : Vec3} {c s : I} {X : Fin 3 → I} (hc : mem (Real.cos σ) c)
    (hs : mem (Real.sin σ) s) (hx : ∀ i, mem (x i) (X i)) :
    ∀ i, mem ((rotZ σ).app x i) (rotZI c s X i) := by
  intro i; fin_cases i
  · exact mem_sub (mem_mul hc (hx 0)) (mem_mul hs (hx 1))
  · exact mem_add (mem_mul hs (hx 0)) (mem_mul hc (hx 1))
  · exact hx 2

lemma mem_rotY {d : ℝ} {x : Vec3} {c s : I} {X : Fin 3 → I} (hc : mem (Real.cos d) c)
    (hs : mem (Real.sin d) s) (hx : ∀ i, mem (x i) (X i)) :
    ∀ i, mem ((rotY d).app x i) (rotYI c s X i) := by
  intro i; fin_cases i
  · exact mem_add (mem_mul hc (hx 0)) (mem_mul hs (hx 2))
  · exact hx 1
  · have := mem_add (mem_mul (mem_neg hs) (hx 0)) (mem_mul hc (hx 2))
    simpa [rotY, rotYI, neg_mul] using this

/-- Worst-case distance of a point of `a` from `q`. -/
def err (a : I) (q : ℚ) : ℚ := max |a.lo - q| |a.hi - q|

lemma abs_sub_le_err {x : ℝ} {a : I} (q : ℚ) (h : mem x a) : |x - q| ≤ err a q := by
  simp only [err, Rat.cast_max, Rat.cast_abs, Rat.cast_sub]
  rcases le_total (q : ℝ) x with hq | hq
  · rw [abs_of_nonneg (by linarith)]
    exact le_max_of_le_right ((le_abs_self _).trans' (by linarith [h.2]))
  · rw [abs_of_nonpos (by linarith)]
    exact le_max_of_le_left ((neg_le_abs _).trans' (by linarith [h.1]))

/-- Rounding check: a vertex enclosed coordinatewise by `V` is within `ρ` of `Q/D`. -/
def roundOK (V : Fin 3 → I) (Q : Fin 3 → ℚ) (ρ : ℚ) : Bool :=
  decide (err (V 0) (Q 0) ^ 2 + err (V 1) (Q 1) ^ 2 + err (V 2) (Q 2) ^ 2 ≤ ρ ^ 2)

theorem roundOK_sound {v : Vec3} {V : Fin 3 → I} {Q : Fin 3 → ℚ} {ρ : ℚ}
    (hv : ∀ i, mem (v i) (V i)) (h : roundOK V Q ρ = true) :
    dot (fun i => v i - Q i) (fun i => v i - Q i) ≤ (ρ : ℝ) ^ 2 := by
  simp only [roundOK, decide_eq_true_eq] at h
  have hR : ((err (V 0) (Q 0) ^ 2 + err (V 1) (Q 1) ^ 2 + err (V 2) (Q 2) ^ 2 : ℚ) : ℝ)
      ≤ ((ρ ^ 2 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at hR
  have b : ∀ i, (v i - Q i) ^ 2 ≤ ((err (V i) (Q i) : ℚ) : ℝ) ^ 2 := by
    intro i
    have e := abs_sub_le_err (Q i) (hv i)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e 2
  simp only [dot]
  nlinarith [b 0, b 1, b 2]

end SphereTriangles.IV
