/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Verified rational interval arithmetic for the N = 19 box checks (the operations and the `mem_*`
  lemmas follow `SphereTriangles.IntervalArith`), lifted to vectors, `qapply`, `cross` and `dot`.
-/
module

public import N19Opt.Statement
public meta import N19Opt.Statement

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Iv

/-- Fixed-point scale `10⁶⁰`: an interval `⟨lo, hi⟩` encloses `x` when `lo ≤ x·S ≤ hi`. -/
def S : ℤ := 10 ^ 60

lemma S_pos : (0 : ℝ) < S := by unfold S; positivity

structure I where
  lo : ℤ
  hi : ℤ

def mem (x : ℝ) (a : I) : Prop := (a.lo : ℝ) ≤ x * S ∧ x * S ≤ a.hi

/-- Exact integer constant. -/
def constZ (z : ℤ) : I := ⟨z * S, z * S⟩
def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : I) : I := ⟨-a.hi, -a.lo⟩
def sub (a b : I) : I := add a (neg b)
def fdiv (m : ℤ) : ℤ := m / S
def cdiv (m : ℤ) : ℤ := -((-m) / S)
def mul (a b : I) : I :=
  ⟨fdiv (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))),
   cdiv (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))⟩

lemma mem_constZ (z : ℤ) : mem (z : ℝ) (constZ z) := by
  simp only [mem, constZ, Int.cast_mul]; exact ⟨le_rfl, le_rfl⟩

lemma mem_of_eq (x : ℝ) (z : ℤ) (h : x * S = z) : mem x ⟨z, z⟩ := by
  simp only [mem]; rw [h]; exact ⟨le_rfl, le_rfl⟩

lemma mem_add {x y : ℝ} {a b : I} (hx : mem x a) (hy : mem y b) : mem (x + y) (add a b) := by
  simp only [mem, add, Int.cast_add] at *; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

lemma mem_neg {x : ℝ} {a : I} (hx : mem x a) : mem (-x) (neg a) := by
  simp only [mem, neg, Int.cast_neg] at *; constructor <;> nlinarith [hx.1, hx.2]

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
  calc min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ min (a * y) (b * y) :=
        min_le_min ha hb
    _ ≤ x * y := key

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
  calc x * y ≤ max (a * y) (b * y) := key
    _ ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := max_le_max ha hb

lemma fdiv_le (m : ℤ) : ((fdiv m : ℤ) : ℝ) ≤ (m : ℝ) / S := by
  have hS : (0 : ℤ) < S := by unfold S; positivity
  have h := Int.ediv_mul_le m hS.ne'
  rw [le_div_iff₀ S_pos]; unfold fdiv; exact_mod_cast h

lemma le_cdiv (m : ℤ) : (m : ℝ) / S ≤ ((cdiv m : ℤ) : ℝ) := by
  have hS : (0 : ℤ) < S := by unfold S; positivity
  have h := Int.ediv_mul_le (-m) hS.ne'
  rw [div_le_iff₀ S_pos]; unfold cdiv
  have : (((-m) / S : ℤ) : ℝ) * S ≤ -(m : ℝ) := by exact_mod_cast h
  push_cast; linarith

lemma mem_mul {x y : ℝ} {a b : I} (hx : mem x a) (hy : mem y b) : mem (x * y) (mul a b) := by
  simp only [mem, mul] at *
  have hlo := mul_lo hx.1 hx.2 hy.1 hy.2
  have hhi := mul_hi hx.1 hx.2 hy.1 hy.2
  have e : x * y * S = (x * S) * (y * S) / S := by field_simp [S_pos.ne']
  rw [e]
  constructor
  · refine le_trans (fdiv_le _) ?_
    apply div_le_div_of_nonneg_right _ S_pos.le
    push_cast; exact hlo
  · refine le_trans ?_ (le_cdiv _)
    apply div_le_div_of_nonneg_right _ S_pos.le
    push_cast; exact hhi

/-- Interval vectors. -/
abbrev IV3 := Fin 3 → I

def memV (x : Vec3) (X : IV3) : Prop := ∀ m, mem (x m) (X m)

def two : I := constZ 2

lemma mem_two : mem (2 : ℝ) two := by
  have h := mem_constZ 2; simp only [Int.cast_ofNat] at h; exact h

def qapplyI (a b c d : I) (X : IV3) : IV3 :=
  ![add (add (mul (sub (sub (add (mul a a) (mul b b)) (mul c c)) (mul d d)) (X 0))
          (mul (mul two (sub (mul b c) (mul a d))) (X 1)))
        (mul (mul two (add (mul b d) (mul a c))) (X 2)),
    add (add (mul (mul two (add (mul b c) (mul a d))) (X 0))
          (mul (sub (sub (add (mul a a) (neg (mul b b))) (neg (mul c c))) (mul d d)) (X 1)))
        (mul (mul two (sub (mul c d) (mul a b))) (X 2)),
    add (add (mul (mul two (sub (mul b d) (mul a c))) (X 0))
          (mul (mul two (add (mul c d) (mul a b))) (X 1)))
        (mul (sub (sub (add (mul a a) (neg (mul b b))) (mul c c)) (neg (mul d d))) (X 2))]

lemma mem_qapply {a b c d : ℝ} {A B C D : I} {x : Vec3} {X : IV3} (ha : mem a A) (hb : mem b B)
    (hc : mem c C) (hd : mem d D) (hx : memV x X) : memV (qapply a b c d x) (qapplyI A B C D X) := by
  intro m
  have e1 : a * a - b * b + c * c - d * d = a * a + -(b * b) - -(c * c) - d * d := by ring
  have e2 : a * a - b * b - c * c + d * d = a * a + -(b * b) - c * c - -(d * d) := by ring
  fin_cases m
  · exact mem_add (mem_add (mem_mul (mem_sub (mem_sub (mem_add (mem_mul ha ha) (mem_mul hb hb))
      (mem_mul hc hc)) (mem_mul hd hd)) (hx 0)) (mem_mul (mem_mul mem_two (mem_sub (mem_mul hb hc)
      (mem_mul ha hd))) (hx 1))) (mem_mul (mem_mul mem_two (mem_add (mem_mul hb hd) (mem_mul ha hc))) (hx 2))
  · show mem (2*(b*c+a*d) * x 0 + (a*a-b*b+c*c-d*d) * x 1 + 2*(c*d-a*b) * x 2) _
    rw [e1]
    exact mem_add (mem_add (mem_mul (mem_mul mem_two (mem_add (mem_mul hb hc) (mem_mul ha hd))) (hx 0))
      (mem_mul (mem_sub (mem_sub (mem_add (mem_mul ha ha) (mem_neg (mem_mul hb hb)))
        (mem_neg (mem_mul hc hc))) (mem_mul hd hd)) (hx 1)))
      (mem_mul (mem_mul mem_two (mem_sub (mem_mul hc hd) (mem_mul ha hb))) (hx 2))
  · show mem (2*(b*d-a*c) * x 0 + 2*(c*d+a*b) * x 1 + (a*a-b*b-c*c+d*d) * x 2) _
    rw [e2]
    exact mem_add (mem_add (mem_mul (mem_mul mem_two (mem_sub (mem_mul hb hd) (mem_mul ha hc))) (hx 0))
      (mem_mul (mem_mul mem_two (mem_add (mem_mul hc hd) (mem_mul ha hb))) (hx 1)))
      (mem_mul (mem_sub (mem_sub (mem_add (mem_mul ha ha) (mem_neg (mem_mul hb hb)))
        (mem_mul hc hc)) (mem_neg (mem_mul hd hd))) (hx 2))

def crossI (X Y : IV3) : IV3 :=
  ![sub (mul (X 1) (Y 2)) (mul (X 2) (Y 1)),
    sub (mul (X 2) (Y 0)) (mul (X 0) (Y 2)),
    sub (mul (X 0) (Y 1)) (mul (X 1) (Y 0))]

lemma mem_cross {x y : Vec3} {X Y : IV3} (hx : memV x X) (hy : memV y Y) :
    memV (cross x y) (crossI X Y) := by
  intro m; fin_cases m
  · exact mem_sub (mem_mul (hx 1) (hy 2)) (mem_mul (hx 2) (hy 1))
  · exact mem_sub (mem_mul (hx 2) (hy 0)) (mem_mul (hx 0) (hy 2))
  · exact mem_sub (mem_mul (hx 0) (hy 1)) (mem_mul (hx 1) (hy 0))

def dotI (X Y : IV3) : I := add (add (mul (X 0) (Y 0)) (mul (X 1) (Y 1))) (mul (X 2) (Y 2))

lemma mem_dot {x y : Vec3} {X Y : IV3} (hx : memV x X) (hy : memV y Y) : mem (dot x y) (dotI X Y) :=
  mem_add (mem_add (mem_mul (hx 0) (hy 0)) (mem_mul (hx 1) (hy 1))) (mem_mul (hx 2) (hy 2))

def linI (X Y : IV3) : IV3 := fun m => add (X m) (Y m)

lemma mem_lin {x y : Vec3} {X Y : IV3} (hx : memV x X) (hy : memV y Y) :
    memV (lin 1 x 1 y) (linI X Y) := by
  intro m; simp only [lin, one_mul]; exact mem_add (hx m) (hy m)

def refvI (U : I) (k : Fin 3) : IV3 := fun m => add (constZ (if m = k then 1 else 0)) U

lemma mem_refv {u : ℝ} {U : I} (hu : mem u U) (k : Fin 3) : memV (refv u k) (refvI U k) := by
  intro m
  have h := mem_add (mem_constZ (if m = k then 1 else 0)) hu
  show mem ((if m = k then 1 else 0) + u) (add (constZ (if m = k then 1 else 0)) U)
  split_ifs at h ⊢ <;> simpa using h

lemma pos_of_mem {x : ℝ} {a : I} (h : mem x a) (hlo : 0 < a.lo) : 0 < x := by
  have h1 : (0 : ℝ) < x * S := lt_of_lt_of_le (by exact_mod_cast hlo) h.1
  exact pos_of_mul_pos_left h1 S_pos.le

lemma neg_of_mem {x : ℝ} {a : I} (h : mem x a) (hhi : a.hi < 0) : x < 0 := by
  have h1 : x * S < 0 := lt_of_le_of_lt h.2 (by exact_mod_cast hhi)
  by_contra hx; push Not at hx; nlinarith [S_pos]

end Iv
end N19Opt
end SphereTriangles
