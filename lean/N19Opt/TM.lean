/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Degree-2 Taylor models over the integer polynomials of `N19Opt.Poly`: a pair `(p, b)` stands
  for a real number `F` with `|F - p(x)| ≤ b r³` whenever every `|x j| ≤ r ≤ 1/RD`.
  Products keep the terms of degree ≤ 2 exactly and bound the rest by absolute values.
-/
module

public import N19Opt.Poly
public meta import N19Opt.Poly

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Pl

/-- `1/RD` bounds the radius (`RD = 6666`, so `1/RD > 1.5·10⁻⁴`). -/
def RD : ℕ := 6666

/-- `⌈a / RDᵏ⌉`. -/
def cdv (a k : ℕ) : ℕ := (a + RD ^ k - 1) / RD ^ k

def N0 (p : Poly) : ℕ := (p.map fun t => cdv t.2.natAbs t.1.length).sum

def hiB (p q : Poly) : ℕ := (p.map fun t => (q.map fun s =>
    if 3 ≤ t.1.length + s.1.length then cdv (t.2.natAbs * s.2.natAbs) (t.1.length + s.1.length - 3)
    else 0).sum).sum

/-- Product truncated at degree 2. -/
def mulTr (p q : Poly) : Poly := p.foldr (fun t acc => q.foldr (fun s a =>
    if t.1.length + s.1.length ≤ 2 then addT (mmul t.1 s.1, t.2 * s.2) a else a) acc) []

abbrev TM := Poly × ℕ

def tmul (A B : TM) : TM :=
  (mulTr A.1 B.1, hiB A.1 B.1 + N0 A.1 * B.2 + N0 B.1 * A.2 + cdv (A.2 * B.2) 3)
def tadd (A B : TM) : TM := (add A.1 B.1, A.2 + B.2)
def tsub (A B : TM) : TM := (sub A.1 B.1, A.2 + B.2)

structure T3 where
  a : TM
  b : TM
  c : TM

def crossT (u v : T3) : T3 :=
  ⟨tsub (tmul u.b v.c) (tmul u.c v.b), tsub (tmul u.c v.a) (tmul u.a v.c),
    tsub (tmul u.a v.b) (tmul u.b v.a)⟩

def dotT (u v : T3) : TM := tadd (tadd (tmul u.a v.a) (tmul u.b v.b)) (tmul u.c v.c)

/-! ### Semantics -/

variable (x : ℕ → ℝ) (r : ℝ)

/-- The evaluation point lies in the cube of half-width `r ≤ 1/RD`. -/
def Ctx : Prop := 0 ≤ r ∧ r * RD ≤ 1 ∧ ∀ j, |x j| ≤ r

def Rep (F : ℝ) (A : TM) : Prop := |F - eval A.1 x| ≤ A.2 * r ^ 3

def Rep3 (v : Vec3) (A : T3) : Prop := Rep x r (v 0) A.a ∧ Rep x r (v 1) A.b ∧ Rep x r (v 2) A.c

variable {x r}

lemma RD_pos : (0 : ℝ) < RD := by unfold RD; norm_num

lemma abs_evalM_le (hc : Ctx x r) (m : Mono) : |evalM m x| ≤ r ^ m.length := by
  induction m with
  | nil => simp [evalM]
  | cons a l ih =>
    simp only [evalM, List.map_cons, List.prod_cons, List.length_cons, pow_succ] at ih ⊢
    rw [abs_mul, mul_comm (r ^ l.length)]
    exact mul_le_mul (hc.2.2 a) ih (abs_nonneg _) hc.1

lemma cdv_ge (a k : ℕ) : (a : ℝ) ≤ cdv a k * (RD : ℝ) ^ k := by
  have hD : 0 < RD ^ k := by unfold RD; positivity
  have h := Nat.div_add_mod (a + RD ^ k - 1) (RD ^ k)
  have hm := Nat.mod_lt (a + RD ^ k - 1) hD
  have : a ≤ cdv a k * RD ^ k := by unfold cdv; rw [mul_comm]; omega
  exact_mod_cast this

/-- `c rⁿ ≤ ⌈c / RD^(n-k)⌉ rᵏ` for `k ≤ n`. -/
lemma term_bound (hc : Ctx x r) (c n k : ℕ) (hk : k ≤ n) :
    (c : ℝ) * r ^ n ≤ cdv c (n - k) * r ^ k := by
  obtain ⟨hr0, hr1, -⟩ := hc
  have hn : n = k + (n - k) := by omega
  have hRD := RD_pos
  have e1 : r ^ n = r ^ k * r ^ (n - k) := by rw [← pow_add, ← hn]
  have h2 : r ^ (n - k) * (RD : ℝ) ^ (n - k) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) hr1
  have h3 := cdv_ge c (n - k)
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 _
  have hrn : 0 ≤ r ^ (n - k) := pow_nonneg hr0 _
  rw [e1]
  have : (c : ℝ) * r ^ (n - k) ≤ cdv c (n - k) := by
    calc (c : ℝ) * r ^ (n - k) ≤ cdv c (n - k) * (RD : ℝ) ^ (n - k) * r ^ (n - k) :=
          mul_le_mul_of_nonneg_right h3 hrn
      _ = cdv c (n - k) * (r ^ (n - k) * (RD : ℝ) ^ (n - k)) := by ring
      _ ≤ cdv c (n - k) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = cdv c (n - k) := mul_one _
  calc (c : ℝ) * (r ^ k * r ^ (n - k)) = (c * r ^ (n - k)) * r ^ k := by ring
    _ ≤ cdv c (n - k) * r ^ k := mul_le_mul_of_nonneg_right this hrk

lemma abs_sum_map_le {α : Type*} (l : List α) (f : α → ℝ) (g : α → ℝ) (h : ∀ a ∈ l, |f a| ≤ g a) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma eval_eq_sum (p : Poly) : eval p x = (p.map fun t => (t.2 : ℝ) * evalM t.1 x).sum := rfl

lemma abs_eval_le_N0 (hc : Ctx x r) (p : Poly) : |eval p x| ≤ N0 p := by
  rw [eval_eq_sum, N0]; push_cast; rw [List.map_map]
  apply abs_sum_map_le
  intro t _
  have h := term_bound hc t.2.natAbs t.1.length 0 (Nat.zero_le _)
  simp only [pow_zero, mul_one, Nat.sub_zero] at h
  rw [abs_mul]
  calc |(t.2 : ℝ)| * |evalM t.1 x| ≤ (t.2.natAbs : ℝ) * r ^ t.1.length := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left (abs_evalM_le hc _) (abs_nonneg _)
    _ ≤ _ := h

lemma eval_mulTr_inner (t : Mono × ℤ) (q acc : Poly) :
    eval (q.foldr (fun s a => if t.1.length + s.1.length ≤ 2 then addT (mmul t.1 s.1, t.2 * s.2) a
      else a) acc) x = (q.map fun s => if t.1.length + s.1.length ≤ 2 then
        (t.2 : ℝ) * s.2 * (evalM t.1 x * evalM s.1 x) else 0).sum + eval acc x := by
  induction q with
  | nil => simp
  | cons s q ihq =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [eval_addT, ihq, evalM_mmul]; push_cast; ring
    · rw [ihq]; ring

/-- Evaluation of a truncated product as a double sum. -/
lemma eval_mulTr (p q : Poly) : eval (mulTr p q) x = (p.map fun t => (q.map fun s =>
    if t.1.length + s.1.length ≤ 2 then (t.2 : ℝ) * s.2 * (evalM t.1 x * evalM s.1 x) else 0).sum).sum := by
  unfold mulTr
  induction p with
  | nil => simp
  | cons t p ih => rw [List.foldr_cons, List.map_cons, List.sum_cons, eval_mulTr_inner, ih]

lemma lsum_mul {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum * c = (l.map fun a => f a * c).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

lemma mul_lsum {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    c * (l.map f).sum = (l.map fun a => c * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

lemma lsum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

lemma eval_mul_sum (p q : Poly) : eval p x * eval q x = (p.map fun t => (q.map fun s =>
    (t.2 : ℝ) * s.2 * (evalM t.1 x * evalM s.1 x)).sum).sum := by
  rw [eval_eq_sum, eval_eq_sum, lsum_mul]
  congr 1; apply List.map_congr_left; intro t _
  rw [mul_lsum]; congr 1; apply List.map_congr_left; intro s _; ring

lemma hi_bound (hc : Ctx x r) (p q : Poly) :
    |eval p x * eval q x - eval (mulTr p q) x| ≤ hiB p q * r ^ 3 := by
  rw [eval_mul_sum, eval_mulTr, lsum_sub, hiB]
  push_cast
  rw [List.map_map, lsum_mul]
  apply abs_sum_map_le
  intro t _
  simp only [Function.comp]
  rw [lsum_sub]; push_cast; rw [List.map_map, lsum_mul]
  apply abs_sum_map_le
  intro s _
  by_cases h1 : t.1.length + s.1.length ≤ 2
  · have h3 : ¬ 3 ≤ t.1.length + s.1.length := by omega
    simp [h1, h3]
  · have h3 : 3 ≤ t.1.length + s.1.length := by omega
    simp only [Function.comp, h1, h3, ite_true, ite_false, sub_zero]
    have hb := term_bound hc (t.2.natAbs * s.2.natAbs) (t.1.length + s.1.length) 3 h3
    push_cast at hb ⊢
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hb
    rw [abs_mul, abs_mul]
    calc |(t.2 : ℝ)| * |(s.2 : ℝ)| * |evalM t.1 x * evalM s.1 x|
        ≤ |(t.2 : ℝ)| * |(s.2 : ℝ)| * r ^ (t.1.length + s.1.length) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_mul, pow_add]
          exact mul_le_mul (abs_evalM_le hc _) (abs_evalM_le hc _) (abs_nonneg _)
            (pow_nonneg hc.1 _)
      _ ≤ _ := hb

lemma rep_mul (hc : Ctx x r) {F G : ℝ} {A B : TM} (hA : Rep x r F A) (hB : Rep x r G B) :
    Rep x r (F * G) (tmul A B) := by
  unfold Rep tmul at *
  simp only
  have hh := hi_bound hc A.1 B.1
  have hp := abs_eval_le_N0 hc A.1
  have hq := abs_eval_le_N0 hc B.1
  have h6 := term_bound hc (A.2 * B.2) 6 3 (by norm_num)
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hc.1 3
  have e : F * G - eval (mulTr A.1 B.1) x = (F - eval A.1 x) * (G - eval B.1 x) +
      eval A.1 x * (G - eval B.1 x) + eval B.1 x * (F - eval A.1 x) +
      (eval A.1 x * eval B.1 x - eval (mulTr A.1 B.1) x) := by ring
  rw [e]
  have t1 : |(F - eval A.1 x) * (G - eval B.1 x)| ≤ cdv (A.2 * B.2) 3 * r ^ 3 := by
    rw [abs_mul]
    calc |F - eval A.1 x| * |G - eval B.1 x| ≤ (A.2 * r ^ 3) * (B.2 * r ^ 3) :=
          mul_le_mul hA hB (abs_nonneg _) (by positivity)
      _ = ((A.2 * B.2 : ℕ) : ℝ) * r ^ 6 := by push_cast; ring
      _ ≤ _ := h6
  have t2 : |eval A.1 x * (G - eval B.1 x)| ≤ N0 A.1 * (B.2 * r ^ 3) := by
    rw [abs_mul]; exact mul_le_mul hp hB (abs_nonneg _) (by positivity)
  have t3 : |eval B.1 x * (F - eval A.1 x)| ≤ N0 B.1 * (A.2 * r ^ 3) := by
    rw [abs_mul]; exact mul_le_mul hq hA (abs_nonneg _) (by positivity)
  have := abs_add_le ((F - eval A.1 x) * (G - eval B.1 x) + eval A.1 x * (G - eval B.1 x) +
      eval B.1 x * (F - eval A.1 x)) (eval A.1 x * eval B.1 x - eval (mulTr A.1 B.1) x)
  have := abs_add_le ((F - eval A.1 x) * (G - eval B.1 x) + eval A.1 x * (G - eval B.1 x))
      (eval B.1 x * (F - eval A.1 x))
  have := abs_add_le ((F - eval A.1 x) * (G - eval B.1 x)) (eval A.1 x * (G - eval B.1 x))
  push_cast
  nlinarith

lemma rep_add {F G : ℝ} {A B : TM} (hA : Rep x r F A) (hB : Rep x r G B) :
    Rep x r (F + G) (tadd A B) := by
  unfold Rep tadd at *
  simp only [eval_add]; push_cast
  have := abs_add_le (F - eval A.1 x) (G - eval B.1 x)
  have e : F + G - (eval A.1 x + eval B.1 x) = (F - eval A.1 x) + (G - eval B.1 x) := by ring
  rw [e]; linarith

lemma rep_sub {F G : ℝ} {A B : TM} (hA : Rep x r F A) (hB : Rep x r G B) :
    Rep x r (F - G) (tsub A B) := by
  unfold Rep tsub at *
  simp only [eval_sub]; push_cast
  have := abs_sub (F - eval A.1 x) (G - eval B.1 x)
  have e : F - G - (eval A.1 x - eval B.1 x) = (F - eval A.1 x) - (G - eval B.1 x) := by ring
  rw [e]; linarith

lemma rep_exact (p : Poly) : Rep x r (eval p x) (p, 0) := by simp [Rep]

lemma rep3_cross (hc : Ctx x r) {u v : Vec3} {U V : T3} (hu : Rep3 x r u U) (hv : Rep3 x r v V) :
    Rep3 x r (cross u v) (crossT U V) := by
  obtain ⟨u0, u1, u2⟩ := hu
  obtain ⟨v0, v1, v2⟩ := hv
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cross, crossT, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact rep_sub (rep_mul hc u1 v2) (rep_mul hc u2 v1)
  · exact rep_sub (rep_mul hc u2 v0) (rep_mul hc u0 v2)
  · exact rep_sub (rep_mul hc u0 v1) (rep_mul hc u1 v0)

lemma rep_dot (hc : Ctx x r) {u v : Vec3} {U V : T3} (hu : Rep3 x r u U) (hv : Rep3 x r v V) :
    Rep x r (dot u v) (dotT U V) := by
  obtain ⟨u0, u1, u2⟩ := hu
  obtain ⟨v0, v1, v2⟩ := hv
  have : dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by simp [dot]
  rw [this]
  exact rep_add (rep_add (rep_mul hc u0 v0) (rep_mul hc u1 v1)) (rep_mul hc u2 v2)

end Pl
end N19Opt
end SphereTriangles
