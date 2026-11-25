/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Sparse integer polynomials in the variables `x 0, x 1, …` (a monomial is a sorted list of
  variable indices), with kernel-computable sum and product and their evaluation homomorphism.
  Correctness never depends on normal forms: `eval` commutes with every operation outright.
-/
module

public import N19Opt.Statement
public meta import N19Opt.Statement

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Pl

abbrev Mono := List ℕ
abbrev Poly := List (Mono × ℤ)

/-- Insert a variable into a sorted monomial. -/
def ins (a : ℕ) : Mono → Mono
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: ins a l

def mmul : Mono → Mono → Mono
  | [], m => m
  | a :: l, m => ins a (mmul l m)

/-- Add a term, merging with an equal monomial if present. -/
def addT (t : Mono × ℤ) : Poly → Poly
  | [] => [t]
  | s :: p => if s.1 = t.1 then (s.1, s.2 + t.2) :: p else s :: addT t p

def add (p q : Poly) : Poly := q.foldr addT p
def smul (c : ℤ) (p : Poly) : Poly := p.map fun t => (t.1, c * t.2)
def sub (p q : Poly) : Poly := add p (smul (-1) q)
def mulT (t : Mono × ℤ) (q : Poly) (acc : Poly) : Poly :=
  q.foldr (fun s a => addT (mmul t.1 s.1, t.2 * s.2) a) acc
def mul (p q : Poly) : Poly := p.foldr (fun t acc => mulT t q acc) []
def const (c : ℤ) : Poly := [([], c)]

noncomputable def evalM (m : Mono) (x : ℕ → ℝ) : ℝ := (m.map x).prod
noncomputable def eval (p : Poly) (x : ℕ → ℝ) : ℝ := (p.map fun t => (t.2 : ℝ) * evalM t.1 x).sum

variable (x : ℕ → ℝ)

lemma evalM_ins (a : ℕ) (m : Mono) : evalM (ins a m) x = x a * evalM m x := by
  induction m with
  | nil => simp [ins, evalM]
  | cons b l ih =>
    unfold ins
    split_ifs
    · simp [evalM]
    · simp only [evalM, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]; ring

lemma evalM_mmul (m n : Mono) : evalM (mmul m n) x = evalM m x * evalM n x := by
  induction m with
  | nil => simp [mmul, evalM]
  | cons a l ih =>
    simp only [mmul, evalM_ins, ih]
    simp [evalM]; ring

@[simp] lemma eval_nil : eval [] x = 0 := by simp [eval]

lemma eval_cons (t : Mono × ℤ) (p : Poly) : eval (t :: p) x = t.2 * evalM t.1 x + eval p x := by
  simp [eval]

lemma eval_addT (t : Mono × ℤ) (p : Poly) : eval (addT t p) x = t.2 * evalM t.1 x + eval p x := by
  induction p with
  | nil => simp [addT, eval_cons]
  | cons s p ih =>
    unfold addT
    split_ifs with h
    · simp only [eval_cons, h]; push_cast; ring
    · rw [eval_cons, eval_cons, ih]; ring

lemma eval_add (p q : Poly) : eval (add p q) x = eval p x + eval q x := by
  unfold add
  induction q with
  | nil => simp
  | cons t q ih => rw [List.foldr_cons, eval_addT, ih, eval_cons]; ring

lemma eval_smul (c : ℤ) (p : Poly) : eval (smul c p) x = c * eval p x := by
  induction p with
  | nil => simp [smul]
  | cons t p ih =>
    simp only [smul, List.map_cons] at ih ⊢
    rw [eval_cons, eval_cons, ih]; push_cast; ring

lemma eval_sub (p q : Poly) : eval (sub p q) x = eval p x - eval q x := by
  rw [sub, eval_add, eval_smul]; push_cast; ring

lemma eval_mulT (t : Mono × ℤ) (q acc : Poly) :
    eval (mulT t q acc) x = t.2 * evalM t.1 x * eval q x + eval acc x := by
  unfold mulT
  induction q with
  | nil => simp
  | cons s q ih =>
    rw [List.foldr_cons, eval_addT, ih, eval_cons, evalM_mmul]; push_cast; ring

lemma eval_mul (p q : Poly) : eval (mul p q) x = eval p x * eval q x := by
  unfold mul
  induction p with
  | nil => simp
  | cons t p ih => rw [List.foldr_cons, eval_mulT, ih, eval_cons]; ring

@[simp] lemma eval_const (c : ℤ) : eval (const c) x = c := by simp [const, eval, evalM]

/-! ### Vectors of polynomials -/

structure P3 where
  a : Poly
  b : Poly
  c : Poly

noncomputable def ev3 (v : P3) : Vec3 := ![eval v.a x, eval v.b x, eval v.c x]

def two : Poly := const 2

/-- `qapply` on polynomials (same formula). -/
def qapplyP (a b c d : Poly) (v : P3) : P3 :=
  ⟨add (add (mul (sub (sub (add (mul a a) (mul b b)) (mul c c)) (mul d d)) v.a)
      (mul (mul two (sub (mul b c) (mul a d))) v.b)) (mul (mul two (add (mul b d) (mul a c))) v.c),
   add (add (mul (mul two (add (mul b c) (mul a d))) v.a)
      (mul (sub (sub (add (mul a a) (mul c c)) (mul b b)) (mul d d)) v.b)) (mul (mul two (sub (mul c d) (mul a b))) v.c),
   add (add (mul (mul two (sub (mul b d) (mul a c))) v.a) (mul (mul two (add (mul c d) (mul a b))) v.b))
      (mul (sub (sub (add (mul a a) (mul d d)) (mul b b)) (mul c c)) v.c)⟩

lemma ev3_qapplyP (a b c d : Poly) (v : P3) :
    ev3 x (qapplyP a b c d v) = qapply (eval a x) (eval b x) (eval c x) (eval d x) (ev3 x v) := by
  funext m
  simp only [ev3, qapplyP, qapply, eval_add, eval_sub, eval_mul, two, eval_const]
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_ofNat] <;> ring

def crossP (u v : P3) : P3 :=
  ⟨sub (mul u.b v.c) (mul u.c v.b), sub (mul u.c v.a) (mul u.a v.c), sub (mul u.a v.b) (mul u.b v.a)⟩

def dotP (u v : P3) : Poly := add (add (mul u.a v.a) (mul u.b v.b)) (mul u.c v.c)

lemma ev3_crossP (u v : P3) : ev3 x (crossP u v) = cross (ev3 x u) (ev3 x v) := by
  funext m
  fin_cases m <;> simp [ev3, crossP, cross, eval_sub, eval_mul]

lemma eval_dotP (u v : P3) : eval (dotP u v) x = dot (ev3 x u) (ev3 x v) := by
  simp [dotP, dot, ev3, eval_add, eval_mul]

end Pl
end N19Opt
end SphereTriangles
