/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The 63 constraint functions at `u = uLow` as Taylor models in the 54 shifted Cayley
  coordinates `x (3(i-1)+m) = w i m - what i m` (`i = 1..18`): every vertex is an exact quadratic
  polynomial, and `consRep` shows that `consTM` represents `10³⁴² · dot (nrmD …) (vert …)`.
-/
module

public import N19Opt.TM
public meta import N19Opt.TM
public import N19Opt.Directions
public meta import N19Opt.Directions

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Pl

/-- `uLow · 10²⁴`. -/
def U1Z : ℤ := 282855496711863651359103

lemma uLow_eq : uLow = (U1Z : ℝ) / 10 ^ 24 := by unfold uLow U1Z; push_cast; ring

def refvZ (k m : Fin 3) : ℤ := (if m = k then 10 ^ 24 else 0) + U1Z

def qapplyZ (a b c d : ℤ) (x0 x1 x2 : ℤ) : ℤ × ℤ × ℤ :=
  ((a*a+b*b-c*c-d*d) * x0 + 2*(b*c-a*d) * x1 + 2*(b*d+a*c) * x2,
    2*(b*c+a*d) * x0 + (a*a-b*b+c*c-d*d) * x1 + 2*(c*d-a*b) * x2,
    2*(b*d-a*c) * x0 + 2*(c*d+a*b) * x1 + (a*a-b*b-c*c+d*d) * x2)

/-- `10²⁴ · qapply (quat i) (refv uLow k)`, exactly. -/
def innerZ (i : Fin 19) (k : Fin 3) : ℤ × ℤ × ℤ :=
  qapplyZ (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refvZ k 0) (refvZ k 1) (refvZ k 2)

def var (i : Fin 19) (m : Fin 3) : ℕ := 3 * (i.val - 1) + m.val

/-- `10⁴⁵ · w i m` as a polynomial in the shifted coordinates. -/
def wP (i : Fin 19) (m : Fin 3) : Poly :=
  if i = 0 then const (whatZ i m) else [([], whatZ i m), ([var i m], 10 ^ 45)]

def vertP (i : Fin 19) (k : Fin 3) : P3 :=
  qapplyP (const (10 ^ 45)) (wP i 0) (wP i 1) (wP i 2)
    ⟨const (innerZ i k).1, const (innerZ i k).2.1, const (innerZ i k).2.2⟩

def vTM (i : Fin 19) (k : Fin 3) : T3 :=
  ⟨((vertP i k).a, 0), ((vertP i k).b, 0), ((vertP i k).c, 0)⟩

/-- Taylor model of `10³⁴² · dot (nrmD (vert uLow w J) E) (vert uLow w I A)`. -/
def consTM (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3) : TM :=
  dotT (crossT (vTM J (E + 1)) (vTM J (E + 2))) (vTM I A)

/-- Shifted coordinates. -/
noncomputable def xOf (w : Fin 19 → Vec3) (j : ℕ) : ℝ :=
  if h : j < 54 then w ⟨j / 3 + 1, by omega⟩ ⟨j % 3, by omega⟩ - what ⟨j / 3 + 1, by omega⟩ ⟨j % 3, by omega⟩
  else 0

lemma xOf_var (w : Fin 19 → Vec3) (i : Fin 19) (m : Fin 3) (hi : i ≠ 0) :
    xOf w (var i m) = w i m - what i m := by
  have hi' : 1 ≤ i.val := by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · exact absurd (Fin.ext h) hi
    · exact h
  have h54 : var i m < 54 := by unfold var; have := i.isLt; have := m.isLt; omega
  have e1 : (⟨var i m / 3 + 1, by omega⟩ : Fin 19) = i := by
    ext; simp only [var]; have := m.isLt; omega
  have e2 : (⟨var i m % 3, by omega⟩ : Fin 3) = m := by
    ext; simp only [var]; have := m.isLt; omega
  unfold xOf; rw [dite_cond_eq_true (eq_true h54), e1, e2]

lemma what_zero (m : Fin 3) : what 0 m = 0 := by
  have : whatZ 0 m = 0 := by fin_cases m <;> rfl
  simp [what, this]

lemma eval_wP (w : Fin 19 → Vec3) (hw0 : w 0 = 0) (i : Fin 19) (m : Fin 3) :
    eval (wP i m) (xOf w) = 10 ^ 45 * w i m := by
  unfold wP
  split_ifs with h
  · subst h
    have : whatZ 0 m = 0 := by fin_cases m <;> rfl
    simp [this, hw0]
  · rw [eval_cons, eval_cons, eval_nil]
    simp only [evalM, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one]
    rw [xOf_var w i m h]
    unfold what; push_cast; field_simp; ring

lemma qapply_smul (a b c d s t : ℝ) (v : Vec3) :
    qapply (s * a) (s * b) (s * c) (s * d) (fun m => t * v m) =
      fun m => s ^ 2 * t * qapply a b c d v m := by
  funext m; fin_cases m <;> simp [qapply] <;> ring

lemma inner_eq (i : Fin 19) (k : Fin 3) :
    (![((innerZ i k).1 : ℝ), ((innerZ i k).2.1 : ℝ), ((innerZ i k).2.2 : ℝ)] : Vec3) =
      fun m => 10 ^ 24 * qapply (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refv uLow k) m := by
  have hr : refv uLow k = fun m => (refvZ k m : ℝ) / 10 ^ 24 := by
    funext m; unfold refv refvZ; rw [uLow_eq]; split_ifs <;> push_cast <;> ring
  rw [hr]
  funext m
  fin_cases m <;> simp [innerZ, qapplyZ, qapply] <;> ring

lemma ev3_vertP (w : Fin 19 → Vec3) (hw0 : w 0 = 0) (i : Fin 19) (k : Fin 3) :
    ev3 (xOf w) (vertP i k) = fun m => 10 ^ 114 * vert uLow w i k m := by
  unfold vertP
  rw [ev3_qapplyP, eval_wP w hw0, eval_wP w hw0, eval_wP w hw0, eval_const]
  have hv : ev3 (xOf w) ⟨const (innerZ i k).1, const (innerZ i k).2.1, const (innerZ i k).2.2⟩ =
      ![((innerZ i k).1 : ℝ), ((innerZ i k).2.1 : ℝ), ((innerZ i k).2.2 : ℝ)] := by
    simp [ev3]
  rw [hv, inner_eq]
  have e : ((10 ^ 45 : ℤ) : ℝ) = 10 ^ 45 * 1 := by push_cast; ring
  rw [e, qapply_smul]
  funext m; unfold vert; ring

lemma rep3_vTM (w : Fin 19 → Vec3) (hw0 : w 0 = 0) (r : ℝ) (i : Fin 19) (k : Fin 3) :
    Rep3 (xOf w) r (fun m => 10 ^ 114 * vert uLow w i k m) (vTM i k) := by
  have h := ev3_vertP w hw0 i k
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [ev3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [vTM]; rw [← h0]; exact rep_exact _
  · simp only [vTM]; rw [← h1]; exact rep_exact _
  · simp only [vTM]; rw [← h2]; exact rep_exact _

lemma dot_cross_smul (s : ℝ) (a b c : Vec3) :
    dot (cross (fun m => s * a m) (fun m => s * b m)) (fun m => s * c m) = s ^ 3 * dot (cross a b) c := by
  simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma consRep (w : Fin 19 → Vec3) (hw0 : w 0 = 0) (r : ℝ) (hc : Ctx (xOf w) r)
    (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3) :
    Rep (xOf w) r (10 ^ 342 * dot (nrmD (vert uLow w J) E) (vert uLow w I A)) (consTM J E I A) := by
  have h := rep_dot hc (rep3_cross hc (rep3_vTM w hw0 r J (E + 1)) (rep3_vTM w hw0 r J (E + 2)))
    (rep3_vTM w hw0 r I A)
  have e : dot (cross (fun m => 10 ^ 114 * vert uLow w J (E + 1) m)
      (fun m => 10 ^ 114 * vert uLow w J (E + 2) m)) (fun m => 10 ^ 114 * vert uLow w I A m) =
      10 ^ 342 * dot (nrmD (vert uLow w J) E) (vert uLow w I A) := by
    rw [dot_cross_smul, nrmD, ← pow_mul]
  rw [e] at h
  exact h

/-! ### Replacing a Taylor model by a checked literal -/

def chkC (T L : TM) : Bool := (sub T.1 L.1).all (fun t => t.2 == 0) && decide (T.2 ≤ L.2)

lemma eval_allZero (x : ℕ → ℝ) (p : Poly) (h : p.all (fun t => t.2 == 0) = true) : eval p x = 0 := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [eval_cons, ih h.2, h.1]; simp

lemma rep_of_chkC {x : ℕ → ℝ} {r F : ℝ} (hc : Ctx x r) {T L : TM} (hT : Rep x r F T)
    (h : chkC T L = true) : Rep x r F L := by
  simp only [chkC, Bool.and_eq_true, decide_eq_true_eq] at h
  have e := eval_allZero x _ h.1
  rw [eval_sub, sub_eq_zero] at e
  unfold Rep at *
  rw [← e]
  have : (T.2 : ℝ) ≤ L.2 := by exact_mod_cast h.2
  have h3 : 0 ≤ r ^ 3 := pow_nonneg hc.1 3
  nlinarith

end Pl
end N19Opt
end SphereTriangles
