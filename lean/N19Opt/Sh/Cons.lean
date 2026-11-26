/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The 63 constraint functions at the level `u = uStar` (the 24-digit ceiling of `uFeas`) as
  Taylor models in the 54 shifted coordinates. Same construction as `N19Opt.Cons` (which works at
  `u = uLow`); only the level changes.
-/
module

public import N19Opt.Cons
public meta import N19Opt.Cons

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Sh

open Pl

/-- `uStar · 10²⁴`. -/
def U2Z : ℤ := 282855496711863651363865

/-- The level of the localization theorem: `⌈uFeas⌉` at 24 digits. -/
noncomputable def uStar : ℝ := (282855496711863651363865 : ℝ) / 10 ^ 24

lemma uStar_eq : uStar = (U2Z : ℝ) / 10 ^ 24 := by unfold uStar U2Z; push_cast; ring

def refvZS (k m : Fin 3) : ℤ := (if m = k then 10 ^ 24 else 0) + U2Z

/-- `10²⁴ · qapply (quat i) (refv uStar k)`, exactly. -/
def innerZS (i : Fin 19) (k : Fin 3) : ℤ × ℤ × ℤ :=
  qapplyZ (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refvZS k 0) (refvZS k 1) (refvZS k 2)

def vertPS (i : Fin 19) (k : Fin 3) : P3 :=
  qapplyP (const (10 ^ 45)) (wP i 0) (wP i 1) (wP i 2)
    ⟨const (innerZS i k).1, const (innerZS i k).2.1, const (innerZS i k).2.2⟩

def vTMS (i : Fin 19) (k : Fin 3) : T3 :=
  ⟨((vertPS i k).a, 0), ((vertPS i k).b, 0), ((vertPS i k).c, 0)⟩

/-- Taylor model of `10³⁴² · dot (nrmD (vert uStar w J) E) (vert uStar w I A)`. -/
def consTMS (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3) : TM :=
  dotT (crossT (vTMS J (E + 1)) (vTMS J (E + 2))) (vTMS I A)

lemma inner_eqS (i : Fin 19) (k : Fin 3) :
    (![((innerZS i k).1 : ℝ), ((innerZS i k).2.1 : ℝ), ((innerZS i k).2.2 : ℝ)] : Vec3) =
      fun m => 10 ^ 24 * qapply (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refv uStar k) m := by
  have hr : refv uStar k = fun m => (refvZS k m : ℝ) / 10 ^ 24 := by
    funext m; unfold refv refvZS; rw [uStar_eq]; split_ifs <;> push_cast <;> ring
  rw [hr]
  funext m
  fin_cases m <;> simp [innerZS, qapplyZ, qapply] <;> ring

lemma ev3_vertPS (w : Fin 19 → Vec3) (hw0 : w 0 = 0) (i : Fin 19) (k : Fin 3) :
    ev3 (xOf w) (vertPS i k) = fun m => 10 ^ 114 * vert uStar w i k m := by
  unfold vertPS
  rw [ev3_qapplyP, eval_wP w hw0, eval_wP w hw0, eval_wP w hw0, eval_const]
  have hv : ev3 (xOf w) ⟨const (innerZS i k).1, const (innerZS i k).2.1, const (innerZS i k).2.2⟩ =
      ![((innerZS i k).1 : ℝ), ((innerZS i k).2.1 : ℝ), ((innerZS i k).2.2 : ℝ)] := by
    simp [ev3]
  rw [hv, inner_eqS]
  have e : ((10 ^ 45 : ℤ) : ℝ) = 10 ^ 45 * 1 := by push_cast; ring
  rw [e, qapply_smul]
  funext m; unfold vert; ring

lemma rep3_vTMS (w : Fin 19 → Vec3) (hw0 : w 0 = 0) (r : ℝ) (i : Fin 19) (k : Fin 3) :
    Rep3 (xOf w) r (fun m => 10 ^ 114 * vert uStar w i k m) (vTMS i k) := by
  have h := ev3_vertPS w hw0 i k
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [ev3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [vTMS]; rw [← h0]; exact rep_exact _
  · simp only [vTMS]; rw [← h1]; exact rep_exact _
  · simp only [vTMS]; rw [← h2]; exact rep_exact _

lemma consRepS (w : Fin 19 → Vec3) (hw0 : w 0 = 0) (r : ℝ) (hc : Ctx (xOf w) r)
    (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3) :
    Rep (xOf w) r (10 ^ 342 * dot (nrmD (vert uStar w J) E) (vert uStar w I A)) (consTMS J E I A) := by
  have h := rep_dot hc (rep3_cross hc (rep3_vTMS w hw0 r J (E + 1)) (rep3_vTMS w hw0 r J (E + 2)))
    (rep3_vTMS w hw0 r I A)
  have e : dot (cross (fun m => 10 ^ 114 * vert uStar w J (E + 1) m)
      (fun m => 10 ^ 114 * vert uStar w J (E + 2) m)) (fun m => 10 ^ 114 * vert uStar w I A m) =
      10 ^ 342 * dot (nrmD (vert uStar w J) E) (vert uStar w I A) := by
    rw [dot_cross_smul, nrmD, ← pow_mul]
  rw [e] at h
  exact h

end Sh
end N19Opt
end SphereTriangles
