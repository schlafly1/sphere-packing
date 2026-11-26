/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The 63 constraint functions as slope expressions (`Kz.Ex`) in 7 local variables:
  `x 0 = u`, `x (1 + m) = w J m`, `x (4 + m) = w I m`.
-/
module

public import N19Opt.Kz.Slope
public meta import N19Opt.Kz.Slope
public import N19Opt.Directions
public meta import N19Opt.Directions

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

/-- Integer matrix of `qapply (quat i)` (row `m`, column `n`). -/
def qm (i : Fin 19) (m n : Fin 3) : ℤ :=
  let a := quat i 0; let b := quat i 1; let c := quat i 2; let d := quat i 3
  ![![a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)],
    ![2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)],
    ![2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]] m n

/-- `qapply (quat i) (refv u k)`, coordinate `m`: `qm m k + (Σₙ qm m n) u`. -/
def innerEx (i : Fin 19) (k m : Fin 3) : Ex :=
  .add (.cst (qm i m k)) (.mul (.cst (qm i m 0 + qm i m 1 + qm i m 2)) (.var 0))

/-- `qapply 1 w₀ w₁ w₂ y` with `w = x (b + ·)`. -/
def outerEx (b : ℕ) (y : Fin 3 → Ex) (m : Fin 3) : Ex :=
  let w0 := Ex.var b; let w1 := Ex.var (b + 1); let w2 := Ex.var (b + 2)
  let one := Ex.cst 1; let two := Ex.cst 2
  ![.add (.add (.mul (.sub (.sub (.add one (.mul w0 w0)) (.mul w1 w1)) (.mul w2 w2)) (y 0))
          (.mul (.mul two (.sub (.mul w0 w1) w2)) (y 1)))
        (.mul (.mul two (.add (.mul w0 w2) w1)) (y 2)),
    .add (.add (.mul (.mul two (.add (.mul w0 w1) w2)) (y 0))
          (.mul (.sub (.sub (.add one (.mul w1 w1)) (.mul w0 w0)) (.mul w2 w2)) (y 1)))
        (.mul (.mul two (.sub (.mul w1 w2) w0)) (y 2)),
    .add (.add (.mul (.mul two (.sub (.mul w0 w2) w1)) (y 0))
          (.mul (.mul two (.add (.mul w1 w2) w0)) (y 1)))
        (.mul (.sub (.sub (.add one (.mul w2 w2)) (.mul w0 w0)) (.mul w1 w1)) (y 2))] m

def vertEx (i : Fin 19) (k : Fin 3) (b : ℕ) (m : Fin 3) : Ex := outerEx b (innerEx i k) m

def crossEx (a c : Fin 3 → Ex) : Fin 3 → Ex :=
  ![.sub (.mul (a 1) (c 2)) (.mul (a 2) (c 1)), .sub (.mul (a 2) (c 0)) (.mul (a 0) (c 2)),
    .sub (.mul (a 0) (c 1)) (.mul (a 1) (c 0))]

def dotEx (a c : Fin 3 → Ex) : Ex := .add (.add (.mul (a 0) (c 0)) (.mul (a 1) (c 1))) (.mul (a 2) (c 2))

/-- `dot (nrmD (vert u w J) E) (vert u w I A)`. -/
def consEx (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3) : Ex :=
  dotEx (crossEx (vertEx J (E + 1) 1) (vertEx J (E + 2) 1)) (vertEx I A 4)

/-- The local point of `(u, w)` for the pair `(J, I)`. -/
noncomputable def locP (u : ℝ) (wJ wI : Vec3) (t : ℕ) : ℝ :=
  if t = 0 then u else if t < 4 then wJ (Fin.ofNat 3 (t - 1)) else wI (Fin.ofNat 3 (t - 4))

lemma ev_inner (i : Fin 19) (k m : Fin 3) (x : ℕ → ℝ) :
    ev (innerEx i k m) x = qapply (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refv (x 0) k) m := by
  fin_cases m <;> fin_cases k <;> simp [innerEx, ev, qm, qapply, refv] <;> ring

lemma ev_vert (i : Fin 19) (k : Fin 3) (b : ℕ) (x : ℕ → ℝ) (w : Vec3)
    (hw : ∀ m : Fin 3, x (b + m) = w m) (m : Fin 3) :
    ev (vertEx i k b m) x = qapply 1 (w 0) (w 1) (w 2)
      (qapply (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refv (x 0) k)) m := by
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at h0 h1 h2
  fin_cases m <;>
    simp only [vertEx, outerEx, ev, ev_inner, qapply, h0, h1, h2, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Int.cast_one, Int.cast_ofNat] <;> ring

lemma ev_cons (u : ℝ) (w : Fin 19 → Vec3) (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3) :
    ev (consEx J E I A) (locP u (w J) (w I)) = dot (nrmD (vert u w J) E) (vert u w I A) := by
  have hJ : ∀ m : Fin 3, locP u (w J) (w I) (1 + m) = w J m := by
    intro m; fin_cases m <;> simp [locP] <;> rfl
  have hI : ∀ m : Fin 3, locP u (w J) (w I) (4 + m) = w I m := by
    intro m; fin_cases m <;> simp [locP] <;> rfl
  have h0 : locP u (w J) (w I) 0 = u := by simp [locP]
  have vJ := fun k m => ev_vert J k 1 (locP u (w J) (w I)) (w J) hJ m
  have vI := fun m => ev_vert I A 4 (locP u (w J) (w I)) (w I) hI m
  rw [h0] at vJ vI
  simp only [consEx, dotEx, crossEx, ev, nrmD, dot, cross, vert,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, vJ, vI]

end Kz
end N19Opt
end SphereTriangles
