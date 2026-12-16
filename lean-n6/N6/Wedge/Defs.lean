/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Wedge checks, definitions: enclosures of RD3, N0, V0 (checked over atomBox2), the expression
G = ⟨E(τ_j) n, A E(τ_i) v⟩ with A = R_jᵀ R_i over 21 variables
[A (9), n (3), v (3), τ_i (3), τ_j (3)], the boxes, and a computable bisection-tree finder.
-/
import N6.Wedge.Data
import N6.Psatz.QI

namespace N6.Wedge

open Real SphereTriangles Matrix N6.Exist N6.Center N6.Flex N6.Psatz Interval64.KF RealFP
  RealFP.Roots

set_option linter.concreteInstances false

def rdQ (L : List (Int × Int)) (i : Nat) : QI :=
  let p := L.getD i (0, 0); ((p.1 : ℚ) / 10 ^ 12, (p.2 : ℚ) / 10 ^ 12)

def Rb (k : Fin 6) (r c : Fin 3) : QI := rdQ RbL (9 * k.val + 3 * r.val + c.val)
def Nb (a s : Fin 3) : QI := rdQ NbL (3 * a.val + s.val)
def Vb (p s : Fin 3) : QI := rdQ VbL (3 * p.val + s.val)

theorem rb_ok : ∀ k : Fin 6, ∀ r c : Fin 3, enclOK (frameE k r c) (Rb k r c) = true := by
  native_decide
theorem nb_ok : ∀ a s : Fin 3, enclOK (N0AE a s) (Nb a s) = true := by native_decide
theorem vb_ok : ∀ p s : Fin 3, enclOK (refAE p s) (Vb p s) = true := by native_decide

theorem Rb_mem (k : Fin 6) (r c : Fin 3) : (Rb k r c).Mem (RD3 k r c) := by
  have h := enclOK_mem (rb_ok k r c)
  have e : (frameE k r c).denote atomsS = RD3 k r c := by rw [← frameE_S]; rfl
  rwa [e] at h

theorem Nb_mem (a s : Fin 3) : (Nb a s).Mem (N0 a s) := by
  have h := enclOK_mem (nb_ok a s)
  have e : (N0AE a s).denote atomsS = N0 a s := by rw [← N0AE_S]; rfl
  rwa [e] at h

theorem Vb_mem (p s : Fin 3) : (Vb p s).Mem (V0 p s) := by
  have h := enclOK_mem (vb_ok p s)
  have e : (refAE p s).denote atomsS = V0 p s := by rw [← refAE_S]; rfl
  rwa [e] at h

/-- Enclosure of (R_jᵀ R_i) r c. -/
def Ab (j i : Fin 6) (r c : Fin 3) : QI := qsum 3 fun l => qmul (Rb j l r) (Rb i l c)

theorem Ab_mem (j i : Fin 6) (r c : Fin 3) : (Ab j i r c).Mem (((RD3 j)ᵀ * RD3 i) r c) := by
  rw [Matrix.mul_apply]
  exact mem_sum _ _ fun l => mem_mul (Rb_mem j l r) (Rb_mem i l c)

def wq : ℚ := 4363324 / 10 ^ 8

def bsW (m : Fin 18) (a' : Fin 3) : List (ℚ × ℚ) :=
  let i := (incs m).1; let p := (incs m).2.1; let j := (incs m).2.2.1
  [Ab j i 0 0, Ab j i 0 1, Ab j i 0 2, Ab j i 1 0, Ab j i 1 1, Ab j i 1 2,
    Ab j i 2 0, Ab j i 2 1, Ab j i 2 2, Nb a' 0, Nb a' 1, Nb a' 2, Vb p 0, Vb p 1, Vb p 2,
    (-wq, wq), (-wq, wq), (-wq, wq), (-wq, wq), (-wq, wq), (-wq, wq)]

def rotXE (a : IExpr) : Fin 3 → Fin 3 → IExpr :=
  ![![.rat 1, .rat 0, .rat 0], ![.rat 0, .cos a, .neg (.sin a)], ![.rat 0, .sin a, .cos a]]

theorem rotXE_denote (xs : List ℝ) (a : IExpr) : dm xs (rotXE a) = rotX (a.denote xs) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotXE, rotX, dm, IExpr.denote]

def EE (k : Nat) : Fin 3 → Fin 3 → IExpr :=
  matMulE (matMulE (rotXE (.var k)) (rotYE (.var (k + 1)))) (rotZE (.var (k + 2)))
def AV : Fin 3 → Fin 3 → IExpr := fun r c => .var (3 * r.val + c.val)
def VV (o : Nat) : Fin 3 → IExpr := fun s => .var (o + s.val)

def GE : IExpr := dotE (mulVecE (EE 18) (VV 9)) (mulVecE AV (mulVecE (EE 15) (VV 12)))

/-! ### Bisection-tree finder (untrusted; its output is checked by checkK) -/

def kmid (K : KI) : Nat := ((kf K.lo + kf K.hi) / 2).toBits.toNat

def widest (vars : List Nat) (env : List KI) : Nat :=
  (vars.foldl (fun (b : Nat × Float) i =>
    let K := env.getD i zeroK
    let w := kf K.hi - kf K.lo
    if w > b.2 then (i, w) else b) (0, -1)).1

def findCert (e : IExpr) (g : KI → Bool) (vars : List Nat) : Nat → List KI → Cert
  | 0, _ => .leaf
  | n + 1, env =>
    if g (evalK env e) then .leaf else
      let i := widest vars env
      let K := env.getD i zeroK
      let m := kmid K
      .split i m (findCert e g vars n (env.set i ⟨K.lo, m⟩))
        (findCert e g vars n (env.set i ⟨m, K.hi⟩))

def gW : KI → Bool := gGe (KI.ofRat (1 / 100)).hi

def angVars : List Nat := [15, 16, 17, 18, 19, 20]

def certW (m : Fin 18) (a' : Fin 3) : Cert := findCert GE gW angVars 16 (boxes (bsW m a'))

def wOK (m : Fin 18) (a' : Fin 3) : Bool := checkK GE gW (certW m a') (boxes (bsW m a'))

def certSize : Cert → Nat
  | .leaf => 1
  | .split _ _ l r => certSize l + certSize r

end N6.Wedge
