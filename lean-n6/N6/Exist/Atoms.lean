/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Interval data for the existence part (b6). The antiprism vertices are written in 13 "atoms"
(sr, cr, the 9 entries of R₀ = Ry(t*) Rz(φ*), and the C₂ axis u₀, u₁), each enclosed in a
rational interval by a realfp check over StarBox. Incidences are then realfp `IExpr`s in the
atoms, small enough to evaluate quickly.
-/
import N6.Star
import N6.Exist.Rot

namespace N6.Exist

open Real SphereTriangles Interval64.KF RealFP RealFP.Roots N6.Center Matrix

set_option linter.concreteInstances false

/-! ### Real side -/

noncomputable def refAt (sr cr : ℝ) : Fin 3 → Vec3 :=
  ![![sr, 0, cr], ![-sr / 2, √3 / 2 * sr, cr], ![-sr / 2, -(√3 / 2 * sr), cr]]

theorem refVerts_eq (θ : ℝ) : refVerts θ =
    refAt (√((1 - edgeCosOfAngle θ) * 2 / 3)) (√(1 - √((1 - edgeCosOfAngle θ) * 2 / 3) ^ 2)) := rfl

noncomputable def r1 : Matrix (Fin 3) (Fin 3) ℝ := rotZ (2 * π / 3)
noncomputable def r2 : Matrix (Fin 3) (Fin 3) ℝ := rotZ (4 * π / 3)

noncomputable def frameAt (R : Matrix (Fin 3) (Fin 3) ℝ) (u0 u1 : ℝ) :
    Fin 6 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => R | 1 => r1 * R | 2 => r2 * R | 3 => C2u u0 u1 * R
  | 4 => r1 * C2u u0 u1 * R | 5 => r2 * C2u u0 u1 * R

theorem C2_eq (θ t φ : ℝ) : C2 θ t φ = C2u (c2Axis θ t φ 0) (c2Axis θ t φ 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C2, C2u, c2Axis]

/-- The atoms at the antiprism parameters. -/
noncomputable def srs : ℝ := √((1 - edgeCosOfAngle thetaStar) * 2 / 3)
noncomputable def crs : ℝ := √(1 - srs ^ 2)
noncomputable def Rs : Matrix (Fin 3) (Fin 3) ℝ := R0 starParam.2.1 starParam.2.2
noncomputable def u0s : ℝ := c2Axis starParam.1 starParam.2.1 starParam.2.2 0
noncomputable def u1s : ℝ := c2Axis starParam.1 starParam.2.1 starParam.2.2 1

theorem frameD3_eq (k : Fin 6) : frameD3 k = frameAt Rs u0s u1s k := by
  fin_cases k <;> simp only [frameD3, frameAt, C2_eq, Rs, u0s, u1s, r1, r2] <;> rfl

theorem antiprismVerts_eq (k : Fin 6) (p : Fin 3) :
    antiprismVerts k p = frameAt Rs u0s u1s k *ᵥ refAt srs crs p := by
  rw [antiprismVerts, frameD3_eq, refVerts_eq]; rfl

def atomList (sr cr : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (u0 u1 : ℝ) : List ℝ :=
  [sr, cr, R 0 0, R 0 1, R 0 2, R 1 0, R 1 1, R 1 2, R 2 0, R 2 1, R 2 2, u0, u1]

noncomputable def atomsS : List ℝ := atomList srs crs Rs u0s u1s

/-! ### IExpr side, over the atoms -/

def RvE : Fin 3 → Fin 3 → IExpr := fun i j => .var (2 + 3 * i.val + j.val)

def matMulE (A B : Fin 3 → Fin 3 → IExpr) : Fin 3 → Fin 3 → IExpr :=
  fun i j => .add (.add (.mul (A i 0) (B 0 j)) (.mul (A i 1) (B 1 j))) (.mul (A i 2) (B 2 j))

def C2uE (a b : IExpr) : Fin 3 → Fin 3 → IExpr :=
  fun i j => .sub (.mul (.mul (.rat 2) ((![a, b, .rat 0] : Fin 3 → IExpr) i))
    ((![a, b, .rat 0] : Fin 3 → IExpr) j)) (.rat (if i = j then 1 else 0))

def a120 : IExpr := .div (.mul (.rat 2) .pi) (.rat 3)
def a240 : IExpr := .div (.mul (.rat 4) .pi) (.rat 3)

def frameE : Fin 6 → Fin 3 → Fin 3 → IExpr
  | 0 => RvE | 1 => matMulE (rotZE a120) RvE | 2 => matMulE (rotZE a240) RvE
  | 3 => matMulE (C2uE (.var 11) (.var 12)) RvE
  | 4 => matMulE (matMulE (rotZE a120) (C2uE (.var 11) (.var 12))) RvE
  | 5 => matMulE (matMulE (rotZE a240) (C2uE (.var 11) (.var 12))) RvE

def refAE (p : Fin 3) : Fin 3 → IExpr :=
  ![![.var 0, .rat 0, .var 1],
    ![.div (.neg (.var 0)) (.rat 2), .mul (.div s3E (.rat 2)) (.var 0), .var 1],
    ![.div (.neg (.var 0)) (.rat 2), .neg (.mul (.div s3E (.rat 2)) (.var 0)), .var 1]] p

def vertE (k : Fin 6) (p : Fin 3) : Fin 3 → IExpr := mulVecE (frameE k) (refAE p)

/-- dot(cross(v_A a, v_A b), v_B q): an edge-normal incidence. -/
def incE (A : Fin 6) (a b : Fin 3) (B : Fin 6) (q : Fin 3) : IExpr :=
  dotE (crossE (vertE A a) (vertE A b)) (vertE B q)

/-- dot(Σ v_A - Σ v_B, v_C q): the separating plane for the far pairs. -/
def planeE (A B C : Fin 6) (q : Fin 3) : IExpr :=
  dotE (fun i => .sub (.add (.add (vertE A 0 i) (vertE A 1 i)) (vertE A 2 i))
    (.add (.add (vertE B 0 i) (vertE B 1 i)) (vertE B 2 i))) (vertE C q)

section denote
variable [ExtTbl] [ExtSem]

theorem matMulE_denote (xs : List ℝ) (A B : Fin 3 → Fin 3 → IExpr) :
    dm xs (matMulE A B) = dm xs A * dm xs B := by
  ext i j; simp [matMulE, dm, Matrix.mul_apply, Fin.sum_univ_three, IExpr.denote]

theorem C2uE_denote (xs : List ℝ) (a b : IExpr) :
    dm xs (C2uE a b) = C2u (a.denote xs) (b.denote xs) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C2uE, C2u, dm, IExpr.denote]

variable (sr cr : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (u0 u1 : ℝ)

theorem RvE_denote : dm (atomList sr cr R u0 u1) RvE = R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [RvE, dm, IExpr.denote, atomList]

theorem C2uE_denote' :
    dm (atomList sr cr R u0 u1) (C2uE (.var 11) (.var 12)) = C2u u0 u1 := by
  rw [C2uE_denote]; simp [IExpr.denote, atomList]

theorem a120_denote (xs : List ℝ) : a120.denote xs = 2 * π / 3 := by simp [a120, IExpr.denote]
theorem a240_denote (xs : List ℝ) : a240.denote xs = 4 * π / 3 := by simp [a240, IExpr.denote]

theorem frameE_denote (k : Fin 6) : dm (atomList sr cr R u0 u1) (frameE k) = frameAt R u0 u1 k := by
  fin_cases k <;>
    simp only [frameE, frameAt, matMulE_denote, rotZE_denote, a120_denote, a240_denote, RvE_denote,
      C2uE_denote', r1, r2]

theorem refAE_denote (p : Fin 3) : dv (atomList sr cr R u0 u1) (refAE p) = refAt sr cr p := by
  funext i
  fin_cases p <;> fin_cases i <;> simp [refAE, refAt, dv, s3E, IExpr.denote, atomList]

theorem vertE_denote (k : Fin 6) (p : Fin 3) :
    dv (atomList sr cr R u0 u1) (vertE k p) = frameAt R u0 u1 k *ᵥ refAt sr cr p := by
  rw [vertE, mulVecE_denote, frameE_denote, refAE_denote]

theorem incE_denote (A : Fin 6) (a b : Fin 3) (B : Fin 6) (q : Fin 3) :
    (incE A a b B q).denote (atomList sr cr R u0 u1) =
      dot (cross (frameAt R u0 u1 A *ᵥ refAt sr cr a) (frameAt R u0 u1 A *ᵥ refAt sr cr b))
        (frameAt R u0 u1 B *ᵥ refAt sr cr q) := by
  rw [incE, dotE_denote, crossE_denote, vertE_denote, vertE_denote, vertE_denote]

theorem planeE_denote (A B C : Fin 6) (q : Fin 3) :
    (planeE A B C q).denote (atomList sr cr R u0 u1) =
      dot ((frameAt R u0 u1 A *ᵥ refAt sr cr 0 + frameAt R u0 u1 A *ᵥ refAt sr cr 1 +
          frameAt R u0 u1 A *ᵥ refAt sr cr 2) - (frameAt R u0 u1 B *ᵥ refAt sr cr 0 +
          frameAt R u0 u1 B *ᵥ refAt sr cr 1 + frameAt R u0 u1 B *ᵥ refAt sr cr 2))
        (frameAt R u0 u1 C *ᵥ refAt sr cr q) := by
  rw [planeE, dotE_denote, vertE_denote]
  congr 1
  funext i
  have h := fun k p => congrFun (vertE_denote sr cr R u0 u1 k p) i
  simp only [dv] at h
  simp only [dv, IExpr.denote, h, Pi.add_apply, Pi.sub_apply]

end denote

/-! ### Atom enclosures over StarBox (IExprs in θ, t, φ) -/

def R0E : Fin 3 → Fin 3 → IExpr := matMulE (rotYE vt) (rotZE vφ)
def nE : Fin 3 → IExpr := mulVecE R0E (crossE (refE 2) (refE 0))
def ρE : IExpr := .sqrt (.add (.pow (nE 0) 2) (.pow (nE 1) 2))
def u0E : IExpr := .div (nE 1) ρE
def u1E : IExpr := .div (.neg (nE 0)) ρE

/-- Each atom as an expression in [θ, t, φ]. -/
def atomE : List IExpr :=
  [srE, crE, R0E 0 0, R0E 0 1, R0E 0 2, R0E 1 0, R0E 1 1, R0E 1 2, R0E 2 0, R0E 2 1, R0E 2 2, u0E, u1E]

def atomBox : List (ℚ × ℚ) :=
  [(8542597260/10^10, 8542597280/10^10),
   (5198464368/10^10, 5198464388/10^10),
   (4642558648/10^10, 4642558668/10^10),
   (-2267005023/10^10, -2267005003/10^10),
   (8561970405/10^10, 8561970425/10^10),
   (4387898075/10^10, 4387898095/10^10),
   (8985897296/10^10, 8985897316/10^10),
   (-10/10^10, 10/10^10),
   (-7693698698/10^10, -7693698678/10^10),
   (3756905349/10^10, 3756905369/10^10),
   (5166494219/10^10, 5166494239/10^10),
   (8972152463/10^10, 8972152483/10^10),
   (-4415934793/10^10, -4415934773/10^10)]

/-- Both bounds of atom k, checked on StarBox (one leaf each). -/
def atomOK (k : Nat) : Bool :=
  checkK (atomE.getD k (.rat 0)) (gGe (KI.ofRat (atomBox.getD k (0, 0)).1).hi) .leaf (boxes bs) &&
  checkK (atomE.getD k (.rat 0)) (gLe (KI.ofRat (atomBox.getD k (0, 0)).2).lo) .leaf (boxes bs)

theorem atoms_ok : (List.range 13).all atomOK = true := by native_decide

end N6.Exist
