/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b5, data checks: the word coefficients kc2, kc3 lie in the rational enclosures of
N6.Psatz.Data (checked by realfp over the tightened atom box atomBox2).
-/
import N6.Psatz.Coef
import N6.Psatz.Data

namespace N6.Psatz

open Real SphereTriangles Matrix N6.Exist N6.Center N6.Flex Interval64.KF RealFP RealFP.Roots

set_option linter.concreteInstances false

/-! ### Interval enclosures -/

/-- A rational interval. -/
abbrev QI := ℚ × ℚ

/-- x lies in the interval I. -/
def QI.Mem (I : QI) (x : ℝ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

/-- Parse a string of space-separated integers. -/
def parseInts (s : String) : Array Int := (s.splitOn " ").foldl (fun a t => a.push t.toInt!) #[]

def kc2Arr : Array Int := parseInts kc2Str
def kc3Arr : Array Int := parseInts kc3Str

/-- Index of a local coordinate u = (side, q). -/
def uix (u : U6) : ℕ := 3 * u.1.val + u.2.val

/-- Enclosure i of a flat table (numerators over 10^13). -/
def tabI (a : Array Int) (i : ℕ) : QI := ((a.getD (2 * i) 0 : ℚ) / 10 ^ 13, (a.getD (2 * i + 1) 0 : ℚ) / 10 ^ 13)

def kc2I (m : Fin 18) (u u' : U6) : QI := tabI kc2Arr (36 * m.val + 6 * uix u + uix u')
def kc3I (m : Fin 18) (u u' u'' : U6) : QI :=
  tabI kc3Arr (216 * m.val + 36 * uix u + 6 * uix u' + uix u'')

/-! ### kc as an expression in the atoms -/

/-- L_q v (cross product with e_q) on expression vectors. -/
def lqAppE (q : Fin 3) (v : Fin 3 → IExpr) : Fin 3 → IExpr :=
  match q with
  | 0 => ![.rat 0, .neg (v 2), v 1]
  | 1 => ![v 2, .rat 0, .neg (v 0)]
  | 2 => ![.neg (v 1), v 0, .rat 0]

def powE (q : Fin 3) : ℕ → (Fin 3 → IExpr) → Fin 3 → IExpr
  | 0, v => v
  | n + 1, v => lqAppE q (powE q n v)

theorem lqAppE_dv (xs : List ℝ) (q : Fin 3) (v : Fin 3 → IExpr) :
    dv xs (lqAppE q v) = Lq q *ᵥ dv xs v := by
  rw [← LqE_dm xs q, ← mulVecE_denote]
  funext i
  fin_cases q <;> fin_cases i <;> simp [lqAppE, mulVecE, LqE, lqQ, dv, IExpr.denote]

theorem powE_dv (xs : List ℝ) (q : Fin 3) (n : ℕ) (v : Fin 3 → IExpr) :
    dv xs (powE q n v) = (Lq q ^ n) *ᵥ dv xs v := by
  induction n with
  | zero => simp [powE]
  | succ n ih => rw [powE, lqAppE_dv, ih, pow_succ', Matrix.mulVec_mulVec]

def wordE (c : Fin 3 → ℕ) (v : Fin 3 → IExpr) : Fin 3 → IExpr :=
  powE 0 (c 0) (powE 1 (c 1) (powE 2 (c 2) v))

def kcE (m : Fin 18) (cj ci : Fin 3 → ℕ) : IExpr :=
  .neg (dotE (mulVecE (frameE (incs m).2.2.1) (wordE cj (N0AE (incs m).2.2.2)))
    (mulVecE (frameE (incs m).1) (wordE ci (refAE (incs m).2.1))))

theorem kcE_S (m : Fin 18) (cj ci : Fin 3 → ℕ) : (kcE m cj ci).denote atomsS = kc m cj ci := by
  simp only [kcE, kc, IExpr.denote, dotE_denote, mulVecE_denote, wordE, powE_dv, frameE_S,
    N0AE_S, refAE_S]

/-! ### The checks -/

def enclOK (e : IExpr) (I : QI) : Bool :=
  checkK e (gGe (KI.ofRat I.1).hi) .leaf (boxes atomBox2) &&
  checkK e (gLe (KI.ofRat I.2).lo) .leaf (boxes atomBox2)

theorem enclOK_mem {e : IExpr} {I : QI} (h : enclOK e I = true) : I.Mem (e.denote atomsS) := by
  simp only [enclOK, Bool.and_eq_true] at h
  exact ⟨prove_ge _ _ _ _ h.1 _ atomsS_inBoxes2, prove_le _ _ _ _ h.2 _ atomsS_inBoxes2⟩

def allU (p : U6 → Bool) : Bool :=
  (List.finRange 2).all fun s => (List.finRange 3).all fun q => p (s, q)

theorem allU_iff (p : U6 → Bool) : allU p = true ↔ ∀ u, p u = true := by
  simp only [allU, List.all_eq_true, List.mem_finRange, true_implies]
  exact ⟨fun h u => h u.1 u.2, fun h s q => h (s, q)⟩

def kc2OK (m : Fin 18) : Bool :=
  allU fun u => allU fun u' => enclOK (kcE m (cnt ![u, u'] 0) (cnt ![u, u'] 1)) (kc2I m u u')

def kc3OK (m : Fin 18) : Bool :=
  allU fun u => allU fun u' => allU fun u'' =>
    enclOK (kcE m (cnt ![u, u', u''] 0) (cnt ![u, u', u''] 1)) (kc3I m u u' u'')

theorem kc2_ok : (List.finRange 18).all kc2OK = true := by native_decide

theorem kc2_mem (m : Fin 18) (u u' : U6) : (kc2I m u u').Mem (kc2 m u u') := by
  have h := kc2_ok
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h2 := h m
  simp only [kc2OK, allU_iff] at h2
  rw [kc2, ← kcE_S]
  exact enclOK_mem (h2 u u')

end N6.Psatz
