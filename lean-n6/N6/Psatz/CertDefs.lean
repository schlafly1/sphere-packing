/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b5, certificate objects: the quadratic form Q, the cubic objects C_j and the slices of Cm, their
dominating forms B = γ I + k d dᵀ, the aggregate constants Γ, K, and the interval matrices whose
positive definiteness is checked in N6.Psatz.CertChk.
-/
import N6.Psatz.QI

namespace N6.Psatz

open Real SphereTriangles Matrix N6.Exist N6.Center N6.Flex RealFP.Lin Interval64 Interval64.Lin RealFP.Mat Interval64.Mat

set_option linter.concreteInstances false

/-! ### Data -/

def K0Arr : Array Int := parseInts K0Str
def dArr : Array Int := parseInts dStr
def objCArr : Array Int := parseInts objCStr
def objSArr : Array Int := parseInts objSStr
def remTArr : Array Int := parseInts remTStr

attribute [local irreducible] kc2Arr kc3Arr
attribute [irreducible] K0Arr dArr objCArr objSArr remTArr

/-- Rounded multiplier slope K0 (Λ = λ + K0 x). -/
def K0Q (m : Fin 18) (j : Fin 15) : ℚ := (K0Arr.getD (15 * m.val + j.val) 0 : ℚ) / 10 ^ 6
/-- The soft direction d. -/
def dQ (j : Fin 15) : ℚ := (dArr.getD j.val 0 : ℚ) / 10 ^ 6
def gCQ (j : Fin 15) : ℚ := (objCArr.getD (2 * j.val) 0 : ℚ) / 10 ^ 15
def kCQ (j : Fin 15) : ℚ := (objCArr.getD (2 * j.val + 1) 0 : ℚ) / 10 ^ 15
def gSQ (m : Fin 18) (j : Fin 15) : ℚ := (objSArr.getD (2 * (15 * m.val + j.val)) 0 : ℚ) / 10 ^ 15
def kSQ (m : Fin 18) (j : Fin 15) : ℚ :=
  (objSArr.getD (2 * (15 * m.val + j.val) + 1) 0 : ℚ) / 10 ^ 15
def tQ (m : Fin 18) : ℚ := (remTArr.getD m.val 0 : ℚ) / 10 ^ 6

/-- Half-width of the box H (radians, about 2.5°). -/
def wQ : ℚ := 4363324 / 10 ^ 8

/-! ### Real objects -/

/-- Symmetrization. -/
noncomputable def symM (A : Fin 15 → Fin 15 → ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  fun r s => (A r s + A s r) / 2

/-- Quadratic form. -/
noncomputable def qf (A : Fin 15 → Fin 15 → ℝ) (x : Fin 15 → ℝ) : ℝ := ∑ r, ∑ s, A r s * x r * x s

noncomputable def Qraw (r s : Fin 15) : ℝ :=
  -(∑ m, (K0Q m r : ℝ) * J1 m s) - (∑ m, lam m * Hm m r s) / 2

noncomputable def Craw (j r s : Fin 15) : ℝ :=
  (∑ m, (K0Q m j : ℝ) * Hm m r s) / 2 + (∑ m, lam m * Cm m r s j) / 6

/-- B = γ I + k d dᵀ. -/
def Bq (γ k : ℚ) (r s : Fin 15) : ℚ := γ * (if r = s then 1 else 0) + k * dQ r * dQ s

/-! ### Interval versions -/

def symI (F : Fin 15 → Fin 15 → QI) (r s : Fin 15) : QI := qmul (qof (1 / 2)) (qadd (F r s) (F s r))

def QrawI (r s : Fin 15) : QI :=
  qadd (qneg (qsum 18 fun m => qmul (qof (K0Q m r)) (J1I m s)))
    (qmul (qof (-1 / 2)) (qsum 18 fun m => qmul (lamQI m) (HmI m r s)))

def CrawI (j r s : Fin 15) : QI :=
  qadd (qmul (qof (1 / 2)) (qsum 18 fun m => qmul (qof (K0Q m j)) (HmI m r s)))
    (qmul (qof (1 / 6)) (qsum 18 fun m => qmul (lamQI m) (CmI m r s j)))

def plusI (γ k : ℚ) (F : Fin 15 → Fin 15 → QI) (r s : Fin 15) : QI := qadd (qof (Bq γ k r s)) (F r s)
def minusI (γ k : ℚ) (F : Fin 15 → Fin 15 → QI) (r s : Fin 15) : QI :=
  qadd (qof (Bq γ k r s)) (qneg (F r s))

def toBox (F : Fin 15 → Fin 15 → QI) : IMat :=
  boxMat 15 (fun i j => if h : i < 15 ∧ j < 15 then (F ⟨i, h.1⟩ ⟨j, h.2⟩).1 else 0)
    (fun i j => if h : i < 15 ∧ j < 15 then (F ⟨i, h.1⟩ ⟨j, h.2⟩).2 else 0)

/-! ### Scalars -/

/-- Coordinates selected by incidence m (indicator). -/
def selQ (m : Fin 18) (r : Fin 15) : ℚ := if (pre m r).isSome then 1 else 0
def nsQ (m : Fin 18) : ℚ := ∑ r, selQ m r
def L1dQ (m : Fin 18) : ℚ := ∑ r, selQ m r * |dQ r|
def ndQ : ℚ := ∑ r, dQ r ^ 2
def kwQ (m : Fin 18) : ℚ := wQ * ∑ j, |K0Q m j|
/-- Upper bound for |N||V|/24. -/
def c4Q : ℚ := 99552 / (24 * 10 ^ 5)
def omQ (m : Fin 18) : ℚ := ((lamQI m).2 + kwQ m) * c4Q * (wQ * nsQ m) ^ 2
def alQ (m : Fin 18) : ℚ := (1 + 1 / tQ m) * nsQ m
def beQ (m : Fin 18) : ℚ := (1 + tQ m) * L1dQ m ^ 2 / ndQ ^ 2 - alQ m / ndQ
def GamQ : ℚ :=
  wQ * ∑ j, gCQ j + ∑ m, kwQ m * wQ / 6 * ∑ j, gSQ m j + ∑ m, omQ m * alQ m
def KQ : ℚ :=
  wQ * ∑ j, kCQ j + ∑ m, kwQ m * wQ / 6 * ∑ j, kSQ m j + ∑ m, omQ m * beQ m

def MI (r s : Fin 15) : QI :=
  qadd (symI QrawI r s) (qof (-(GamQ * (if r = s then 1 else 0)) - KQ * dQ r * dQ s))

/-! ### Membership -/

theorem symI_mem {F : Fin 15 → Fin 15 → QI} {A : Fin 15 → Fin 15 → ℝ}
    (h : ∀ r s, (F r s).Mem (A r s)) (r s : Fin 15) : (symI F r s).Mem (symM A r s) := by
  have := mem_smul (c := 1 / 2) (mem_add (h r s) (h s r))
  simp only [symI, symM]; convert this using 1; push_cast; ring

theorem QrawI_mem (r s : Fin 15) : (QrawI r s).Mem (Qraw r s) := by
  have := mem_add (mem_neg (mem_sum _ _ fun m => mem_smul (c := K0Q m r) (J1I_mem m s)))
    (mem_smul (c := -1 / 2) (mem_sum _ _ fun m => mem_mul (lam_mem m) (HmI_mem kc2_mem m r s)))
  simp only [QrawI, Qraw]; convert this using 1; push_cast; ring

theorem CrawI_mem (h3 : ∀ m u u' u'', (kc3I m u u' u'').Mem (kc3 m u u' u'')) (j r s : Fin 15) :
    (CrawI j r s).Mem (Craw j r s) := by
  have := mem_add
    (mem_smul (c := 1 / 2) (mem_sum _ _ fun m => mem_smul (c := K0Q m j) (HmI_mem kc2_mem m r s)))
    (mem_smul (c := 1 / 6) (mem_sum _ _ fun m => mem_mul (lam_mem m) (CmI_mem h3 m r s j)))
  simp only [CrawI, Craw]; convert this using 1; push_cast; ring

theorem toBox_mem {F : Fin 15 → Fin 15 → QI} {A : Matrix (Fin 15) (Fin 15) ℝ}
    (h : ∀ r s, (F r s).Mem (A r s)) : (toBox F).Mem A := by
  apply boxMat_mem
  intro i j
  simp only [Fin.is_lt, and_self, dite_true, Fin.eta]
  exact h i j

theorem pd_of_check {F : Fin 15 → Fin 15 → QI} {A : Matrix (Fin 15) (Fin 15) ℝ}
    (hc : isPD (toBox F) = true) (hA : Aᵀ = A) (h : ∀ r s, (F r s).Mem (A r s)) : A.PosDef :=
  posDef_of_isPD hc hA (toBox_mem h)

/-! ### Quadratic forms -/

theorem qf_eq_dot (A : Matrix (Fin 15) (Fin 15) ℝ) (x : Fin 15 → ℝ) :
    star x ⬝ᵥ (A *ᵥ x) = qf A x := by
  simp only [star_trivial, dotProduct, mulVec, qf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem qf_nonneg {A : Matrix (Fin 15) (Fin 15) ℝ} (hA : A.PosDef) (x : Fin 15 → ℝ) : 0 ≤ qf A x := by
  rw [← qf_eq_dot]; exact hA.posSemidef.dotProduct_mulVec_nonneg x

theorem qf_pos {A : Matrix (Fin 15) (Fin 15) ℝ} (hA : A.PosDef) {x : Fin 15 → ℝ} (hx : x ≠ 0) :
    0 < qf A x := by
  rw [← qf_eq_dot]; exact hA.dotProduct_mulVec_pos hx

theorem qf_add (A B : Fin 15 → Fin 15 → ℝ) (x : Fin 15 → ℝ) :
    qf (fun r s => A r s + B r s) x = qf A x + qf B x := by
  simp only [qf, add_mul, Finset.sum_add_distrib]

theorem qf_neg (A : Fin 15 → Fin 15 → ℝ) (x : Fin 15 → ℝ) : qf (fun r s => -A r s) x = -qf A x := by
  simp only [qf, neg_mul, Finset.sum_neg_distrib]

theorem qf_sym (A : Fin 15 → Fin 15 → ℝ) (x : Fin 15 → ℝ) : qf (symM A) x = qf A x := by
  have h : qf (fun r s => A s r) x = qf A x := by
    simp only [qf]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have : qf (symM A) x = (qf A x + qf (fun r s => A s r) x) / 2 := by
    simp only [qf, symM, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [this, h]; ring

/-- |x|² and d·x. -/
noncomputable def nsq (x : Fin 15 → ℝ) : ℝ := ∑ r, x r ^ 2
noncomputable def dx (x : Fin 15 → ℝ) : ℝ := ∑ r, (dQ r : ℝ) * x r

theorem qf_Bq (γ k : ℚ) (x : Fin 15 → ℝ) :
    qf (fun r s => ((Bq γ k r s : ℚ) : ℝ)) x = γ * nsq x + k * dx x ^ 2 := by
  have h1 : ∀ r, ∑ s, ((Bq γ k r s : ℚ) : ℝ) * x r * x s =
      γ * x r ^ 2 + ∑ s, (k : ℝ) * ((dQ r : ℝ) * x r) * ((dQ s : ℝ) * x s) := by
    intro r
    have e : ∀ s, ((Bq γ k r s : ℚ) : ℝ) * x r * x s =
        γ * ((if r = s then 1 else 0) * x r * x s) + (k : ℝ) * ((dQ r : ℝ) * x r) * ((dQ s : ℝ) * x s) := by
      intro s; simp only [Bq]; push_cast; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [ite_mul, Finset.sum_ite_eq, sq]
  rw [qf, Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_add_distrib, ← Finset.mul_sum, nsq, dx,
    sq (∑ r, _), Finset.sum_mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem Bq_symm (γ k : ℚ) (r s : Fin 15) : Bq γ k r s = Bq γ k s r := by
  simp only [Bq, eq_comm (a := r)]; ring

/-- Two PD checks give |qf T x| ≤ qf B x. -/
theorem qf_dom {γ k : ℚ} {F : Fin 15 → Fin 15 → QI} {T : Fin 15 → Fin 15 → ℝ}
    (hT : ∀ r s, (F r s).Mem (T r s)) (hp : isPD (toBox (plusI γ k (symI F))) = true)
    (hm : isPD (toBox (minusI γ k (symI F))) = true) (x : Fin 15 → ℝ) :
    |qf T x| ≤ γ * nsq x + k * dx x ^ 2 := by
  have hS := symI_mem hT
  have hP : Matrix.PosDef (n := Fin 15) (R := ℝ) (fun r s => ((Bq γ k r s : ℚ) : ℝ) + symM T r s) := by
    refine pd_of_check hp ?_ fun r s => mem_add (mem_of _) (hS r s)
    ext r s
    show ((Bq γ k s r : ℚ) : ℝ) + symM T s r = ((Bq γ k r s : ℚ) : ℝ) + symM T r s
    simp only [symM]; rw [Bq_symm]; ring
  have hM : Matrix.PosDef (n := Fin 15) (R := ℝ) (fun r s => ((Bq γ k r s : ℚ) : ℝ) + -symM T r s) := by
    refine pd_of_check hm ?_ fun r s => mem_add (mem_of _) (mem_neg (hS r s))
    ext r s
    show ((Bq γ k s r : ℚ) : ℝ) + -symM T s r = ((Bq γ k r s : ℚ) : ℝ) + -symM T r s
    simp only [symM]; rw [Bq_symm]; ring
  have h1 := qf_nonneg hP x
  have h2 := qf_nonneg hM x
  have e1 : qf (fun r s => ((Bq γ k r s : ℚ) : ℝ) + symM T r s) x = (γ * nsq x + k * dx x ^ 2) + qf T x := by
    rw [← qf_Bq, ← qf_sym T]; exact qf_add _ _ _
  have e2 : qf (fun r s => ((Bq γ k r s : ℚ) : ℝ) + -symM T r s) x = (γ * nsq x + k * dx x ^ 2) - qf T x := by
    rw [← qf_Bq, ← qf_sym T]
    simp only [qf, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [abs_le]; constructor <;> linarith

end N6.Psatz
