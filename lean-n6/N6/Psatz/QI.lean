/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b5, interval layer: rational interval arithmetic (sound for real enclosures), the sparse form of
the selections Asel (so Hm and Cm are single word coefficients), and enclosures of J1, λ, Hm
and of the norms in the Taylor remainder.
-/
import N6.Psatz.KC

namespace N6.Psatz

open Real SphereTriangles Matrix N6.Exist N6.Center N6.Flex Interval64.KF RealFP RealFP.Roots

set_option linter.concreteInstances false

attribute [local irreducible] kc2Arr kc3Arr

/-! ### Interval arithmetic -/

def qof (q : ℚ) : QI := (q, q)
def qadd (I J : QI) : QI := (I.1 + J.1, I.2 + J.2)
def qneg (I : QI) : QI := (-I.2, -I.1)
def qmul (I J : QI) : QI :=
  (min (min (I.1 * J.1) (I.1 * J.2)) (min (I.2 * J.1) (I.2 * J.2)),
   max (max (I.1 * J.1) (I.1 * J.2)) (max (I.2 * J.1) (I.2 * J.2)))
def qsum : (n : ℕ) → (Fin n → QI) → QI
  | 0, _ => (0, 0)
  | n + 1, F => qadd (F 0) (qsum n fun i => F i.succ)

theorem mem_of (q : ℚ) : (qof q).Mem q := ⟨le_rfl, le_rfl⟩

theorem mem_zero : (qof 0).Mem 0 := by simpa using mem_of 0

theorem mem_add {I J : QI} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (qadd I J).Mem (x + y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [QI.Mem, qadd, Rat.cast_add]; constructor <;> linarith

theorem mem_neg {I : QI} {x : ℝ} (hx : I.Mem x) : (qneg I).Mem (-x) := by
  obtain ⟨h1, h2⟩ := hx
  simp only [QI.Mem, qneg, Rat.cast_neg]; constructor <;> linarith

theorem mem_mul {I J : QI} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (qmul I J).Mem (x * y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [QI.Mem, qmul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  set a := (I.1 : ℝ); set b := (I.2 : ℝ); set c := (J.1 : ℝ); set d := (J.2 : ℝ)
  have L1 : min (a * y) (b * y) ≤ x * y := by
    rcases le_total 0 y with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have L2 : min (a * c) (a * d) ≤ a * y := by
    rcases le_total 0 a with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have L3 : min (b * c) (b * d) ≤ b * y := by
    rcases le_total 0 b with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have U1 : x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have U2 : a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have U3 : b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  exact ⟨(min_le_min L2 L3).trans L1, U1.trans (max_le_max U2 U3)⟩

theorem mem_smul {c : ℚ} {I : QI} {x : ℝ} (hx : I.Mem x) : (qmul (qof c) I).Mem (c * x) :=
  mem_mul (mem_of c) hx

theorem mem_sum {n : ℕ} (F : Fin n → QI) (f : Fin n → ℝ) (h : ∀ i, (F i).Mem (f i)) :
    (qsum n F).Mem (∑ i, f i) := by
  induction n with
  | zero => simp [qsum, QI.Mem]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact mem_add (h 0) (ih _ _ fun i => h i.succ)

theorem QI.Mem.abs_le {I : QI} {x : ℝ} (h : I.Mem x) : |x| ≤ max (-(I.1 : ℝ)) I.2 := by
  obtain ⟨h1, h2⟩ := h
  refine _root_.abs_le.2 ⟨?_, ?_⟩
  · linarith [le_max_left (-(I.1 : ℝ)) I.2]
  · linarith [le_max_right (-(I.1 : ℝ)) I.2]

/-! ### Sparse selections -/

/-- The local coordinate of incidence m that coordinate r of the 15-vector is (if any). -/
def pre (m : Fin 18) (r : Fin 15) : Option U6 :=
  if (incs m).2.2.1 ≠ 0 ∧ r.val / 3 = (incs m).2.2.1.val - 1 then some (0, ⟨r.val % 3, by omega⟩)
  else if (incs m).1 ≠ 0 ∧ r.val / 3 = (incs m).1.val - 1 then some (1, ⟨r.val % 3, by omega⟩)
  else none

theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (h : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [h]

/-- Memo table of pre (the interpreter evaluates vector literals slowly). -/
def preArr : Array (Option U6) :=
  Array.ofFn (n := 270) fun i => pre ⟨i.val / 15, by omega⟩ ⟨i.val % 15, by omega⟩

def preF (m : Fin 18) (r : Fin 15) : Option U6 := preArr.getD (15 * m.val + r.val) none

theorem preF_eq (m : Fin 18) (r : Fin 15) : preF m r = pre m r := by
  rw [preF, preArr, getD_ofFn _ _ (by omega)]
  congr 1 <;> ext <;> simp only <;> omega

def aselOK : Bool :=
  (List.finRange 18).all fun m => allU fun u => (List.finRange 15).all fun r =>
    decide (((if u.1 = 0 then (incs m).2.2.1 else (incs m).1) ≠ 0 ∧
      r.val = 3 * ((if u.1 = 0 then (incs m).2.2.1 else (incs m).1).val - 1) + u.2.val)) ==
    decide (pre m r = some u)

theorem asel_ok : aselOK = true := by native_decide

theorem asel_pre (m : Fin 18) (u : U6) (r : Fin 15) :
    Asel m u r = if pre m r = some u then 1 else 0 := by
  have h := asel_ok
  simp only [aselOK, List.all_eq_true, List.mem_finRange, true_implies, allU_iff, beq_iff_eq] at h
  have hiff := decide_eq_decide.1 (h m u r)
  show (if ((if u.1 = 0 then (incs m).2.2.1 else (incs m).1) ≠ 0 ∧
      r.val = 3 * ((if u.1 = 0 then (incs m).2.2.1 else (incs m).1).val - 1) + u.2.val)
      then (1 : ℝ) else 0) = _
  exact if_congr hiff rfl rfl

theorem sum_asel (m : Fin 18) (r : Fin 15) (f : U6 → ℝ) :
    ∑ u, Asel m u r * f u = (pre m r).elim 0 f := by
  simp only [asel_pre, ite_mul, one_mul, zero_mul]
  cases pre m r with
  | none => simp
  | some u0 => simp [Option.some.injEq]

theorem Hm_eq (m : Fin 18) (r s : Fin 15) :
    Hm m r s = (pre m r).elim 0 fun u => (pre m s).elim 0 fun u' => kc2 m u u' := by
  have : Hm m r s = ∑ u, Asel m u r * ∑ u', Asel m u' s * kc2 m u u' := by
    simp only [Hm, Finset.mul_sum, mul_assoc]
  rw [this]
  simp only [sum_asel]

theorem Cm_eq (m : Fin 18) (r s t : Fin 15) :
    Cm m r s t = (pre m r).elim 0 fun u => (pre m s).elim 0 fun u' => (pre m t).elim 0
      fun u'' => kc3 m u u' u'' := by
  have : Cm m r s t = ∑ u, Asel m u r * ∑ u', Asel m u' s * ∑ u'', Asel m u'' t * kc3 m u u' u'' := by
    simp only [Cm, Finset.mul_sum, mul_assoc]
  rw [this]
  simp only [sum_asel]

def HmI (m : Fin 18) (r s : Fin 15) : QI :=
  (preF m r).elim (qof 0) fun u => (preF m s).elim (qof 0) fun u' => kc2I m u u'

def CmI (m : Fin 18) (r s t : Fin 15) : QI :=
  (preF m r).elim (qof 0) fun u => (preF m s).elim (qof 0) fun u' => (preF m t).elim (qof 0)
    fun u'' => kc3I m u u' u''

theorem HmI_mem (h2 : ∀ m u u', (kc2I m u u').Mem (kc2 m u u')) (m : Fin 18) (r s : Fin 15) :
    (HmI m r s).Mem (Hm m r s) := by
  rw [Hm_eq, HmI]
  simp only [preF_eq]
  rcases pre m r with _ | u
  · exact mem_zero
  rcases pre m s with _ | u'
  · exact mem_zero
  exact h2 _ _ _

theorem CmI_mem (h3 : ∀ m u u' u'', (kc3I m u u' u'').Mem (kc3 m u u' u'')) (m : Fin 18)
    (r s t : Fin 15) : (CmI m r s t).Mem (Cm m r s t) := by
  rw [Cm_eq, CmI]
  simp only [preF_eq]
  rcases pre m r with _ | u
  · exact mem_zero
  rcases pre m s with _ | u'
  · exact mem_zero
  rcases pre m t with _ | u''
  · exact mem_zero
  exact h3 _ _ _ _

/-! ### J1 and λ -/

def J1I (m : Fin 18) (r : Fin 15) : QI := (-Jhi m r.val, -Jlo m r.val)

theorem J1I_mem (m : Fin 18) (r : Fin 15) : (J1I m r).Mem (J1 m r) := by
  have hr : r = ⟨3 * (⟨r.val / 3, by omega⟩ : Fin 5).val + (⟨r.val % 3, by omega⟩ : Fin 3).val,
      by omega⟩ := Fin.ext (by simp only; omega)
  have hv : 3 * (r.val / 3) + r.val % 3 = r.val := by omega
  have hb := Jb_bounds m ⟨r.val / 3, by omega⟩ ⟨r.val % 3, by omega⟩
  simp only [hv] at hb
  rw [hr, J1_eq, ← hr]
  simp only [J1I, QI.Mem, Rat.cast_neg]
  constructor <;> linarith [hb.1, hb.2]

def lbLo (c : Fin 14) : ℚ := (lbnds.getD c.val (0, 0, 0, 0)).2.2.1
def lbHi (c : Fin 14) : ℚ := (lbnds.getD c.val (0, 0, 0, 0)).2.2.2
def lb (c : Fin 14) : QI := (lbLo c, lbHi c)

/-- Enclosures of λ (same layout as lamOf). -/
def lamQI : Fin 18 → QI :=
  ![qof (lam0 0), lb 0, lb 1, lb 2, lb 3, lb 4, qof (lam0 1), lb 5, lb 6, lb 7, lb 8, lb 9,
    qof (lam0 2), lb 10, lb 11, qof (lam0 3), lb 12, lb 13]

theorem lamQI_dep (c : Fin 14) : lamQI (dep c) = lb c := by fin_cases c <;> rfl
theorem lamQI_fr (f : Fin 4) : lamQI (N6.Flex.fr f) = qof (lam0 f) := by fin_cases f <;> rfl

theorem lb_ok : (List.finRange 14).all (fun c => decide ((c.val, 0, lbLo c, lbHi c) ∈ lbnds)) = true := by
  native_decide

theorem dep_fr_cover : ∀ m : Fin 18, (∃ c, dep c = m) ∨ ∃ f, N6.Flex.fr f = m := by decide

theorem lam_mem (m : Fin 18) : (lamQI m).Mem (lam m) := by
  rcases dep_fr_cover m with ⟨c, rfl⟩ | ⟨f, rfl⟩
  · have h := lb_ok
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
    rw [lamQI_dep, lam_dep]
    exact xs14_bounds c _ _ (h c)
  · rw [lamQI_fr, lam_fr]; exact mem_of _

/-- Memo table of the λ enclosures. -/
def lamArr : Array QI := Array.ofFn lamQI

def lamF (m : Fin 18) : QI := lamArr.getD m.val (0, 0)

theorem lamF_mem (m : Fin 18) : (lamF m).Mem (lam m) := by
  have h : lamF m = lamQI m := by
    rw [lamF, lamArr, getD_ofFn _ _ m.isLt]
  rw [h]; exact lam_mem m

/-! ### The norms in the remainder -/

def nvOK : Bool :=
  (List.finRange 3).all fun a =>
    checkK (dotE (N0AE a) (N0AE a)) (gLe (KI.ofRat (991045 / 10 ^ 6)).lo) .leaf (boxes atomBox2) &&
    checkK (dotE (refAE a) (refAE a)) (gLe (KI.ofRat (1000001 / 10 ^ 6)).lo) .leaf (boxes atomBox2)

theorem nv_ok : nvOK = true := by native_decide

theorem nNV_le (a p : Fin 3) :
    Real.sqrt (dot (N0 a) (N0 a)) * Real.sqrt (dot (V0 p) (V0 p)) ≤ 99552 / 10 ^ 5 := by
  have h := nv_ok
  simp only [nvOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at h
  have hN : dot (N0 a) (N0 a) ≤ ((991045 / 10 ^ 6 : ℚ) : ℝ) := by
    have := prove_le _ _ _ _ (h a).1 _ atomsS_inBoxes2
    rwa [dotE_denote, N0AE_S] at this
  have hV : dot (V0 p) (V0 p) ≤ ((1000001 / 10 ^ 6 : ℚ) : ℝ) := by
    have := prove_le _ _ _ _ (h p).2 _ atomsS_inBoxes2
    rwa [dotE_denote, refAE_S] at this
  push_cast at hN hV
  have h0N : 0 ≤ dot (N0 a) (N0 a) := dot_self_nonneg' _
  have h0V : 0 ≤ dot (V0 p) (V0 p) := dot_self_nonneg' _
  rw [← Real.sqrt_mul h0N, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  nlinarith [mul_le_mul hN hV h0V (by norm_num)]

end N6.Psatz
