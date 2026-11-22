/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.TMPair
/-! Item 1, layer 2: kernel check that an integer Taylor model encloses `(sc / Dn) * P(u)` for a polynomial `P`
in `u ∈ [-1,1]^3` with `Z[√3]` coefficients (`√3 ∈ [173205080, 173205081] / 10^8`). -/
namespace N5Pilot
namespace AC

open Finset

/-- a term `(exponents, a, b)` stands for `(a + b √3) u0^i u1^j u2^k`. -/
abbrev PolyU := List ((ℕ × ℕ × ℕ) × ℤ × ℤ)

noncomputable def zval (p : ℤ × ℤ) : ℝ := p.1 + p.2 * Real.sqrt 3
noncomputable def mono (e : ℕ × ℕ × ℕ) (u : Fin 3 → ℝ) : ℝ := u 0 ^ e.1 * u 1 ^ e.2.1 * u 2 ^ e.2.2
noncomputable def evalU (P : PolyU) (u : Fin 3 → ℝ) : ℝ := (P.map fun t => zval t.2 * mono t.1 u).sum

def unitE (l : Fin 3) : ℕ × ℕ × ℕ := if l = 0 then (1, 0, 0) else if l = 1 then (0, 1, 0) else (0, 0, 1)
def isSpecial (e : ℕ × ℕ × ℕ) : Bool := e = (0, 0, 0) || e = (1, 0, 0) || e = (0, 1, 0) || e = (0, 0, 1)

/-- `10^8 |a + b √3| ≤ absUB a b`. -/
def ub8 (a b : ℤ) : ℤ := 100000000 * a + (if 0 ≤ b then 173205081 * b else 173205080 * b)
def absUB (a b : ℤ) : ℤ := max (ub8 a b) (ub8 (-a) (-b))

def coefOf (e : ℕ × ℕ × ℕ) (P : PolyU) : ℤ × ℤ := ((P.filter fun t => t.1 = e).map (·.2)).sum
def othUB (sc : ℤ) (P : PolyU) : ℤ := (P.map fun t => if isSpecial t.1 then 0 else absUB (sc * t.2.1) (sc * t.2.2)).sum

/-- the Bool check for one component `c`. -/
def chkComp (sc Dn : ℤ) (T : TM) (c : Fin 3) (P : PolyU) : Bool :=
  let k0 := coefOf (0, 0, 0) P
  decide (absUB (sc * k0.1 - Dn * T.a0 c) (sc * k0.2)
    + ∑ l : Fin 3, absUB (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c) (sc * (coefOf (unitE l) P).2)
    + othUB sc P ≤ 100000000 * Dn * T.rho c)

def chkTM (sc Dn : ℤ) (T : TM) (P : Fin 3 → PolyU) : Bool :=
  decide (0 < Dn) && chkComp sc Dn T 0 (P 0) && chkComp sc Dn T 1 (P 1) && chkComp sc Dn T 2 (P 2)

lemma s3_lo : (173205080 : ℝ) / 100000000 ≤ Real.sqrt 3 :=
  Real.le_sqrt_of_sq_le (by norm_num)
lemma s3_hi : Real.sqrt 3 ≤ 173205081 / 100000000 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma ub8_ge (a b : ℤ) : 100000000 * zval (a, b) ≤ ub8 a b := by
  unfold ub8 zval; have h1 := s3_lo; have h2 := s3_hi
  split_ifs with hb
  · have : (0:ℝ) ≤ b := by exact_mod_cast hb
    push_cast; nlinarith
  · have : (b:ℝ) < 0 := by exact_mod_cast (not_le.mp hb)
    push_cast; nlinarith

lemma abs_le_absUB (a b : ℤ) : 100000000 * |zval (a, b)| ≤ absUB a b := by
  unfold absUB; push_cast
  rcases le_total 0 (zval (a, b)) with h | h
  · rw [abs_of_nonneg h]; exact (ub8_ge a b).trans (by exact_mod_cast le_max_left _ _)
  · rw [abs_of_nonpos h]
    have := ub8_ge (-a) (-b)
    have e : zval (-a, -b) = - zval (a, b) := by unfold zval; push_cast; ring
    rw [e] at this; exact this.trans (by exact_mod_cast le_max_right _ _)


noncomputable def restU (P : PolyU) (u : Fin 3 → ℝ) : ℝ :=
  (P.map fun t => if isSpecial t.1 then 0 else zval t.2 * mono t.1 u).sum

lemma zval_add (p q : ℤ × ℤ) : zval (p + q) = zval p + zval q := by
  unfold zval; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
lemma zval_zero : zval 0 = 0 := by unfold zval; simp
lemma zval_smul (k a b : ℤ) : zval (k * a, k * b) = k * zval (a, b) := by unfold zval; push_cast; ring

lemma coefOf_cons (e : ℕ × ℕ × ℕ) (t : (ℕ × ℕ × ℕ) × ℤ × ℤ) (P : PolyU) :
    coefOf e (t :: P) = (if t.1 = e then t.2 else 0) + coefOf e P := by
  unfold coefOf; by_cases h : t.1 = e <;> simp [h]

lemma decomp (P : PolyU) (u : Fin 3 → ℝ) : evalU P u =
    zval (coefOf (0, 0, 0) P) + ∑ l : Fin 3, zval (coefOf (unitE l) P) * u l + restU P u := by
  induction P with
  | nil => simp [evalU, restU, coefOf, zval_zero]
  | cons t P ih =>
    have e1 : evalU (t :: P) u = zval t.2 * mono t.1 u + evalU P u := by simp [evalU]
    have e2 : restU (t :: P) u = (if isSpecial t.1 then 0 else zval t.2 * mono t.1 u) + restU P u := by
      simp [restU]
    rw [e1, e2, ih]; simp only [coefOf_cons, zval_add, Fin.sum_univ_three, unitE]
    obtain ⟨e, a, b⟩ := t
    by_cases hs : isSpecial e = true
    · simp only [isSpecial, Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with ((h | h) | h) | h <;> subst h <;> simp [mono, isSpecial, zval_zero] <;> ring
    · have h0 : e ≠ (0, 0, 0) := fun h => hs (by simp [isSpecial, h])
      have h1 : e ≠ (1, 0, 0) := fun h => hs (by simp [isSpecial, h])
      have h2 : e ≠ (0, 1, 0) := fun h => hs (by simp [isSpecial, h])
      have h3 : e ≠ (0, 0, 1) := fun h => hs (by simp [isSpecial, h])
      simp only [Bool.not_eq_true] at hs
      simp [h0, h1, h2, h3, hs, zval_zero]; ring

lemma mono_le (e : ℕ × ℕ × ℕ) (u : Fin 3 → ℝ) (hu : ∀ l, |u l| ≤ 1) : |mono e u| ≤ 1 := by
  unfold mono; rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have m1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b h1 h2 h3 h4 => by nlinarith
  exact m1 _ _ (by positivity) (m1 _ _ (by positivity) (pow_le_one₀ (abs_nonneg _) (hu 0)) (by positivity)
    (pow_le_one₀ (abs_nonneg _) (hu 1))) (by positivity) (pow_le_one₀ (abs_nonneg _) (hu 2))

lemma rest_le (sc : ℤ) (P : PolyU) (u : Fin 3 → ℝ) (hu : ∀ l, |u l| ≤ 1) :
    100000000 * |(sc : ℝ) * restU P u| ≤ othUB sc P := by
  induction P with
  | nil => simp [restU, othUB]
  | cons t P ih =>
    have e2 : restU (t :: P) u = (if isSpecial t.1 then 0 else zval t.2 * mono t.1 u) + restU P u := by
      simp [restU]
    have e3 : othUB sc (t :: P) = (if isSpecial t.1 then 0 else absUB (sc * t.2.1) (sc * t.2.2)) + othUB sc P := by
      simp [othUB]
    rw [e2, e3, mul_add]; push_cast
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)).trans ?_
    rw [mul_add]; refine add_le_add ?_ ih
    split_ifs
    · simp
    · have h := abs_le_absUB (sc * t.2.1) (sc * t.2.2)
      rw [zval_smul] at h
      calc (100000000 : ℝ) * |(sc : ℝ) * (zval t.2 * mono t.1 u)|
          = 100000000 * |(sc : ℝ) * zval (t.2.1, t.2.2)| * |mono t.1 u| := by simp only [abs_mul, Prod.mk.eta]; ring
        _ ≤ 100000000 * |(sc : ℝ) * zval (t.2.1, t.2.2)| * 1 :=
            mul_le_mul_of_nonneg_left (mono_le _ _ hu) (by positivity)
        _ ≤ _ := by rw [mul_one]; exact_mod_cast h

theorem chkComp_sound (sc Dn : ℤ) (hD : 0 < Dn) (T : TM) (c : Fin 3) (P : PolyU) (h : chkComp sc Dn T c P = true)
    (u : Fin 3 → ℝ) (hu : ∀ l, |u l| ≤ 1) :
    |(sc : ℝ) / Dn * evalU P u - ((T.a0 c : ℝ) + ∑ l, (T.a1 l c : ℝ) * u l)| ≤ T.rho c := by
  simp only [chkComp, decide_eq_true_eq] at h
  have hD' : (0 : ℝ) < Dn := by exact_mod_cast hD
  set k0 := coefOf (0, 0, 0) P
  have key : (sc : ℝ) / Dn * evalU P u - ((T.a0 c : ℝ) + ∑ l, (T.a1 l c : ℝ) * u l) =
      (zval (sc * k0.1 - Dn * T.a0 c, sc * k0.2)
        + ∑ l : Fin 3, zval (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c, sc * (coefOf (unitE l) P).2) * u l
        + sc * restU P u) / Dn := by
    rw [decomp]; field_simp; simp only [zval, Fin.sum_univ_three]; push_cast; ring
  rw [key, abs_div, abs_of_pos hD', div_le_iff₀ hD']
  have hR := rest_le sc P u hu
  have h0 := abs_le_absUB (sc * k0.1 - Dn * T.a0 c) (sc * k0.2)
  have hl : ∀ l : Fin 3, 100000000 * |zval (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c, sc * (coefOf (unitE l) P).2) * u l|
      ≤ absUB (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c) (sc * (coefOf (unitE l) P).2) := fun l => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hu l)) (by norm_num)).trans
      (abs_le_absUB _ _)
  have hh : (100000000 : ℝ) * |zval (sc * k0.1 - Dn * T.a0 c, sc * k0.2)
        + ∑ l : Fin 3, zval (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c, sc * (coefOf (unitE l) P).2) * u l
        + sc * restU P u| ≤ 100000000 * Dn * T.rho c := by
    have hs : (100000000 : ℝ) * |∑ l : Fin 3, zval (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c, sc * (coefOf (unitE l) P).2) * u l|
        ≤ ∑ l : Fin 3, (absUB (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c) (sc * (coefOf (unitE l) P).2) : ℝ) := by
      exact (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans
        (by rw [mul_sum]; exact sum_le_sum fun l _ => hl l)
    have hc : (100000000 : ℝ) * Dn * T.rho c ≥ (absUB (sc * k0.1 - Dn * T.a0 c) (sc * k0.2) : ℝ)
        + ∑ l : Fin 3, (absUB (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c) (sc * (coefOf (unitE l) P).2) : ℝ)
        + othUB sc P := by exact_mod_cast h
    have t1 := abs_add_le (zval (sc * k0.1 - Dn * T.a0 c, sc * k0.2)
        + ∑ l : Fin 3, zval (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c, sc * (coefOf (unitE l) P).2) * u l)
        ((sc : ℝ) * restU P u)
    have t2 := abs_add_le (zval (sc * k0.1 - Dn * T.a0 c, sc * k0.2))
        (∑ l : Fin 3, zval (sc * (coefOf (unitE l) P).1 - Dn * T.a1 l c, sc * (coefOf (unitE l) P).2) * u l)
    nlinarith
  nlinarith

theorem chkTM_sound (sc Dn : ℤ) (T : TM) (P : Fin 3 → PolyU) (h : chkTM sc Dn T P = true) :
    Encl T (fun u c => (sc : ℝ) / Dn * evalU (P c) u) := by
  simp only [chkTM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hD, h0⟩, h1⟩, h2⟩ := h
  intro u hu c
  fin_cases c
  · exact chkComp_sound sc Dn hD T 0 _ h0 u hu
  · exact chkComp_sound sc Dn hD T 1 _ h1 u hu
  · exact chkComp_sound sc Dn hD T 2 _ h2 u hu

end AC
end N5Pilot
