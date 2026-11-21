/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Multilinear functions of three variables: corner tests and verified bisection

A multilinear function `f(a,b,c)` (degree ≤ 1 in each variable) with rational coefficients is nonnegative on a
box as soon as it is nonnegative at the 8 corners. `bb` is a bisection search whose acceptance test is this corner
check; `bb_sound` turns a `true` result (computed by the kernel) into a statement about all real points of the box.
-/
namespace N5Pilot.ML3

/-- `c0 + ca a + cb b + cc c + cab ab + cac ac + cbc bc + cabc abc` -/
structure ML where
  c0 : ℚ
  ca : ℚ
  cb : ℚ
  cc : ℚ
  cab : ℚ
  cac : ℚ
  cbc : ℚ
  cabc : ℚ
deriving DecidableEq

def ML.evQ (f : ML) (a b c : ℚ) : ℚ :=
  f.c0 + f.ca * a + f.cb * b + f.cc * c + f.cab * (a * b) + f.cac * (a * c) + f.cbc * (b * c) + f.cabc * (a * b * c)
noncomputable def ML.evR (f : ML) (a b c : ℝ) : ℝ :=
  f.c0 + f.ca * a + f.cb * b + f.cc * c + f.cab * (a * b) + f.cac * (a * c) + f.cbc * (b * c) + f.cabc * (a * b * c)

lemma ML.evQ_cast (f : ML) (a b c : ℚ) : ((f.evQ a b c : ℚ) : ℝ) = f.evR a b c := by
  simp only [ML.evQ, ML.evR]; push_cast; ring

/-- a box `[a0,a1] × [b0,b1] × [c0,c1]` -/
structure Bx where
  a0 : ℚ
  a1 : ℚ
  b0 : ℚ
  b1 : ℚ
  c0 : ℚ
  c1 : ℚ

def Bx.mem (B : Bx) (a b c : ℝ) : Prop :=
  (B.a0 : ℝ) ≤ a ∧ a ≤ B.a1 ∧ (B.b0 : ℝ) ≤ b ∧ b ≤ B.b1 ∧ (B.c0 : ℝ) ≤ c ∧ c ≤ B.c1

def cornersOK (f : ML) (B : Bx) : Bool :=
  decide (0 ≤ f.evQ B.a0 B.b0 B.c0) && decide (0 ≤ f.evQ B.a0 B.b0 B.c1) &&
  decide (0 ≤ f.evQ B.a0 B.b1 B.c0) && decide (0 ≤ f.evQ B.a0 B.b1 B.c1) &&
  decide (0 ≤ f.evQ B.a1 B.b0 B.c0) && decide (0 ≤ f.evQ B.a1 B.b0 B.c1) &&
  decide (0 ≤ f.evQ B.a1 B.b1 B.c0) && decide (0 ≤ f.evQ B.a1 B.b1 B.c1)

lemma affine_nonneg {p q lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) (hlo : 0 ≤ p + q * lo) (hhi : 0 ≤ p + q * hi) :
    0 ≤ p + q * x := by
  rcases le_total 0 q with h | h <;> nlinarith

lemma cast_nn {f : ML} {a b c : ℚ} (h : decide (0 ≤ f.evQ a b c) = true) : 0 ≤ f.evR a b c := by
  rw [← ML.evQ_cast]; exact_mod_cast of_decide_eq_true h

/-- **Corner test.** -/
theorem ml_nonneg (f : ML) (B : Bx) (h : cornersOK f B = true) (a b c : ℝ) (hm : B.mem a b c) :
    0 ≤ f.evR a b c := by
  simp only [cornersOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h000, h001⟩, h010⟩, h011⟩, h100⟩, h101⟩, h110⟩, h111⟩ := h
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1⟩ := hm
  -- step in c
  have sc : ∀ a' b' : ℝ, 0 ≤ f.evR a' b' B.c0 → 0 ≤ f.evR a' b' B.c1 → 0 ≤ f.evR a' b' c := by
    intro a' b' e0 e1
    have := affine_nonneg (p := f.c0 + f.ca * a' + f.cb * b' + f.cab * (a' * b'))
      (q := f.cc + f.cac * a' + f.cbc * b' + f.cabc * (a' * b')) hc0 hc1
      (by simp only [ML.evR] at e0; linarith) (by simp only [ML.evR] at e1; linarith)
    simp only [ML.evR]; linarith
  have sb : ∀ a' : ℝ, (∀ b' : ℝ, b' = B.b0 ∨ b' = B.b1 → 0 ≤ f.evR a' b' c) → 0 ≤ f.evR a' b c := by
    intro a' e
    have e0 := e B.b0 (Or.inl rfl); have e1 := e B.b1 (Or.inr rfl)
    have := affine_nonneg (p := f.c0 + f.ca * a' + f.cc * c + f.cac * (a' * c))
      (q := f.cb + f.cab * a' + f.cbc * c + f.cabc * (a' * c)) hb0 hb1
      (by simp only [ML.evR] at e0; linarith) (by simp only [ML.evR] at e1; linarith)
    simp only [ML.evR]; linarith
  have hA : ∀ a' : ℝ, a' = B.a0 ∨ a' = B.a1 → 0 ≤ f.evR a' b c := by
    rintro a' (rfl | rfl)
    · exact sb _ (by rintro b' (rfl | rfl); exacts [sc _ _ (cast_nn h000) (cast_nn h001), sc _ _ (cast_nn h010) (cast_nn h011)])
    · exact sb _ (by rintro b' (rfl | rfl); exacts [sc _ _ (cast_nn h100) (cast_nn h101), sc _ _ (cast_nn h110) (cast_nn h111)])
  have e0 := hA B.a0 (Or.inl rfl); have e1 := hA B.a1 (Or.inr rfl)
  have := affine_nonneg (p := f.c0 + f.cb * b + f.cc * c + f.cbc * (b * c))
    (q := f.ca + f.cab * b + f.cac * c + f.cabc * (b * c)) ha0 ha1
    (by simp only [ML.evR] at e0; linarith) (by simp only [ML.evR] at e1; linarith)
  simp only [ML.evR]; linarith

/-- bisection along the widest side -/
def Bx.split (B : Bx) : Bx × Bx :=
  let wa := B.a1 - B.a0; let wb := B.b1 - B.b0; let wc := B.c1 - B.c0
  if wb ≤ wa ∧ wc ≤ wa then
    let m := (B.a0 + B.a1) / 2; (⟨B.a0, m, B.b0, B.b1, B.c0, B.c1⟩, ⟨m, B.a1, B.b0, B.b1, B.c0, B.c1⟩)
  else if wc ≤ wb then
    let m := (B.b0 + B.b1) / 2; (⟨B.a0, B.a1, B.b0, m, B.c0, B.c1⟩, ⟨B.a0, B.a1, m, B.b1, B.c0, B.c1⟩)
  else
    let m := (B.c0 + B.c1) / 2; (⟨B.a0, B.a1, B.b0, B.b1, B.c0, m⟩, ⟨B.a0, B.a1, B.b0, B.b1, m, B.c1⟩)

lemma Bx.split_cover (B : Bx) (a b c : ℝ) (h : B.mem a b c) : B.split.1.mem a b c ∨ B.split.2.mem a b c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold Bx.split
  dsimp only
  split_ifs
  · rcases le_total a ((B.a0 + B.a1) / 2 : ℚ) with h | h
    · left; exact ⟨h1, h, h3, h4, h5, h6⟩
    · right; exact ⟨h, h2, h3, h4, h5, h6⟩
  · rcases le_total b ((B.b0 + B.b1) / 2 : ℚ) with h | h
    · left; exact ⟨h1, h2, h3, h, h5, h6⟩
    · right; exact ⟨h1, h2, h, h4, h5, h6⟩
  · rcases le_total c ((B.c0 + B.c1) / 2 : ℚ) with h | h
    · left; exact ⟨h1, h2, h3, h4, h5, h⟩
    · right; exact ⟨h1, h2, h3, h4, h, h6⟩

def anyOK (fs : List ML) (B : Bx) : Bool := fs.any (fun f => cornersOK f B)

def bb : ℕ → List ML → Bx → Bool
  | 0, fs, B => anyOK fs B
  | n + 1, fs, B => anyOK fs B || (bb n fs B.split.1 && bb n fs B.split.2)

lemma anyOK_sound (fs : List ML) (B : Bx) (h : anyOK fs B = true) (a b c : ℝ) (hm : B.mem a b c) :
    ∃ f ∈ fs, 0 ≤ f.evR a b c := by
  simp only [anyOK, List.any_eq_true] at h
  obtain ⟨f, hf, hc⟩ := h
  exact ⟨f, hf, ml_nonneg f B hc a b c hm⟩

/-- **Soundness of the bisection search.** -/
theorem bb_sound (n : ℕ) (fs : List ML) (B : Bx) (h : bb n fs B = true) (a b c : ℝ) (hm : B.mem a b c) :
    ∃ f ∈ fs, 0 ≤ f.evR a b c := by
  induction n generalizing B with
  | zero => exact anyOK_sound fs B h a b c hm
  | succ n ih =>
    simp only [bb, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact anyOK_sound fs B h a b c hm
    · rcases B.split_cover a b c hm with hm' | hm'
      exacts [ih _ h1 hm', ih _ h2 hm']

end N5Pilot.ML3
