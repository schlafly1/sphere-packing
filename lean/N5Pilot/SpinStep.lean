/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Step1
/-!
# Item 2, coordinate part: a spin `≥ 2.65°` with centres `< 2.65°` forces a spin Cayley coordinate `≥ 225/10000`

Per triangle `z0 = (ta - tb tc)/w` (S spin), `z2 = (tc - ta tb)/w` (E spin), `w = 1 + ta tb tc`.
If the two centre tangents are at most `UC ≥ tan(1.325°)` and the spin tangent is at least `L ≤ tan(1.325°)` in
absolute value, then `|z_spin| ≥ CORE_SPIN = 225/10000`. Both numerators are multilinear, so one corner test per
sign and triangle type suffices (kernel `decide`).
-/
namespace N5Pilot.SpinStep
open N5Pilot.ML3 N5Pilot.Step1

/-- `UC ≥ tan(1.325°)` (via `tan_half_le` with `π < 3.141593`) -/
def UC : ℚ := 23132 / 1000000
def coreSp : ℚ := 225 / 10000

/-- S: spin `ta ∈ ±[L, U13]`, centres `|tb|, |tc| ≤ UC` -/
theorem sp_S : cornersOK (lc (-coreSp) W 1 N0) ⟨L, U13, -UC, UC, -UC, UC⟩ &&
    cornersOK (lc (-coreSp) W (-1) N0) ⟨-U13, -L, -UC, UC, -UC, UC⟩ = true := by decide +kernel
/-- E: centres `|ta|, |tb| ≤ UC`, spin `tc ∈ ±[L, U7]` -/
theorem sp_E : cornersOK (lc (-coreSp) W 1 N2) ⟨-UC, UC, -UC, UC, L, U7⟩ &&
    cornersOK (lc (-coreSp) W (-1) N2) ⟨-UC, UC, -UC, UC, -U7, -L⟩ = true := by decide +kernel

lemma w_pos_S (a b c : ℝ) (ha : |a| ≤ U13) (hb : |b| ≤ UC) (hc : |c| ≤ UC) : 0 < 1 + a * b * c := by
  have hb' : |b| ≤ U6 := hb.trans (by norm_num [UC, U6])
  have hc' : |c| ≤ U6 := hc.trans (by norm_num [UC, U6])
  have := (triS a b c ha hb' hc').1; linarith

lemma w_pos_E (a b c : ℝ) (ha : |a| ≤ UC) (hb : |b| ≤ UC) (hc : |c| ≤ U7) : 0 < 1 + a * b * c := by
  have ha' : |a| ≤ U6 := ha.trans (by norm_num [UC, U6])
  have hb' : |b| ≤ U6 := hb.trans (by norm_num [UC, U6])
  have := (triE a b c ha' hb' hc).1; linarith

theorem spinS (a b c : ℝ) (ha : |a| ≤ U13) (hL : (L : ℝ) ≤ |a|) (hb : |b| ≤ UC) (hc : |c| ≤ UC) :
    (225 / 10000 : ℝ) ≤ |(a - b * c) / (1 + a * b * c)| := by
  have hw0 := w_pos_S a b c ha hb hc
  have q := sp_S; simp only [Bool.and_eq_true] at q
  obtain ⟨q1, q2⟩ := q
  rw [abs_le] at hb hc
  rcases split_abs ha hL with h | h
  · have e := ml_nonneg _ _ q1 a b c (memB _ (by simp; exact h) (by simp; exact hb) (by simp; exact hc))
    simp only [lc_ev, W_ev, N0_ev, coreSp] at e; push_cast at e
    exact core_p hw0 (by linarith)
  · have e := ml_nonneg _ _ q2 a b c (memB _ (by simp; exact h) (by simp; exact hb) (by simp; exact hc))
    simp only [lc_ev, W_ev, N0_ev, coreSp] at e; push_cast at e
    exact core_m hw0 (by linarith)

theorem spinE (a b c : ℝ) (ha : |a| ≤ UC) (hb : |b| ≤ UC) (hc : |c| ≤ U7) (hL : (L : ℝ) ≤ |c|) :
    (225 / 10000 : ℝ) ≤ |(c - a * b) / (1 + a * b * c)| := by
  have hw0 := w_pos_E a b c ha hb hc
  have q := sp_E; simp only [Bool.and_eq_true] at q
  obtain ⟨q1, q2⟩ := q
  rw [abs_le] at ha hb
  rcases split_abs hc hL with h | h
  · have e := ml_nonneg _ _ q1 a b c (memB _ (by simp; exact ha) (by simp; exact hb) (by simp; exact h))
    simp only [lc_ev, W_ev, N2_ev, coreSp] at e; push_cast at e
    exact core_p hw0 (by linarith)
  · have e := ml_nonneg _ _ q2 a b c (memB _ (by simp; exact ha) (by simp; exact hb) (by simp; exact h))
    simp only [lc_ev, W_ev, N2_ev, coreSp] at e; push_cast at e
    exact core_m hw0 (by linarith)

/-- a centre strictly inside 2.65° has half-angle tangent at most `UC` -/
lemma tan_centre {x : ℝ} (h : |x| < deg (265 / 100)) : |Real.tan (x / 2)| ≤ UC :=
  tan_half_le _ (265 / 100) _ (by norm_num) h.le (by norm_num) (by norm_num [UC])

end N5Pilot.SpinStep

#print axioms N5Pilot.SpinStep.spinS
#print axioms N5Pilot.SpinStep.spinE
