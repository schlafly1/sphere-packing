/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Step1BB
import N5Pilot.Top
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# Step 1 in Lean: the Euler shell domain maps into the Cayley box, outside the inner region

`EulerShell x`: n5_local coordinates with all eight centre coordinates `|x_k| ≤ 6°`, spins `|a_S| = |x_0| ≤ 19°`,
`|c_m| = |x_5|, |x_8|, |x_11| ≤ 13.5°`, and some centre coordinate `|x_k| ≥ 2.65°` (degrees `deg q = q π / 180`).
Main result `step1 : EulerShell x → AngOK x ∧ inBox (zE x) ∧ ¬ inner (zE x)` and the combination
`n5_euler_shell_infeasible` with the 16 slab certificates.
-/
namespace N5Pilot.Step1
open N5Pilot N5Pilot.ML3 N5Pilot.Geom N5Pilot.Top

noncomputable section

/-- `q` degrees in radians -/
def deg (q : ℝ) : ℝ := q * Real.pi / 180

/-! ### tangent bounds -/
lemma tan_nonneg' {y : ℝ} (h0 : 0 ≤ y) (h1 : y < Real.pi / 2) : 0 ≤ Real.tan y := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩).le

lemma tan_le_rat {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.tan y ≤ y / (1 - y ^ 2 / 2) := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := y)
  have hp : 0 < 1 - y ^ 2 / 2 := by nlinarith
  have hs := Real.sin_le h0
  have hs0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])
  rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ (by linarith) hp]
  nlinarith [mul_le_mul_of_nonneg_left hc h0]

lemma abs_tan_half (x : ℝ) (hx : |x| < Real.pi) : |Real.tan (x / 2)| = Real.tan (|x| / 2) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (tan_nonneg' (by linarith) (by linarith [abs_of_nonneg h]))]
  · rw [abs_of_nonpos h]
    have : Real.tan (x / 2) = - Real.tan (-x / 2) := by rw [neg_div, Real.tan_neg, neg_neg]
    rw [this, abs_neg, abs_of_nonneg (tan_nonneg' (by linarith) (by rw [abs_of_nonpos h] at hx; linarith))]

lemma tan_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < Real.pi / 2) : Real.tan a ≤ Real.tan b :=
  Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hb⟩ hab

/-- `|x| ≤ d°` gives `|tan(x/2)| ≤ U` from the bound `π < 3.141593` and `tan y ≤ y/(1 - y²/2)` -/
lemma tan_half_le (x d U : ℝ) (hd : 0 ≤ d) (hx : |x| ≤ deg d) (hd1 : d * 3.141593 / 360 ≤ 1)
    (hU : (d * 3.141593 / 360) / (1 - (d * 3.141593 / 360) ^ 2 / 2) ≤ U) : |Real.tan (x / 2)| ≤ U := by
  have hpi := Real.pi_lt_d6
  have hy : deg d / 2 ≤ d * 3.141593 / 360 := by
    unfold deg; have := mul_le_mul_of_nonneg_left hpi.le hd; linarith
  have hlt : |x| < Real.pi := by
    have : deg d / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    linarith
  rw [abs_tan_half x hlt]
  have h0 : 0 ≤ |x| / 2 := by positivity
  calc Real.tan (|x| / 2) ≤ Real.tan (d * 3.141593 / 360) :=
        tan_mono h0 (by linarith) (by linarith [Real.pi_gt_three])
    _ ≤ _ := tan_le_rat (by positivity) hd1
    _ ≤ U := hU

/-- `|x| ≥ 2.65°` (and `|x| < π`) gives `|tan(x/2)| ≥ L`, from `π > 3.141592` and `tan y > y` -/
lemma tan_half_ge (x : ℝ) (hx : deg (265 / 100) ≤ |x|) (hxπ : |x| < Real.pi) : (L : ℝ) ≤ |Real.tan (x / 2)| := by
  have hpi := Real.pi_gt_d6
  rw [abs_tan_half x hxπ]
  have hpos : 0 < |x| / 2 := by unfold deg at hx; have := Real.pi_pos; linarith
  have := Real.lt_tan hpos (by linarith)
  unfold deg at hx; simp only [L]; push_cast
  nlinarith

/-! ### one triangle -/
lemma W_ev (a b c : ℝ) : W.evR a b c = 1 + a * b * c := by simp [W, ML.evR]
lemma N0_ev (a b c : ℝ) : N0.evR a b c = a - b * c := by simp [N0, ML.evR] <;> ring
lemma N1_ev (a b c : ℝ) : N1.evR a b c = b + a * c := by simp [N1, ML.evR] <;> ring
lemma N2_ev (a b c : ℝ) : N2.evR a b c = c - a * b := by simp [N2, ML.evR] <;> ring
lemma ONE_ev (a b c : ℝ) : ONE.evR a b c = 1 := by simp [ONE, ML.evR]

lemma outer_of {N w ρ : ℝ} (hw : 0 < w) (h1 : 0 ≤ ρ * w + (-1) * N) (h2 : 0 ≤ ρ * w + 1 * N) : |N / w| ≤ ρ := by
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, abs_le]; constructor <;> linarith
lemma core_p {N w c : ℝ} (hw : 0 < w) (h : 0 ≤ -c * w + 1 * N) : c ≤ |N / w| :=
  le_trans (by rw [le_div_iff₀ hw]; linarith) (le_abs_self _)
lemma core_m {N w c : ℝ} (hw : 0 < w) (h : 0 ≤ -c * w + (-1) * N) : c ≤ |N / w| := by
  have h' : c ≤ -(N / w) := by rw [← neg_div, le_div_iff₀ hw]; linarith
  exact h'.trans (neg_le_abs _)

lemma memB {a b c : ℝ} (B : Bx) (h1 : (B.a0 : ℝ) ≤ a ∧ a ≤ B.a1) (h2 : (B.b0 : ℝ) ≤ b ∧ b ≤ B.b1)
    (h3 : (B.c0 : ℝ) ≤ c ∧ c ≤ B.c1) : B.mem a b c := ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

lemma split_abs {t U L' : ℝ} (hU : |t| ≤ U) (hL : L' ≤ |t|) : (L' ≤ t ∧ t ≤ U) ∨ (-U ≤ t ∧ t ≤ -L') := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at hU hL; left; exact ⟨hL, hU⟩
  · rw [abs_of_nonpos h] at hU hL; right; constructor <;> linarith

/-- the S triangle: spin `ta`, centres `tb, tc` -/
theorem triS (a b c : ℝ) (ha : |a| ≤ U13) (hb : |b| ≤ U6) (hc : |c| ≤ U6) :
    1 / 2 ≤ 1 + a * b * c ∧ |(a - b * c) / (1 + a * b * c)| ≤ 1710 / 10000 ∧
    |(b + a * c) / (1 + a * b * c)| ≤ 613 / 10000 ∧ |(c - a * b) / (1 + a * b * c)| ≤ 614 / 10000 ∧
    ((L : ℝ) ≤ |b| ∨ (L : ℝ) ≤ |c| →
      (203 / 10000 : ℝ) ≤ |(b + a * c) / (1 + a * b * c)| ∨ (203 / 10000 : ℝ) ≤ |(c - a * b) / (1 + a * b * c)|) := by
  rw [abs_le] at ha hb hc
  have hm : boxS.mem a b c := memB boxS (by simp [boxS]; exact ha) (by simp [boxS]; exact hb) (by simp [boxS]; exact hc)
  have hw := ml_nonneg _ _ wS a b c hm
  rw [lc_ev, W_ev, ONE_ev] at hw
  have hw0 : 0 < 1 + a * b * c := by push_cast at hw; linarith
  have q0 := oS0; have q1 := oS1; have q2 := oS2
  simp only [Bool.and_eq_true] at q0 q1 q2
  obtain ⟨o01, o02⟩ := q0; obtain ⟨o11, o12⟩ := q1; obtain ⟨o21, o22⟩ := q2
  have e := fun f h => ml_nonneg f boxS h a b c hm
  refine ⟨by push_cast at hw; linarith, ?_, ?_, ?_, ?_⟩
  · have h1 := e _ o01; have h2 := e _ o02; simp only [lc_ev, W_ev, N0_ev] at h1 h2; push_cast at h1 h2
    exact outer_of hw0 h1 h2
  · have h1 := e _ o11; have h2 := e _ o12; simp only [lc_ev, W_ev, N1_ev] at h1 h2; push_cast at h1 h2
    exact outer_of hw0 h1 h2
  · have h1 := e _ o21; have h2 := e _ o22; simp only [lc_ev, W_ev, N2_ev] at h1 h2; push_cast at h1 h2
    exact outer_of hw0 h1 h2
  · intro hL
    have key : ∀ B : Bx, bb 24 fsS B = true → B.mem a b c →
        (203 / 10000 : ℝ) ≤ |(b + a * c) / (1 + a * b * c)| ∨ (203 / 10000 : ℝ) ≤ |(c - a * b) / (1 + a * b * c)| := by
      intro B hB hmB
      obtain ⟨f, hf, h⟩ := bb_sound 24 fsS B hB a b c hmB
      simp only [fsS, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp only [lc_ev, W_ev, N1_ev, N2_ev, coreS] at h <;> push_cast at h
      exacts [Or.inl (core_p hw0 h), Or.inl (core_m hw0 h), Or.inr (core_p hw0 h), Or.inr (core_m hw0 h)]
    rcases hL with hL | hL
    · rcases split_abs (abs_le.mpr hb) hL with h | h
      · exact key _ cS_bp (memB _ (by simp; exact ha) (by simp; exact h) (by simp; exact hc))
      · exact key _ cS_bm (memB _ (by simp; exact ha) (by simp; exact h) (by simp; exact hc))
    · rcases split_abs (abs_le.mpr hc) hL with h | h
      · exact key _ cS_cp (memB _ (by simp; exact ha) (by simp; exact hb) (by simp; exact h))
      · exact key _ cS_cm (memB _ (by simp; exact ha) (by simp; exact hb) (by simp; exact h))

/-- an E triangle: centres `ta, tb`, spin `tc` -/
theorem triE (a b c : ℝ) (ha : |a| ≤ U6) (hb : |b| ≤ U6) (hc : |c| ≤ U7) :
    1 / 2 ≤ 1 + a * b * c ∧ |(a - b * c) / (1 + a * b * c)| ≤ 588 / 10000 ∧
    |(b + a * c) / (1 + a * b * c)| ≤ 587 / 10000 ∧ |(c - a * b) / (1 + a * b * c)| ≤ 1215 / 10000 ∧
    ((L : ℝ) ≤ |a| ∨ (L : ℝ) ≤ |b| →
      (209 / 10000 : ℝ) ≤ |(a - b * c) / (1 + a * b * c)| ∨ (209 / 10000 : ℝ) ≤ |(b + a * c) / (1 + a * b * c)|) := by
  rw [abs_le] at ha hb hc
  have hm : boxE.mem a b c := memB boxE (by simp [boxE]; exact ha) (by simp [boxE]; exact hb) (by simp [boxE]; exact hc)
  have hw := ml_nonneg _ _ wE a b c hm
  rw [lc_ev, W_ev, ONE_ev] at hw
  have hw0 : 0 < 1 + a * b * c := by push_cast at hw; linarith
  have q0 := oE0; have q1 := oE1; have q2 := oE2
  simp only [Bool.and_eq_true] at q0 q1 q2
  obtain ⟨o01, o02⟩ := q0; obtain ⟨o11, o12⟩ := q1; obtain ⟨o21, o22⟩ := q2
  have e := fun f h => ml_nonneg f boxE h a b c hm
  refine ⟨by push_cast at hw; linarith, ?_, ?_, ?_, ?_⟩
  · have h1 := e _ o01; have h2 := e _ o02; simp only [lc_ev, W_ev, N0_ev] at h1 h2; push_cast at h1 h2
    exact outer_of hw0 h1 h2
  · have h1 := e _ o11; have h2 := e _ o12; simp only [lc_ev, W_ev, N1_ev] at h1 h2; push_cast at h1 h2
    exact outer_of hw0 h1 h2
  · have h1 := e _ o21; have h2 := e _ o22; simp only [lc_ev, W_ev, N2_ev] at h1 h2; push_cast at h1 h2
    exact outer_of hw0 h1 h2
  · intro hL
    have key : ∀ B : Bx, bb 24 fsE B = true → B.mem a b c →
        (209 / 10000 : ℝ) ≤ |(a - b * c) / (1 + a * b * c)| ∨ (209 / 10000 : ℝ) ≤ |(b + a * c) / (1 + a * b * c)| := by
      intro B hB hmB
      obtain ⟨f, hf, h⟩ := bb_sound 24 fsE B hB a b c hmB
      simp only [fsE, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp only [lc_ev, W_ev, N0_ev, N1_ev, coreE] at h <;> push_cast at h
      exacts [Or.inl (core_p hw0 h), Or.inl (core_m hw0 h), Or.inr (core_p hw0 h), Or.inr (core_m hw0 h)]
    rcases hL with hL | hL
    · rcases split_abs (abs_le.mpr ha) hL with h | h
      · exact key _ cE_ap (memB _ (by simp; exact h) (by simp; exact hb) (by simp; exact hc))
      · exact key _ cE_am (memB _ (by simp; exact h) (by simp; exact hb) (by simp; exact hc))
    · rcases split_abs (abs_le.mpr hb) hL with h | h
      · exact key _ cE_bp (memB _ (by simp; exact ha) (by simp; exact h) (by simp; exact hc))
      · exact key _ cE_bm (memB _ (by simp; exact ha) (by simp; exact h) (by simp; exact hc))

/-! ### the Euler domain -/
/-- the Euler box (v2): centres `≤ 6°`, spins `|a_S| ≤ 19°`, `|c_m| ≤ 13.5°` -/
def EulerBox (x : ℕ → ℝ) : Prop :=
  (∀ k ∈ CENTER, |x k| ≤ deg 6) ∧ |x 0| ≤ deg 19 ∧ ∀ m ∈ [5, 8, 11], |x m| ≤ deg (27 / 2)
/-- the Euler shell: the Euler box with some centre coordinate `≥ 2.65°` -/
def EulerShell (x : ℕ → ℝ) : Prop := EulerBox x ∧ ∃ k ∈ CENTER, deg (265 / 100) ≤ |x k|

lemma zE_tri (x : ℕ → ℝ) (o : ℕ) (ho : o % 3 = 0) :
    zE x o = (th x o - th x (o + 1) * th x (o + 2)) / (1 + th x o * th x (o + 1) * th x (o + 2)) ∧
    zE x (o + 1) = (th x (o + 1) + th x o * th x (o + 2)) / (1 + th x o * th x (o + 1) * th x (o + 2)) ∧
    zE x (o + 2) = (th x (o + 2) - th x o * th x (o + 1)) / (1 + th x o * th x (o + 1) * th x (o + 2)) := by
  have e0 : o / 3 * 3 = o := by omega
  have e1 : (o + 1) / 3 * 3 = o := by omega
  have e2 : (o + 2) / 3 * 3 = o := by omega
  have m1 : (o + 1) % 3 = 1 := by omega
  have m2 : (o + 2) % 3 = 2 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> simp only [zE, e0, e1, e2, ho, m1, m2] <;> norm_num

lemma lt_pi_of {x d : ℝ} (h : |x| ≤ deg d) (hd : d ≤ 19) : |x| < Real.pi := by
  unfold deg at h; have := Real.pi_pos; nlinarith

theorem step1 (x : ℕ → ℝ) (hx : EulerShell x) : AngOK x ∧ inBox (zE x) ∧ ¬ inner (zE x) := by
  obtain ⟨⟨hC, h0, hsp⟩, k, hk, hk265⟩ := hx
  have t6 : ∀ k ∈ CENTER, |th x k| ≤ U6 := fun k hk =>
    tan_half_le _ 6 _ (by norm_num) (hC k hk) (by norm_num) (by norm_num [U6])
  have t13 : |th x 0| ≤ U13 := tan_half_le _ 19 _ (by norm_num) h0 (by norm_num) (by norm_num [U13])
  have t7 : ∀ m ∈ [5, 8, 11], |th x m| ≤ U7 := fun m hm =>
    tan_half_le _ (27 / 2) _ (by norm_num) (hsp m hm) (by norm_num) (by norm_num [U7])
  have hπ : ∀ i < 12, |x i| < Real.pi := by
    intro i hi
    interval_cases i
    · exact lt_pi_of h0 (by norm_num)
    · exact lt_pi_of (hC 1 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 2 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 3 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 4 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hsp 5 (by simp)) (by norm_num)
    · exact lt_pi_of (hC 6 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 7 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hsp 8 (by simp)) (by norm_num)
    · exact lt_pi_of (hC 9 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 10 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hsp 11 (by simp)) (by norm_num)
  obtain ⟨wS, oS0, oS1, oS2, cS⟩ := triS (th x 0) (th x 1) (th x 2) t13 (t6 1 (by simp [CENTER])) (t6 2 (by simp [CENTER]))
  obtain ⟨wE0, oE00, oE01, oE02, cE0⟩ := triE (th x 3) (th x 4) (th x 5) (t6 3 (by simp [CENTER])) (t6 4 (by simp [CENTER])) (t7 5 (by simp))
  obtain ⟨wE1, oE10, oE11, oE12, cE1⟩ := triE (th x 6) (th x 7) (th x 8) (t6 6 (by simp [CENTER])) (t6 7 (by simp [CENTER])) (t7 8 (by simp))
  obtain ⟨wE2, oE20, oE21, oE22, cE2⟩ := triE (th x 9) (th x 10) (th x 11) (t6 9 (by simp [CENTER])) (t6 10 (by simp [CENTER])) (t7 11 (by simp))
  obtain ⟨z0, z1, z2⟩ := zE_tri x 0 rfl
  obtain ⟨z3, z4, z5⟩ := zE_tri x 3 rfl
  obtain ⟨z6, z7, z8⟩ := zE_tri x 6 rfl
  obtain ⟨z9, z10, z11⟩ := zE_tri x 9 rfl
  norm_num only at z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11
  refine ⟨⟨hπ, ?_⟩, ?_, ?_⟩
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> norm_num <;> linarith
  · intro i hi
    interval_cases i <;> simp only [RHO, rhoNum, List.getD_cons_zero, List.getD_cons_succ] <;> norm_num
    · rw [z0]; linarith
    · rw [z1]; linarith
    · rw [z2]; linarith
    · rw [z3]; linarith
    · rw [z4]; linarith
    · rw [z5]; linarith
    · rw [z6]; linarith
    · rw [z7]; linarith
    · rw [z8]; linarith
    · rw [z9]; linarith
    · rw [z10]; linarith
    · rw [z11]; linarith
  · intro hin
    have hL : (L : ℝ) ≤ |th x k| := tan_half_ge _ hk265 (hπ k (by simp [CENTER] at hk; omega))
    have c : ∀ j ∈ CENTER, |zE x j| < CORE j := hin
    have cS1 := c 1 (by simp [CENTER]); have cS2 := c 2 (by simp [CENTER])
    have c3 := c 3 (by simp [CENTER]); have c4 := c 4 (by simp [CENTER])
    have c6 := c 6 (by simp [CENTER]); have c7 := c 7 (by simp [CENTER])
    have c9 := c 9 (by simp [CENTER]); have c10 := c 10 (by simp [CENTER])
    simp only [CORE] at cS1 cS2 c3 c4 c6 c7 c9 c10
    norm_num at cS1 cS2 c3 c4 c6 c7 c9 c10
    rw [z1] at cS1; rw [z2] at cS2; rw [z3] at c3; rw [z4] at c4
    rw [z6] at c6; rw [z7] at c7; rw [z9] at c9; rw [z10] at c10
    simp only [CENTER, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases cS (Or.inl hL) with h | h <;> linarith
    · rcases cS (Or.inr hL) with h | h <;> linarith
    · rcases cE0 (Or.inl hL) with h | h <;> linarith
    · rcases cE0 (Or.inr hL) with h | h <;> linarith
    · rcases cE1 (Or.inl hL) with h | h <;> linarith
    · rcases cE1 (Or.inr hL) with h | h <;> linarith
    · rcases cE2 (Or.inl hL) with h | h <;> linarith
    · rcases cE2 (Or.inr hL) with h | h <;> linarith

/-- **N=5 Euler shell theorem.** No point of the n5_local Euler shell (centres `≤ 6°`, spins `|a_S| ≤ 19°`,
`|c_m| ≤ 13.5°`, some centre `≥ 2.65°`) satisfies all twelve incidence inequalities `gEuler k x ≥ 0`. -/
theorem n5_euler_shell_infeasible : ¬ ∃ x : ℕ → ℝ, EulerShell x ∧ ∀ k < 12, 0 ≤ gEuler k x := by
  rintro ⟨x, hx, hg⟩
  obtain ⟨h1, h2, h3⟩ := step1 x hx
  exact shell_infeasible_euler ⟨x, h1, h2, h3, hg⟩

/-- **Collar form (the seam with the local certificate).** On the Euler box, all twelve incidence inequalities
force every centre coordinate strictly inside the 2.65° collar. -/
theorem n5_collar (x : ℕ → ℝ) (hx : EulerBox x) (hg : ∀ k < 12, 0 ≤ gEuler k x) :
    ∀ k ∈ CENTER, |x k| < deg (265 / 100) := by
  intro k hk
  by_contra h
  exact n5_euler_shell_infeasible ⟨x, ⟨hx, k, hk, not_lt.mp h⟩, hg⟩

end
end N5Pilot.Step1

#print axioms N5Pilot.Step1.step1
#print axioms N5Pilot.Step1.n5_euler_shell_infeasible
#print axioms N5Pilot.Step1.n5_collar
