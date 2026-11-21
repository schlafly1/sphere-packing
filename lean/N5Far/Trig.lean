/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.Iv
/-!
# Certified sin / cos / π enclosures in fixed point

* `sincosPt a`: enclosures of `sin (R a)` and `cos (R a)` for `|R a| ≤ 8`: Taylor at `y = R a / 2²³`
  (Mathlib's `Real.sin_bound`, `Real.cos_bound`, error `< 2⁻⁸⁰`) followed by 23 double-angle steps
  (`sin 2y = 2 sin y cos y`, `cos 2y = 1 − 2 sin² y = 2 cos² y − 1`, the two cosine forms intersected).
* `sincosIv X`: enclosures of `sin x`, `cos x` for all `x ∈ X`, by the addition formula around the dyadic midpoint
  `m` with `|h| ≤ r`: `cos h ∈ [1 − r²/2, 1]`, `sin h ∈ [−r, r]`.
* `piIv`: from Mathlib's 20-digit bounds `Real.pi_gt_d20`, `Real.pi_lt_d20`.
-/
namespace N5Far
open Real Iv


lemma P2K_eq : (P2K : ℝ) = 2 ^ 23 := by norm_num [P2K]



lemma mem_dbl {p : Iv × Iv} {z : ℝ} (h : p.1.Mem (sin z) ∧ p.2.Mem (cos z)) :
    (dbl p).1.Mem (sin (2 * z)) ∧ (dbl p).2.Mem (cos (2 * z)) := by
  obtain ⟨hs, hc⟩ := h
  constructor
  · have := mem_smul 2 (mem_mul hs hc); rw [sin_two_mul]; push_cast at this; rw [mul_assoc]; exact this
  · apply mem_meet
    · have := mem_sub mem_one (mem_smul 2 (mem_sq hs)); push_cast at this
      rw [cos_two_mul, cos_sq']; convert this using 1; ring
    · have := mem_sub (mem_smul 2 (mem_sq hc)) mem_one; push_cast at this
      rw [cos_two_mul]; exact this

lemma mem_iter (n : Nat) : ∀ (p : Iv × Iv) (z : ℝ), p.1.Mem (sin z) ∧ p.2.Mem (cos z) →
    (iter n p).1.Mem (sin (2 ^ n * z)) ∧ (iter n p).2.Mem (cos (2 ^ n * z)) := by
  induction n with
  | zero => intro p z h; simpa [iter] using h
  | succ n ih =>
    intro p z h
    have := ih (dbl p) (2 * z) (mem_dbl h)
    simp only [iter]; rw [pow_succ, mul_assoc]; exact this



lemma R_one : R 1 = 1 / (2 : ℝ) ^ 80 := by unfold R; rw [S_eq]; push_cast; ring

lemma mem_unit (x : ℝ) (h : |x| ≤ 1) : (⟨-S, S⟩ : Iv).Mem x := by
  unfold Mem; simp only [R_neg, R_S]; exact abs_le.1 h

lemma mem_sincosPt (a : Int) : (sincosPt a).1.Mem (sin (R a)) ∧ (sincosPt a).2.Mem (cos (R a)) := by
  unfold sincosPt
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    set y := R a / 2 ^ 23 with hy
    have ha : |R a| ≤ 8 := by
      have l := R_le_R h1; have u := R_le_R h2
      have e : R (8 * S) = 8 := by unfold R; push_cast; field_simp [S_pos.ne']
      rw [R_neg, e] at l; rw [e] at u; exact abs_le.2 ⟨l, u⟩
    have hy1 : |y| ≤ 1 / 2 ^ 20 := by
      rw [hy, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 23)]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    have hyl : |y| ≤ 1 := hy1.trans (by norm_num)
    have hY : (⟨a / P2K, cdiv a P2K⟩ : Iv).Mem y := by
      have := mem_divInt (mem_pt a) (by norm_num [P2K] : (0 : Int) < P2K)
      rw [P2K_eq] at this; exact this
    have hs : (seed a).1.Mem (sin y) := by
      apply mem_widen_of_near (mem_sub hY (mem_divInt (mem_mul (mem_sq hY) hY) (by norm_num)))
      have b := sin_bound hyl
      push_cast; rw [R_one]
      have : |y| ^ 5 ≤ (1 / 2 ^ 20) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hy1 5
      have e : y - y ^ 2 * y / 6 = y - y ^ 3 / 6 := by ring
      rw [e]; refine b.trans ?_
      calc |y| ^ 5 / 100 ≤ (1 / 2 ^ 20) ^ 5 / 100 := by gcongr
        _ ≤ 1 / 2 ^ 80 := by norm_num
    have hc : (seed a).2.Mem (cos y) := by
      apply mem_widen_of_near (mem_sub mem_one (mem_divInt (mem_sq hY) (by norm_num)))
      have b := cos_bound hyl
      push_cast; rw [R_one]
      have : |y| ^ 4 ≤ (1 / 2 ^ 20) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hy1 4
      refine b.trans ?_
      calc |y| ^ 4 * (5 / 96) ≤ (1 / 2 ^ 20) ^ 4 * (5 / 96) := by gcongr
        _ ≤ 1 / 2 ^ 80 := by norm_num
    have := mem_iter 23 (seed a) y ⟨hs, hc⟩
    have e : (2 : ℝ) ^ 23 * y = R a := by rw [hy]; field_simp
    rw [e] at this; exact this
  · exact ⟨mem_unit _ (abs_sin_le_one _), mem_unit _ (abs_cos_le_one _)⟩


lemma mem_sincosIv {X : Iv} {x : ℝ} (hx : X.Mem x) : (sincosIv X).1.Mem (sin x) ∧ (sincosIv X).2.Mem (cos x) := by
  set m := (X.lo + X.hi) / 2
  set r := max (m - X.lo) (X.hi - m)
  set h := x - R m with hh
  have hr : |h| ≤ R r := by
    obtain ⟨h1, h2⟩ := hx
    apply abs_le.2; constructor
    · have : R (m - X.lo) ≤ R r := R_le_R (le_max_left _ _)
      rw [R_sub] at this; linarith
    · have : R (X.hi - m) ≤ R r := R_le_R (le_max_right _ _)
      rw [R_sub] at this; linarith
  have hH : (⟨-r, r⟩ : Iv).Mem (sin h) := by
    unfold Mem; simp only [R_neg]
    exact abs_le.1 ((abs_sin_le_abs).trans hr)
  have hCH : (⟨S - cdiv (r * r) (2 * S), S⟩ : Iv).Mem (cos h) := by
    unfold Mem; simp only [R_sub, R_S]
    refine ⟨?_, cos_le_one _⟩
    have c1 := one_sub_sq_div_two_le_cos (x := h)
    have c2 : h ^ 2 ≤ R r ^ 2 := by
      have := sq_abs h; rw [← this]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    have c3 : R r ^ 2 / 2 ≤ R (cdiv (r * r) (2 * S)) := by
      have := le_cdiv (r * r) (2 * S) (by have := S_posZ; omega)
      unfold R at this ⊢
      have e : ((r : ℝ) / S) ^ 2 / 2 = ((r * r : Int) : ℝ) / ((2 * S : Int) : ℝ) / S := by
        push_cast; field_simp [S_pos.ne']
      rw [e]; exact div_le_div_of_nonneg_right this S_pos.le
    linarith
  have hp := mem_sincosPt m
  have ex : x = R m + h := by rw [hh]; ring
  rw [ex, sin_add, cos_add]
  exact ⟨mem_add (mem_mul hp.1 hCH) (mem_mul hp.2 hH), mem_sub (mem_mul hp.2 hCH) (mem_mul hp.1 hH)⟩


lemma mem_piIv : piIv.Mem π := by
  have a := mem_ofRat 314159265358979323846 (10 ^ 20) (by norm_num)
  have b := mem_ofRat 314159265358979323847 (10 ^ 20) (by norm_num)
  have l := pi_gt_d20; have u := pi_lt_d20
  unfold Mem piIv at *
  constructor
  · refine a.1.trans ?_; norm_num at l ⊢; linarith
  · refine le_trans ?_ b.2; norm_num at u ⊢; linarith

/-! ### monotone endpoint enclosures (`sincosM`) -/

lemma mono_Icc {f : ℝ → ℝ} (hd : Differentiable ℝ f) {a b x : ℝ} (hx : x ∈ Set.Icc a b)
    (h : ∀ y ∈ Set.Icc a b, 0 ≤ deriv f y) : f a ≤ f x ∧ f x ≤ f b := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hd.continuous.continuousOn hd.differentiableOn
    (fun y hy => h y (interior_subset hy))
  exact ⟨hm ⟨le_refl a, hx.1.trans hx.2⟩ hx hx.1, hm hx ⟨hx.1.trans hx.2, le_refl b⟩ hx.2⟩

lemma anti_Icc {f : ℝ → ℝ} (hd : Differentiable ℝ f) {a b x : ℝ} (hx : x ∈ Set.Icc a b)
    (h : ∀ y ∈ Set.Icc a b, deriv f y ≤ 0) : f b ≤ f x ∧ f x ≤ f a := by
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc a b) hd.continuous.continuousOn hd.differentiableOn
    (fun y hy => h y (interior_subset hy))
  exact ⟨hm hx ⟨hx.1.trans hx.2, le_refl b⟩ hx.2, hm ⟨le_refl a, hx.1.trans hx.2⟩ hx hx.1⟩

lemma cav_Icc {f : ℝ → ℝ} (hd : Differentiable ℝ f) (hd' : Differentiable ℝ (deriv f)) {a b x : ℝ}
    (hx : x ∈ Set.Icc a b) (h : ∀ y ∈ Set.Icc a b, deriv (deriv f) y ≤ 0) : min (f a) (f b) ≤ f x := by
  have hc := concaveOn_of_deriv2_nonpos' (convex_Icc a b) hd.differentiableOn hd'.differentiableOn
    (fun y hy => by simpa using h y hy)
  exact hc.min_le_of_mem_Icc ⟨le_refl a, hx.1.trans hx.2⟩ ⟨hx.1.trans hx.2, le_refl b⟩ hx

lemma vex_Icc {f : ℝ → ℝ} (hd : Differentiable ℝ f) (hd' : Differentiable ℝ (deriv f)) {a b x : ℝ}
    (hx : x ∈ Set.Icc a b) (h : ∀ y ∈ Set.Icc a b, 0 ≤ deriv (deriv f) y) : f x ≤ max (f a) (f b) := by
  have hc := convexOn_of_deriv2_nonneg' (convex_Icc a b) hd.differentiableOn hd'.differentiableOn
    (fun y hy => by simpa using h y hy)
  exact hc.le_max_of_mem_Icc ⟨le_refl a, hx.1.trans hx.2⟩ ⟨hx.1.trans hx.2, le_refl b⟩ hx

lemma R0le {a : Int} (h : 0 ≤ a) : 0 ≤ R a := by simpa [R_zero] using R_le_R h
lemma Rle0 {a : Int} (h : a ≤ 0) : R a ≤ 0 := by simpa [R_zero] using R_le_R h

lemma mem_sincosM {X : Iv} {x : ℝ} (hx : X.Mem x) : (sincosM X).1.Mem (sin x) ∧ (sincosM X).2.Mem (cos x) := by
  have hp := mem_sincosIv hx
  have hI : x ∈ Set.Icc (R X.lo) (R X.hi) := hx
  have hY : ∀ y ∈ Set.Icc (R X.lo) (R X.hi), X.Mem y := fun y hy => hy
  have ha := mem_sincosPt X.lo
  have hb := mem_sincosPt X.hi
  have hlo : R X.lo ∈ Set.Icc (R X.lo) (R X.hi) := ⟨le_refl _, hI.1.trans hI.2⟩
  have hhi : R X.hi ∈ Set.Icc (R X.lo) (R X.hi) := ⟨hI.1.trans hI.2, le_refl _⟩
  have dS : deriv sin = cos := Real.deriv_sin
  have dC : deriv cos = fun x => -sin x := Real.deriv_cos'
  have s1 : sin x ≤ R S := by rw [R_S]; exact sin_le_one x
  have s0 : R (-S) ≤ sin x := by rw [R_neg, R_S]; exact neg_one_le_sin x
  have c1 : cos x ≤ R S := by rw [R_S]; exact cos_le_one x
  have c0 : R (-S) ≤ cos x := by rw [R_neg, R_S]; exact neg_one_le_cos x
  constructor
  · simp only [sincosM, refS]
    refine mem_meet hp.1 ?_
    split_ifs with e1 e2 e3 e4
    · have m := mono_Icc Real.differentiable_sin hI (fun y hy => by
        rw [dS]; exact le_trans (R0le e1) (mem_sincosIv (hY y hy)).2.1)
      exact ⟨ha.1.1.trans m.1, m.2.trans hb.1.2⟩
    · have m := anti_Icc Real.differentiable_sin hI (fun y hy => by
        rw [dS]; exact le_trans (mem_sincosIv (hY y hy)).2.2 (Rle0 e2))
      exact ⟨hb.1.1.trans m.1, m.2.trans ha.1.2⟩
    · have m := cav_Icc Real.differentiable_sin (by rw [dS]; exact Real.differentiable_cos) hI (fun y hy => by
        rw [dS, dC]; have := le_trans (R0le e3) (mem_sincosIv (hY y hy)).1.1; linarith)
      refine ⟨le_trans ?_ m, s1⟩
      exact le_min ((R_le_R (min_le_left _ _)).trans ha.1.1) ((R_le_R (min_le_right _ _)).trans hb.1.1)
    · have m := vex_Icc Real.differentiable_sin (by rw [dS]; exact Real.differentiable_cos) hI (fun y hy => by
        rw [dS, dC]; have := le_trans (mem_sincosIv (hY y hy)).1.2 (Rle0 e4); linarith)
      refine ⟨s0, m.trans ?_⟩
      exact max_le (ha.1.2.trans (R_le_R (le_max_left _ _))) (hb.1.2.trans (R_le_R (le_max_right _ _)))
    · exact ⟨s0, s1⟩
  · simp only [sincosM, refC]
    refine mem_meet hp.2 ?_
    have dC' : Differentiable ℝ (deriv cos) := by rw [dC]; exact Real.differentiable_sin.neg
    split_ifs with e1 e2 e3 e4
    · have m := anti_Icc Real.differentiable_cos hI (fun y hy => by
        rw [dC]; have := le_trans (R0le e1) (mem_sincosIv (hY y hy)).1.1; linarith)
      exact ⟨hb.2.1.trans m.1, m.2.trans ha.2.2⟩
    · have m := mono_Icc Real.differentiable_cos hI (fun y hy => by
        rw [dC]; have := le_trans (mem_sincosIv (hY y hy)).1.2 (Rle0 e2); linarith)
      exact ⟨ha.2.1.trans m.1, m.2.trans hb.2.2⟩
    · have m := cav_Icc Real.differentiable_cos dC' hI (fun y hy => by
        have e : deriv (deriv cos) y = -cos y := by rw [dC]; simp
        rw [e]; have := le_trans (R0le e3) (mem_sincosIv (hY y hy)).2.1; linarith)
      refine ⟨le_trans ?_ m, c1⟩
      exact le_min ((R_le_R (min_le_left _ _)).trans ha.2.1) ((R_le_R (min_le_right _ _)).trans hb.2.1)
    · have m := vex_Icc Real.differentiable_cos dC' hI (fun y hy => by
        have e : deriv (deriv cos) y = -cos y := by rw [dC]; simp
        rw [e]; have := le_trans (mem_sincosIv (hY y hy)).2.2 (Rle0 e4); linarith)
      refine ⟨c0, m.trans ?_⟩
      exact max_le (ha.2.2.trans (R_le_R (le_max_left _ _))) (hb.2.2.trans (R_le_R (le_max_right _ _)))
    · exact ⟨c0, c1⟩

end N5Far
