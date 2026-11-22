/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Geo
import Mathlib.Analysis.Real.Pi.Bounds
/-! Item 1, layer 6 (assembly, part 2): initial boxes from the angle hypotheses, angle bounds from the final boxes,
and the generic conclusion `ac_conclude` for an AC certificate. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom
noncomputable section

def degA (q : ℝ) : ℝ := q * Real.pi / 180

lemma ac_tan_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y < Real.pi / 2) : 0 ≤ Real.tan y := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩).le
lemma ac_tan_le_rat {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.tan y ≤ y / (1 - y ^ 2 / 2) := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := y)
  have hp : 0 < 1 - y ^ 2 / 2 := by nlinarith
  have hs := Real.sin_le h0
  have hs0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])
  rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ (by linarith) hp]
  nlinarith [mul_le_mul_of_nonneg_left hc h0]
lemma ac_abs_tan (y : ℝ) (hy : |y| < Real.pi / 2) : |Real.tan y| = Real.tan |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (ac_tan_nonneg h (by rwa [abs_of_nonneg h] at hy))]
  · rw [abs_of_nonpos h, show Real.tan y = - Real.tan (-y) by rw [Real.tan_neg, neg_neg], abs_neg,
      abs_of_nonneg (ac_tan_nonneg (by linarith) (by rwa [abs_of_nonpos h] at hy))]
lemma ac_tan_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < Real.pi / 2) : Real.tan a ≤ Real.tan b :=
  Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hb⟩ hab

/-- upper bound of `|tan y|` from `|y| ≤ θ < π/2`. -/
lemma abs_tan_le (y θ : ℝ) (hy : |y| ≤ θ) (hθ : θ < Real.pi / 2) : |Real.tan y| ≤ Real.tan θ := by
  rw [ac_abs_tan y (by linarith)]; exact ac_tan_mono (abs_nonneg y) hy hθ

/-- `|tan y| ≤ q ≤ θ` (with `|y| < π/2`, `0 ≤ θ < π/2`) gives `|y| ≤ θ`, using `θ ≤ tan θ`. -/
lemma abs_le_of_tan (y θ q : ℝ) (hy : |y| < Real.pi / 2) (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ht : |Real.tan y| ≤ q) (hq : q ≤ θ) : |y| ≤ θ := by
  by_contra h; push_neg at h
  have h1 : Real.tan θ < Real.tan |y| :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hθ⟩ ⟨by linarith [Real.pi_pos], hy⟩ h
  have h2 : θ ≤ Real.tan θ := by
    rcases eq_or_lt_of_le hθ0 with e | hp
    · subst e; simp
    · exact (Real.lt_tan hp hθ).le
  rw [ac_abs_tan y hy] at ht; linarith

/-! ### initial boxes: `|a_S| ≤ 90°`, centres `≤ 6°`, `|c_m| ≤ 60°` -/
lemma tan_q90 (x : ℝ) (h : |x| ≤ Real.pi / 2) : |Real.tan (x / 2)| ≤ 1 := by
  have := abs_tan_le (x / 2) (Real.pi / 4) (by rw [abs_div, abs_two]; linarith) (by linarith [Real.pi_pos])
  rwa [Real.tan_pi_div_four] at this
lemma tan_q60 (x : ℝ) (h : |x| ≤ Real.pi / 3) : |Real.tan (x / 2)| ≤ 37 / 64 := by
  have := abs_tan_le (x / 2) (Real.pi / 6) (by rw [abs_div, abs_two]; linarith) (by linarith [Real.pi_pos])
  rw [Real.tan_pi_div_six] at this
  refine this.trans ?_
  have hs : (64 / 37 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
lemma tan_q6 (x : ℝ) (h : |x| ≤ degA 6) : |Real.tan (x / 2)| ≤ 27 / 512 := by
  have hpi := Real.pi_lt_d6
  have hy : |x / 2| ≤ 6 * 3.141593 / 360 := by
    rw [abs_div, abs_two]; unfold degA at h; nlinarith
  refine (abs_tan_le _ _ hy (by linarith [Real.pi_gt_three])).trans ?_
  refine (ac_tan_le_rat (by norm_num) (by norm_num)).trans ?_
  norm_num

/-! ### final bounds -/
/-- all boxes of `L` have `|lo d|, |hi d| ≤ K`. -/
def allAbs (L : List Box) (d : Fin 3) (K : ℤ) : Bool := L.all fun b => decide (|b.lo d| ≤ K ∧ |b.hi d| ≤ K)

lemma abs_of_allAbs (g : Fin 3 → ℝ) (hg : ∀ d, 0 ≤ g d) (L : List Box) (d : Fin 3) (K : ℤ)
    (h : allAbs L d K = true) (t : Fin 3 → ℝ) (ht : ∃ b ∈ L, InBox g b t) : |t d| ≤ K * g d := by
  obtain ⟨b, hb, hbt⟩ := ht
  simp only [allAbs, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h b hb; obtain ⟨k1, k2⟩ := hbt d
  have e1 : (|b.lo d| : ℝ) ≤ K := by exact_mod_cast h1
  have e2 : (|b.hi d| : ℝ) ≤ K := by exact_mod_cast h2
  rw [abs_le]; constructor
  · have : -(K : ℝ) ≤ b.lo d := by have := neg_abs_le (b.lo d : ℝ); linarith
    nlinarith [hg d]
  · have : (b.hi d : ℝ) ≤ K := (le_abs_self _).trans e2
    nlinarith [hg d]

/-! ### the conclusion of an AC certificate on the standard data -/
def hSstd : Fin 3 → ℕ × ℕ := ![(1, 0), (27, 9), (27, 9)]
def hEstd : Fin 3 → Fin 3 → ℕ × ℕ := fun _ => ![(27, 9), (27, 9), (37, 6)]
def rootB : Box := ⟨![-(2 ^ 40), -(2 ^ 40), -(2 ^ 40)], ![2 ^ 40, 2 ^ 40, 2 ^ 40]⟩
def initRoot : State := ⟨[rootB], ![[rootB], [rootB], [rootB]]⟩
abbrev PPstd : ProblemP := VDstd.prob hSstd hEstd

lemma inBox_root (h : Fin 3 → ℕ × ℕ) (t : Fin 3 → ℝ) (ht : ∀ d, |t d| ≤ ((h d).1 : ℝ) / 2 ^ (h d).2) :
    InBox (grid h) rootB t := by
  intro d
  have e : ((2 : ℝ) ^ 40) * grid h d = ((h d).1 : ℝ) / 2 ^ (h d).2 := by
    simp only [grid, JJ, pow_add]; field_simp
  have hl : ((rootB.lo d : ℤ) : ℝ) = -(2 ^ 40) := by fin_cases d <;> simp [rootB] <;> norm_num
  have hh : ((rootB.hi d : ℤ) : ℝ) = 2 ^ 40 := by fin_cases d <;> simp [rootB] <;> norm_num
  rw [hl, hh]
  have := abs_le.mp (ht d)
  constructor <;> nlinarith

lemma evalV_P0 (i : Fin 3) (t : Fin 3 → ℝ) : evalV (Pv 0 i) t = evalV (Pv 0 i) 0 := by
  have h1 := Pv_eq 0 (by norm_num) i (t 0) (t 1) (t 2)
  have h2 := Pv_eq 0 (by norm_num) i 0 0 0
  have e1 : (![t 0, t 1, t 2] : Fin 3 → ℝ) = t := by funext d; fin_cases d <;> rfl
  have e2 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by funext d; fin_cases d <;> rfl
  rw [e1] at h1; rw [e2] at h2; rw [h1, h2]; simp [numPose]
lemma evalV_N0 (i : Fin 3) (t : Fin 3 → ℝ) : evalV (Pn 0 i) t = evalV (Pn 0 i) 0 := by
  have h1 := Pn_eq 0 (by norm_num) i (t 0) (t 1) (t 2)
  have h2 := Pn_eq 0 (by norm_num) i 0 0 0
  have e1 : (![t 0, t 1, t 2] : Fin 3 → ℝ) = t := by funext d; fin_cases d <;> rfl
  have e2 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by funext d; fin_cases d <;> rfl
  rw [e1] at h1; rw [e2] at h2; rw [h1, h2]; simp [numPose]

/-- hypotheses of item 1 on the Euler angles. -/
structure Item1Hyp (x : ℕ → ℝ) : Prop where
  aS : |x 0| ≤ Real.pi / 2
  cen : ∀ i ∈ [1, 2, 3, 4, 6, 7, 9, 10], |x i| ≤ degA 6
  spin : ∀ i ∈ [5, 8, 11], |x i| ≤ Real.pi / 3
  vx : ∀ m : Fin 3, EVX x 1 (m + 2) ∧ EVX x 0 (m + 2)

lemma item1_angok (x : ℕ → ℝ) (h : Item1Hyp x) (n : ℕ) (hn : n < 5) : AngOKn x n := by
  have hpi := Real.pi_gt_three
  have c6 : degA 6 < Real.pi := by unfold degA; nlinarith
  have s3 : Real.pi / 3 < Real.pi := by linarith
  have a0 := h.aS
  have c1 := h.cen 1 (by simp); have c2 := h.cen 2 (by simp); have c3 := h.cen 3 (by simp)
  have c4 := h.cen 4 (by simp); have c6' := h.cen 6 (by simp); have c7 := h.cen 7 (by simp)
  have c9 := h.cen 9 (by simp); have c10 := h.cen 10 (by simp)
  have s5 := h.spin 5 (by simp); have s8 := h.spin 8 (by simp); have s11 := h.spin 11 (by simp)
  have b : ∀ i < 12, |x i| < Real.pi := by
    intro i hi
    interval_cases i <;> linarith
  intro d hd
  apply b
  interval_cases n <;> simp [offTab] <;> omega

/-- conclusion of an AC certificate whose final boxes satisfy the integer bounds `KS` (S spin axis) and `KE`
(E spin axes): the spins satisfy |a_S| ≤ 19° and |c_m| ≤ 13.5°. -/
theorem ac_conclude (fS fE0 fE1 fE2 : List Box) (KS KE : ℤ)
    (cert : ∀ tS tE, FeasP PPstd tS tE → InvP PPstd initRoot tS tE → InvP PPstd ⟨fS, ![fE0, fE1, fE2]⟩ tS tE)
    (hKS : allAbs fS 0 KS = true) (hKE0 : allAbs fE0 2 KE = true) (hKE1 : allAbs fE1 2 KE = true)
    (hKE2 : allAbs fE2 2 KE = true)
    (hKSv : (KS : ℝ) / 2 ^ 40 ≤ 1658 / 10000) (hKEv : (KE : ℝ) * 37 / 2 ^ 46 ≤ 1178 / 10000)
    (x : ℕ → ℝ) (h : Item1Hyp x) :
    |x 0| ≤ degA 19 ∧ ∀ m : Fin 3, |x (3 * m + 5)| ≤ degA (27 / 2) := by
  have hpi := Real.pi_gt_d6
  have hpi4 := Real.pi_lt_d6
  set tS := tri x 1; set tE : Fin 3 → Fin 3 → ℝ := fun m => tri x (m + 2)
  have ok : ∀ n < 5, AngOKn x n := item1_angok x h
  have hF : FeasP PPstd tS tE := by
    intro m
    have hm : (m : ℕ) + 2 < 5 := by omega
    constructor
    · exact evx_to_vx x 1 (m + 2) (by norm_num) hm (ok 1 (by norm_num)) (ok _ hm) (h.vx m).1
    · have := evx_to_vx x 0 (m + 2) (by norm_num) hm (ok 0 (by norm_num)) (ok _ hm) (h.vx m).2
      simp only [PPstd, VData.prob, VDstd]
      simpa only [evalV_P0 _ (tri x 0), evalV_N0 _ (tri x 0)] using this
  have hcen : ∀ i ∈ [1, 2, 3, 4, 6, 7, 9, 10], |Real.tan (x i / 2)| ≤ 27 / 512 := fun i hi => tan_q6 _ (h.cen i hi)
  have hsp : ∀ i ∈ [5, 8, 11], |Real.tan (x i / 2)| ≤ 37 / 64 := fun i hi => tan_q60 _ (h.spin i hi)
  have hI : InvP PPstd initRoot tS tE := by
    refine ⟨⟨rootB, by simp [initRoot], inBox_root _ _ fun d => ?_⟩, fun m => ⟨rootB, ?_, inBox_root _ _ fun d => ?_⟩⟩
    · fin_cases d
      · have := tan_q90 _ h.aS; norm_num [tS, tri, hSstd, offTab] at this ⊢; exact this
      · have := hcen 1 (by simp); norm_num [tS, tri, hSstd, offTab] at this ⊢; exact this
      · have := hcen 2 (by simp); norm_num [tS, tri, hSstd, offTab] at this ⊢; exact this
    · fin_cases m <;> simp [initRoot]
    · fin_cases m <;> fin_cases d
      · have := hcen 3 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
      · have := hcen 4 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
      · have := hsp 5 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
      · have := hcen 6 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
      · have := hcen 7 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
      · have := hsp 8 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
      · have := hcen 9 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
      · have := hcen 10 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
      · have := hsp 11 (by simp); norm_num [tE, tri, hEstd, offTab] at this ⊢; exact this
  obtain ⟨hS, hE⟩ := cert tS tE hF hI
  have hgS : ∀ d, 0 ≤ grid hSstd d := fun d => by simp only [grid]; positivity
  have aS := abs_of_allAbs _ hgS _ 0 KS hKS tS hS
  have g0 : grid hSstd 0 = 1 / 2 ^ 40 := by simp [grid, hSstd, JJ]
  rw [g0] at aS
  constructor
  · have h1 : |Real.tan (x 0 / 2)| ≤ 1658 / 10000 := by
      have : tS 0 = Real.tan (x 0 / 2) := by simp [tS, tri, offTab]
      rw [← this]; refine aS.trans ?_; rw [mul_one_div]; exact hKSv
    have h2 := abs_le_of_tan (x 0 / 2) (degA 19 / 2) (1658 / 10000)
      (by rw [abs_div, abs_two]; linarith [h.aS, Real.pi_pos]) (by unfold degA; positivity)
      (by unfold degA; linarith [Real.pi_pos]) h1 (by unfold degA; nlinarith)
    rw [abs_div, abs_two] at h2; linarith
  · intro m
    have hgE : ∀ d, 0 ≤ grid (hEstd m) d := fun d => by simp only [grid]; positivity
    have hKm : allAbs ((![fE0, fE1, fE2] : Fin 3 → List Box) m) 2 KE = true := by
      fin_cases m <;> assumption
    have aE := abs_of_allAbs _ hgE _ 2 KE hKm (tE m) (hE m)
    have g2 : grid (hEstd m) 2 = 37 / 2 ^ 46 := by simp [grid, hEstd, JJ]
    rw [g2] at aE
    have hx : tE m 2 = Real.tan (x (3 * m + 5) / 2) := by
      fin_cases m <;> simp [tE, tri, offTab] <;> norm_num
    have hsp' : |x (3 * m + 5)| ≤ Real.pi / 3 := by
      fin_cases m <;> simpa using h.spin _ (by simp)
    have h1 : |Real.tan (x (3 * m + 5) / 2)| ≤ 1178 / 10000 := by
      rw [← hx]; refine aE.trans ?_; rw [show (KE : ℝ) * (37 / 2 ^ 46) = KE * 37 / 2 ^ 46 by ring]; exact hKEv
    have h2 := abs_le_of_tan (x (3 * m + 5) / 2) (degA (27 / 2) / 2) (1178 / 10000)
      (by rw [abs_div, abs_two]; linarith [Real.pi_pos]) (by unfold degA; positivity)
      (by unfold degA; linarith [Real.pi_pos]) h1 (by unfold degA; nlinarith)
    rw [abs_div, abs_two] at h2; linarith

end
end N5Pilot.AC
#print axioms N5Pilot.AC.ac_conclude
