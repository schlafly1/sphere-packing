/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Fast
import N5F64.Proof.Div
import N5Far.Trig
/-!
# Certified sin / cos / π enclosures in 64-bit fixed point

* `sincosPt a` (`|R a| ≤ 8`): Taylor at `y = R a / 2^16` (error `≤ 2^-56`, absorbed by `widen · 1`), then 16
  double-angle steps (`dbl`, whose fast path is removed by `dbl_eq`).
* `sincosIv X`: the addition formula around the midpoint; an interval with an infinite end gives `[-1,1]²`.
* `piIv`, `h3I`: the production `N5Far` (scale `2^80`) constants rounded outward by `ofIv80` (`mem_ofIv80`).
-/
set_option autoImplicit false

namespace N5F64
open Real Iv

/-! ### generic helpers -/

lemma R_add_of {a b : Int64} (ha : Bd a) (hb : Bd b) : R (a + b) = R a + R b := by
  rw [R_of (toInt_add_of ha hb)]; unfold R; push_cast; ring

lemma R_sub_of {a b : Int64} (ha : Bd a) (hb : Bd b) : R (a - b) = R a - R b := by
  rw [R_of (toInt_sub_of ha hb)]; unfold R; push_cast; ring

lemma R_neg_of {a : Int64} (ha : Bd a) : R (0 - a) = -R a := by
  rw [R_of (toInt_neg_of ha)]; unfold R; push_cast; ring

lemma R_le_iff {a b : Int64} : R a ≤ R b ↔ a.toInt ≤ b.toInt := by
  unfold R; rw [div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl

lemma one_toInt : (1 : Int64).toInt = 1 := by decide
lemma R_one : R 1 = 1 / 2 ^ 56 := by rw [R_of one_toInt]; norm_num
lemma bd_one : Bd 1 := by unfold Bd; rw [one_toInt]; omega

/-- doubling -/
theorem mem_two {I : Iv} {x : ℝ} (hx : I.Mem x) : (two I).Mem (2 * x) := by
  obtain ⟨bl, bh, lx, hx'⟩ := hx
  have el := toInt_add_of bl bl; have eh := toInt_add_of bh bh
  unfold two
  refine ⟨bd_clamp _, bd_clamp _, lob_clamp ?_, hib_clamp ?_⟩
  · rcases lx with h | h
    · left; rw [el]; unfold Bd at bl; omega
    · right; rw [R_add_of bl bl]; linarith
  · rcases hx' with h | h
    · left; rw [eh]; unfold Bd at bh; omega
    · right; rw [R_add_of bh bh]; linarith

/-- widening by `e ≥ 0` covers every `x` within `R e` of a member -/
lemma mem_widen_of_near {I : Iv} {v x : ℝ} (hv : I.Mem v) {e : Int64} (he : Bd e)
    (h : |x - v| ≤ R e) : (widen I e).Mem x := by
  unfold widen
  have h1 : LoB (0 - e) (x - v) := by right; rw [R_neg_of he]; linarith [(abs_le.1 h).1]
  have h2 : HiB e (x - v) := by right; exact (abs_le.1 h).2
  have l := lob_addLo hv.1 (bd_neg he) hv.2.2.1 h1
  have u := hib_addHi hv.2.1 he hv.2.2.2 h2
  rw [add_sub_cancel] at l u
  exact ⟨bd_addLo hv.1 (bd_neg he), bd_addHi hv.2.1 he, l, u⟩

/-! ### double angle -/

theorem mem_dbl {p : Iv × Iv} {z : ℝ} (h : p.1.Mem (sin z) ∧ p.2.Mem (cos z)) :
    (dbl p).1.Mem (sin (2 * z)) ∧ (dbl p).2.Mem (cos (2 * z)) := by
  obtain ⟨hs, hc⟩ := h
  rw [dbl_eq]; unfold dblG
  constructor
  · rw [sin_two_mul, mul_assoc]; exact mem_two (mem_mul hs hc)
  · apply mem_meet
    · have := mem_sub mem_one (mem_two (mem_sq hs))
      rw [cos_two_mul, cos_sq']; convert this using 1; ring
    · have := mem_sub (mem_two (mem_sq hc)) mem_one
      rw [cos_two_mul]; exact this

theorem mem_iter (n : Nat) : ∀ (p : Iv × Iv) (z : ℝ), p.1.Mem (sin z) ∧ p.2.Mem (cos z) →
    (iter n p).1.Mem (sin (2 ^ n * z)) ∧ (iter n p).2.Mem (cos (2 ^ n * z)) := by
  induction n with
  | zero => intro p z h; simpa [iter] using h
  | succ n ih =>
    intro p z h
    have := ih (dbl p) (2 * z) (mem_dbl h)
    simp only [iter]; rw [pow_succ, mul_assoc]; exact this

/-- `[-1, 1]` -/
lemma mem_unit (x : ℝ) (h : |x| ≤ 1) : (⟨0 - S, S⟩ : Iv).Mem x := by
  refine ⟨bd_neg bd_S, bd_S, Or.inr ?_, Or.inr ?_⟩ <;> dsimp only
  · rw [R_neg_of bd_S, R_S]; exact (abs_le.1 h).1
  · rw [R_S]; exact (abs_le.1 h).2

/-! ### a point -/

lemma P2K_toInt : P2K.toInt = 65536 := by decide
lemma e8S : (8 * S).toInt = 2 ^ 59 := by decide
lemma en8S : (-(8 * S)).toInt = -2 ^ 59 := by decide
lemma six_toInt : (6 : Int64).toInt = 6 := by decide
lemma two_toInt : (2 : Int64).toInt = 2 := by decide

theorem mem_sincosPt (a : Int64) : (sincosPt a).1.Mem (sin (R a)) ∧ (sincosPt a).2.Mem (cos (R a)) := by
  unfold sincosPt
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    rw [le_iff, en8S] at h1; rw [le_iff, e8S] at h2
    have ha : Bd a := by unfold Bd; omega
    set y := R a / 2 ^ 16 with hy
    have hRa : |R a| ≤ 8 := by
      unfold R; rw [abs_le]
      have l : (-2 ^ 59 : ℝ) ≤ a.toInt := by exact_mod_cast h1
      have u : (a.toInt : ℝ) ≤ 2 ^ 59 := by exact_mod_cast h2
      constructor
      · rw [le_div_iff₀ (by positivity)]; linarith
      · rw [div_le_iff₀ (by positivity)]; linarith
    have hy1 : |y| ≤ 1 / 2 ^ 13 := by
      rw [hy, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 16)]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    have hyl : |y| ≤ 1 := hy1.trans (by norm_num)
    have hP : (0 : Int) < P2K.toInt := by rw [P2K_toInt]; norm_num
    have hY : (⟨fdiv a P2K, cdiv a P2K⟩ : Iv).Mem y := by
      refine ⟨bd_fdiv ha hP, bd_cdiv ha hP, Or.inr ?_, Or.inr ?_⟩ <;> dsimp only
      · have := R_fdiv_le ha hP; rw [P2K_toInt] at this; rw [hy]; norm_num at this ⊢; exact this
      · have := le_R_cdiv ha hP; rw [P2K_toInt] at this; rw [hy]; norm_num at this ⊢; exact this
    have h6 : (0 : Int) < (6 : Int64).toInt := by rw [six_toInt]; norm_num
    have h2' : (0 : Int) < (2 : Int64).toInt := by rw [two_toInt]; norm_num
    have hs : (seed a).1.Mem (sin y) := by
      apply mem_widen_of_near (mem_sub hY (mem_divInt (mem_mul (mem_sq hY) hY) h6)) bd_one
      rw [six_toInt, R_one]; push_cast
      have b := sin_bound hyl
      have : |y| ^ 5 ≤ (1 / 2 ^ 13) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hy1 5
      have e : y - y ^ 2 * y / 6 = y - y ^ 3 / 6 := by ring
      rw [e]; refine b.trans ?_
      calc |y| ^ 5 / 100 ≤ (1 / 2 ^ 13) ^ 5 / 100 := by gcongr
        _ ≤ 1 / 2 ^ 56 := by norm_num
    have hc : (seed a).2.Mem (cos y) := by
      apply mem_widen_of_near (mem_sub mem_one (mem_divInt (mem_sq hY) h2')) bd_one
      rw [two_toInt, R_one]; push_cast
      have b := cos_bound hyl
      have : |y| ^ 4 ≤ (1 / 2 ^ 13) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hy1 4
      refine b.trans ?_
      calc |y| ^ 4 * (5 / 96) ≤ (1 / 2 ^ 13) ^ 4 * (5 / 96) := by gcongr
        _ ≤ 1 / 2 ^ 56 := by norm_num
    have := mem_iter 16 (seed a) y ⟨hs, hc⟩
    have e : (2 : ℝ) ^ 16 * y = R a := by rw [hy]; field_simp
    rw [e] at this; exact this
  · exact ⟨mem_unit _ (abs_sin_le_one _), mem_unit _ (abs_cos_le_one _)⟩

/-! ### an interval: midpoint and radius -/

lemma infI_false {I : Iv} (h : infI I = false) : -Bz < I.lo.toInt ∧ I.hi.toInt < Bz := by
  unfold infI at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, le_iff, negB_toInt, B_toInt] at h
  omega

/-- the midpoint / radius of a finite interval -/
lemma mid_core {I : Iv} {x : ℝ} (hx : I.Mem x) (hinf : infI I = false) :
    Bd (fdiv (I.lo + I.hi) 2) ∧ Bd (max (fdiv (I.lo + I.hi) 2 - I.lo) (I.hi - fdiv (I.lo + I.hi) 2)) ∧
    0 ≤ (max (fdiv (I.lo + I.hi) 2 - I.lo) (I.hi - fdiv (I.lo + I.hi) 2)).toInt ∧
    |x - R (fdiv (I.lo + I.hi) 2)| ≤ R (max (fdiv (I.lo + I.hi) 2 - I.lo) (I.hi - fdiv (I.lo + I.hi) 2)) := by
  obtain ⟨bl, bh, lx, hx'⟩ := hx
  have hf := infI_false hinf
  have lx' : R I.lo ≤ x := lx.resolve_left (by omega)
  have hx'' : x ≤ R I.hi := hx'.resolve_left (by omega)
  have hle : I.lo.toInt ≤ I.hi.toInt := R_le_iff.1 (lx'.trans hx'')
  have es := toInt_add_of bl bh
  have h2 : (0 : Int) < (2 : Int64).toInt := by rw [two_toInt]; norm_num
  set m := fdiv (I.lo + I.hi) 2 with hm
  have em : m.toInt = (I.lo.toInt + I.hi.toInt) / 2 := by
    rw [hm, fdiv_toInt_w (by rw [es]; unfold Bd at bl bh; omega) h2, es, two_toInt]
  have bm : Bd m := by unfold Bd at *; rw [em]; omega
  have e1 := toInt_sub_of bm bl
  have e2 := toInt_sub_of bh bm
  set r := max (m - I.lo) (I.hi - m) with hr
  have er : r.toInt = max (m.toInt - I.lo.toInt) (I.hi.toInt - m.toInt) := by rw [hr, max_toInt, e1, e2]
  refine ⟨bm, ?_, ?_, ?_⟩
  · unfold Bd at *; rw [er]; omega
  · rw [er]; omega
  · have a1 : R (m - I.lo) ≤ R r := R_le_iff.2 (by rw [er, e1]; omega)
    have a2 : R (I.hi - m) ≤ R r := R_le_iff.2 (by rw [er, e2]; omega)
    rw [R_sub_of bm bl] at a1; rw [R_sub_of bh bm] at a2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `midr I = (m, r)`: `x` is within `r` of `m`, or `r = B` (`∞`, the interval has an infinite end) -/
theorem midr_sound {I : Iv} {x : ℝ} (hx : I.Mem x) :
    Bd (midr I).1 ∧ Bd (midr I).2 ∧ 0 ≤ (midr I).2.toInt ∧
      (Bz ≤ (midr I).2.toInt ∨ |x - R (midr I).1| ≤ R (midr I).2) := by
  unfold midr; dsimp only
  cases hinf : infI I
  · obtain ⟨bm, br, r0, hr⟩ := mid_core hx hinf
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨bm, br, r0, Or.inr hr⟩
  · simp only [ite_true]
    obtain ⟨bl, bh, -, -⟩ := hx
    have es := toInt_add_of bl bh
    have h2 : (0 : Int) < (2 : Int64).toInt := by rw [two_toInt]; norm_num
    have em := fdiv_toInt_w (a := I.lo + I.hi) (by rw [es]; unfold Bd at bl bh; omega) h2
    rw [es, two_toInt] at em
    refine ⟨by unfold Bd at *; rw [em]; omega, bd_B, by rw [B_toInt]; omega, Or.inl (by rw [B_toInt])⟩

/-! ### an interval -/

lemma mem_sinH {r : Int64} (br : Bd r) {h : ℝ} (hr : |h| ≤ R r) : (⟨0 - r, r⟩ : Iv).Mem (sin h) := by
  have hs := abs_le.1 ((abs_sin_le_abs).trans hr)
  refine ⟨bd_neg br, br, Or.inr ?_, Or.inr ?_⟩ <;> dsimp only
  · rw [R_neg_of br]; exact hs.1
  · exact hs.2

lemma mem_cosH {r : Int64} {h : ℝ} (hr : |h| ≤ R r) :
    (⟨S - cdiv (fmulU r r) 2, S⟩ : Iv).Mem (cos h) := by
  have sp := fmulU_spec r r
  set f := fmulU r r with hf
  have h2 : (0 : Int) < (2 : Int64).toInt := by rw [two_toInt]; norm_num
  have f0 : 0 ≤ f.toInt := by
    rcases sp.ge with g | g
    · omega
    · nlinarith
  have ec := cdiv_toInt sp.bd h2
  rw [two_toInt] at ec
  have bc := bd_cdiv sp.bd h2
  set c := cdiv f 2 with hc
  have bf := sp.bd
  have bsc : Bd (S - c) := by
    unfold Bd at *; rw [toInt_sub_of bd_S bc, S_toInt, ec]; omega
  refine ⟨bsc, bd_S, Or.inr ?_, Or.inr ?_⟩ <;> dsimp only
  · rw [R_sub_of bd_S bc, R_S]
    rcases sp.ge with g | g
    · have hc2 : (2 ^ 61 - 1 : Int) ≤ c.toInt := by rw [ec]; omega
      have : (2 : ℝ) ≤ R c := by
        unfold R; rw [le_div_iff₀ (by positivity)]
        have : ((2 ^ 61 - 1 : Int) : ℝ) ≤ c.toInt := by exact_mod_cast hc2
        push_cast at this; linarith
      linarith [neg_one_le_cos h]
    · have hfc : f.toInt ≤ 2 * c.toInt := by rw [ec]; omega
      have hi : r.toInt * r.toInt ≤ 2 * c.toInt * 2 ^ 56 := by linarith
      have hr' : ((r.toInt : ℝ)) * r.toInt ≤ 2 * c.toInt * 2 ^ 56 := by exact_mod_cast hi
      have c3 : R r ^ 2 / 2 ≤ R c := by
        unfold R; rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have c2 : h ^ 2 ≤ R r ^ 2 := by
        rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
      have c1 := one_sub_sq_div_two_le_cos (x := h)
      linarith
  · rw [R_S]; exact cos_le_one h

theorem mem_sincosIv {X : Iv} {x : ℝ} (hx : X.Mem x) :
    (sincosIv X).1.Mem (sin x) ∧ (sincosIv X).2.Mem (cos x) := by
  unfold sincosIv
  cases hinf : infI X
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨bm, br, r0, hr⟩ := mid_core hx hinf
    set m := fdiv (X.lo + X.hi) 2
    set r := max (m - X.lo) (X.hi - m)
    have hp := mem_sincosPt m
    have hH := mem_sinH br hr
    have hC := mem_cosH hr
    have ex : x = R m + (x - R m) := by ring
    rw [ex, sin_add, cos_add]
    exact ⟨mem_add (mem_mul hp.1 hC) (mem_mul hp.2 hH), mem_sub (mem_mul hp.2 hC) (mem_mul hp.1 hH)⟩
  · simp only [ite_true]
    exact ⟨mem_unit _ (abs_sin_le_one _), mem_unit _ (abs_cos_le_one _)⟩

/-! ### constants from `N5Far` (scale `2^80`), rounded outward -/

lemma toInt_ofInt_of {n : Int} (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) : (Int64.ofInt n).toInt = n := by
  rw [Int64.toInt_ofInt]; exact bmod64 h1 h2

theorem mem_ofIv80 {I : N5Far.Iv} {x : ℝ} (h : I.Mem x) (hl : -2 ^ 85 ≤ I.lo ∧ I.lo ≤ 2 ^ 85)
    (hh : -2 ^ 85 ≤ I.hi ∧ I.hi ≤ 2 ^ 85) : (ofIv80 I).Mem x := by
  unfold ofIv80 ofI80D ofI80U
  have el : (Int64.ofInt (I.lo / 16777216)).toInt = I.lo / 16777216 := toInt_ofInt_of (by omega) (by omega)
  have eh : (Int64.ofInt (N5Far.cdiv I.hi 16777216)).toInt = N5Far.cdiv I.hi 16777216 :=
    toInt_ofInt_of (by unfold N5Far.cdiv; omega) (by unfold N5Far.cdiv; omega)
  refine ⟨by unfold Bd; rw [el]; omega, by unfold Bd; rw [eh]; unfold N5Far.cdiv; omega, Or.inr ?_, Or.inr ?_⟩ <;>
    dsimp only
  · rw [R_of el]; refine le_trans ?_ h.1
    unfold N5Far.R; rw [N5Far.S_eq]
    have := N5Far.ediv_le I.lo 16777216 (by norm_num)
    calc ((I.lo / 16777216 : Int) : ℝ) / 2 ^ 56 ≤ ((I.lo : ℝ) / ((16777216 : Int) : ℝ)) / 2 ^ 56 := by gcongr
      _ = (I.lo : ℝ) / (((2 : Int) ^ 80 : Int) : ℝ) := by push_cast; ring
  · rw [R_of eh]; refine le_trans h.2 ?_
    unfold N5Far.R; rw [N5Far.S_eq]
    have := N5Far.le_cdiv I.hi 16777216 (by norm_num)
    calc (I.hi : ℝ) / (((2 : Int) ^ 80 : Int) : ℝ) = ((I.hi : ℝ) / ((16777216 : Int) : ℝ)) / 2 ^ 56 := by
          push_cast; ring
      _ ≤ ((N5Far.cdiv I.hi 16777216 : Int) : ℝ) / 2 ^ 56 := by gcongr

theorem mem_piIv : piIv.Mem π :=
  mem_ofIv80 N5Far.mem_piIv (by decide) (by decide)

/-- (the production `N5Far.s3_bounds`/`mem_h3I`, which live in `N5Far.Cell`) -/
lemma far_s3_bounds : N5Far.R N5Far.s3L ≤ √3 ∧ √3 ≤ N5Far.R (N5Far.s3L + 1) := by
  have hS := N5Far.S_pos
  have k1 : (N5Far.s3L : ℝ) * N5Far.s3L ≤ 3 * N5Far.S * N5Far.S := by
    exact_mod_cast (by norm_num [N5Far.s3L, N5Far.S] : N5Far.s3L * N5Far.s3L ≤ 3 * N5Far.S * N5Far.S)
  have k2 : (3 : ℝ) * N5Far.S * N5Far.S ≤ ((N5Far.s3L + 1 : Int) : ℝ) * ((N5Far.s3L + 1 : Int) : ℝ) := by
    exact_mod_cast (by norm_num [N5Far.s3L, N5Far.S] : 3 * N5Far.S * N5Far.S ≤ (N5Far.s3L + 1) * (N5Far.s3L + 1))
  have p1 : (0 : ℝ) ≤ N5Far.s3L := by exact_mod_cast (by norm_num [N5Far.s3L] : (0 : Int) ≤ N5Far.s3L)
  have p2 : (0 : ℝ) ≤ ((N5Far.s3L + 1 : Int) : ℝ) := by push_cast; linarith
  unfold N5Far.R
  constructor
  · rw [Real.le_sqrt (div_nonneg p1 hS.le) (by norm_num), div_pow, div_le_iff₀ (by positivity)]; nlinarith
  · have : (3 : ℝ) ≤ (((N5Far.s3L + 1 : Int) : ℝ) / N5Far.S) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
    calc √3 ≤ √((((N5Far.s3L + 1 : Int) : ℝ) / N5Far.S) ^ 2) := Real.sqrt_le_sqrt this
      _ = _ := Real.sqrt_sq (div_nonneg p2 hS.le)

lemma far_mem_h3I : N5Far.h3I.Mem (√3 / 2) := by
  have hm : (⟨N5Far.s3L, N5Far.s3L + 1⟩ : N5Far.Iv).Mem √3 := ⟨far_s3_bounds.1, far_s3_bounds.2⟩
  have := N5Far.Iv.mem_divInt hm (d := 2) (by norm_num)
  push_cast at this; exact this

theorem mem_h3I : h3I.Mem (√3 / 2) :=
  mem_ofIv80 far_mem_h3I (by decide) (by decide)

lemma S2_toInt : (S / 2).toInt = 2 ^ 55 := by decide

theorem mem_halfI : halfI.Mem (1 / 2) := by
  have b : Bd (S / 2) := by unfold Bd; rw [S2_toInt]; omega
  have e : R (S / 2) = 1 / 2 := by rw [R_of S2_toInt]; norm_num
  exact ⟨b, b, Or.inr (le_of_eq e), Or.inr (le_of_eq e.symm)⟩

lemma three_toInt : (3 : Int64).toInt = 3 := by decide

theorem mem_twoPi3 : twoPi3.Mem (2 * π / 3) := by
  have := mem_divInt (mem_two mem_piIv) (d := 3) (by rw [three_toInt]; norm_num)
  rw [three_toInt] at this; push_cast at this; exact this

/-! ### spin bins -/

/-- the spin bin `(L, idx)`: `φ ∈ [idx, idx + 1] · (2π/3) / 2^L` (as `N5Far.InBin`) -/
def InBin (φ : ℝ) (b : Nat × Nat) : Prop :=
  2 * π / 3 * b.2 / 2 ^ b.1 ≤ φ ∧ φ ≤ 2 * π / 3 * (b.2 + 1) / 2 ^ b.1

theorem mem_binIv {φ : ℝ} {b : Nat × Nat} (h : InBin φ b) : (binIv b).Mem φ := by
  unfold binIv
  split_ifs with hb
  · exact mem_top φ
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hb
    obtain ⟨hL, hi⟩ := hb
    obtain ⟨L, i⟩ := b
    simp only at hL hi h ⊢
    have hk : 2 ^ L * 2 ^ (56 - L) = 2 ^ 56 := by rw [← pow_add]; congr 1; omega
    have n1 : (i + 1) * 2 ^ (56 - L) ≤ 2 ^ 56 := by
      rw [← hk]; exact Nat.mul_le_mul_right _ hi
    have n0 : i * 2 ^ (56 - L) ≤ 2 ^ 56 := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ i)) n1
    have e0 : (Int64.ofNat (i <<< (56 - L))).toInt = ((i * 2 ^ (56 - L) : Nat) : Int) := by
      rw [Nat.shiftLeft_eq]; exact Int64.toInt_ofNat_of_lt (by omega)
    have e1 : (Int64.ofNat ((i + 1) <<< (56 - L))).toInt = (((i + 1) * 2 ^ (56 - L) : Nat) : Int) := by
      rw [Nat.shiftLeft_eq]; exact Int64.toInt_ofNat_of_lt (by omega)
    have hp : (0 : ℝ) < 2 * π / 3 := by positivity
    have L0 : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hkR : (2 : ℝ) ^ L * 2 ^ (56 - L) = 2 ^ 56 := by exact_mod_cast hk
    set u := φ / (2 * π / 3) with huE
    have hu : (⟨Int64.ofNat (i <<< (56 - L)), Int64.ofNat ((i + 1) <<< (56 - L))⟩ : Iv).Mem u := by
      refine ⟨by unfold Bd; rw [e0]; omega, by unfold Bd; rw [e1]; omega, Or.inr ?_, Or.inr ?_⟩ <;>
        dsimp only
      · rw [R_of e0, huE, le_div_iff₀ hp]; push_cast
        have e : (i : ℝ) * 2 ^ (56 - L) / 2 ^ 56 = i / 2 ^ L := by
          rw [← hkR]; field_simp
        rw [e]; calc (i : ℝ) / 2 ^ L * (2 * π / 3) = 2 * π / 3 * i / 2 ^ L := by ring
          _ ≤ φ := h.1
      · rw [R_of e1, huE, div_le_iff₀ hp]; push_cast
        have e : ((i : ℝ) + 1) * 2 ^ (56 - L) / 2 ^ 56 = (i + 1) / 2 ^ L := by
          rw [← hkR]; field_simp
        rw [e]; calc φ ≤ 2 * π / 3 * (i + 1) / 2 ^ L := h.2
          _ = (i + 1) / 2 ^ L * (2 * π / 3) := by ring
    have := mem_mul mem_twoPi3 hu
    have e : 2 * π / 3 * u = φ := by rw [huE]; field_simp
    rw [e] at this; exact this

/-! ### monotone endpoint enclosures (`sincosM`) -/

lemma sincosIv_inf {X : Iv} (h : infI X = true) : sincosIv X = (⟨0 - S, S⟩, ⟨0 - S, S⟩) := by
  unfold sincosIv; rw [if_pos h]

lemma lt0S : ¬ ((0 : Int64) ≤ 0 - S) := by decide
lemma Sle0 : ¬ (S ≤ (0 : Int64)) := by decide

theorem mem_sincosM {X : Iv} {x : ℝ} (hx : X.Mem x) :
    (sincosM X).1.Mem (sin x) ∧ (sincosM X).2.Mem (cos x) := by
  have hp := mem_sincosIv hx
  unfold sincosM; dsimp only
  cases hinf : infI X
  · obtain ⟨bl, bh, lx, hx'⟩ := hx
    have hf := infI_false hinf
    have hI : x ∈ Set.Icc (R X.lo) (R X.hi) := ⟨lx.resolve_left (by omega), hx'.resolve_left (by omega)⟩
    have hY : ∀ y ∈ Set.Icc (R X.lo) (R X.hi), X.Mem y := fun y hy => ⟨bl, bh, Or.inr hy.1, Or.inr hy.2⟩
    have ha := mem_sincosPt X.lo
    have hb := mem_sincosPt X.hi
    have dS : deriv sin = cos := Real.deriv_sin
    have dC : deriv cos = fun x => -sin x := Real.deriv_cos'
    have s1 : HiB S (sin x) := Or.inr (by rw [R_S]; exact sin_le_one x)
    have s0 : LoB (0 - S) (sin x) := Or.inr (by rw [R_neg_of bd_S, R_S]; exact neg_one_le_sin x)
    have c1 : HiB S (cos x) := Or.inr (by rw [R_S]; exact cos_le_one x)
    have c0 : LoB (0 - S) (cos x) := Or.inr (by rw [R_neg_of bd_S, R_S]; exact neg_one_le_cos x)
    have bS := bd_S; have bnS := bd_neg bd_S
    constructor
    · refine mem_meet hp.1 ?_
      unfold refS
      split_ifs with e1 e2 e3 e4 <;> simp only [le_iff, zero_toInt] at *
      · have m := N5Far.mono_Icc Real.differentiable_sin hI (fun y hy => by
          rw [dS]; exact nonneg_of_lo (mem_sincosIv (hY y hy)).2 e1)
        exact ⟨ha.1.1, hb.1.2.1, ha.1.2.2.1.mono m.1, hb.1.2.2.2.mono m.2⟩
      · have m := N5Far.anti_Icc Real.differentiable_sin hI (fun y hy => by
          rw [dS]; exact nonpos_of_hi (mem_sincosIv (hY y hy)).2 e2)
        exact ⟨hb.1.1, ha.1.2.1, hb.1.2.2.1.mono m.1, ha.1.2.2.2.mono m.2⟩
      · have m := N5Far.cav_Icc Real.differentiable_sin (by rw [dS]; exact Real.differentiable_cos) hI
          (fun y hy => by
            rw [dS, dC]; have := nonneg_of_lo (mem_sincosIv (hY y hy)).1 e3; linarith)
        refine ⟨bd_min ha.1.1 hb.1.1, bS, ?_, s1⟩
        rcases le_total (sin (R X.lo)) (sin (R X.hi)) with c | c
        · exact LoB.min_left (ha.1.2.2.1.mono (by rw [min_eq_left c] at m; exact m))
        · exact LoB.min_right (hb.1.2.2.1.mono (by rw [min_eq_right c] at m; exact m))
      · have m := N5Far.vex_Icc Real.differentiable_sin (by rw [dS]; exact Real.differentiable_cos) hI
          (fun y hy => by
            rw [dS, dC]; have := nonpos_of_hi (mem_sincosIv (hY y hy)).1 e4; linarith)
        refine ⟨bnS, bd_max ha.1.2.1 hb.1.2.1, s0, ?_⟩
        rcases le_total (sin (R X.lo)) (sin (R X.hi)) with c | c
        · exact HiB.max_right (hb.1.2.2.2.mono (by rw [max_eq_right c] at m; exact m))
        · exact HiB.max_left (ha.1.2.2.2.mono (by rw [max_eq_left c] at m; exact m))
      · exact ⟨bnS, bS, s0, s1⟩
    · refine mem_meet hp.2 ?_
      have dC' : Differentiable ℝ (deriv cos) := by rw [dC]; exact Real.differentiable_sin.neg
      unfold refC
      split_ifs with e1 e2 e3 e4 <;> simp only [le_iff, zero_toInt] at *
      · have m := N5Far.anti_Icc Real.differentiable_cos hI (fun y hy => by
          rw [dC]; have := nonneg_of_lo (mem_sincosIv (hY y hy)).1 e1; linarith)
        exact ⟨hb.2.1, ha.2.2.1, hb.2.2.2.1.mono m.1, ha.2.2.2.2.mono m.2⟩
      · have m := N5Far.mono_Icc Real.differentiable_cos hI (fun y hy => by
          rw [dC]; have := nonpos_of_hi (mem_sincosIv (hY y hy)).1 e2; linarith)
        exact ⟨ha.2.1, hb.2.2.1, ha.2.2.2.1.mono m.1, hb.2.2.2.2.mono m.2⟩
      · have m := N5Far.cav_Icc Real.differentiable_cos dC' hI (fun y hy => by
          have e : deriv (deriv cos) y = -cos y := by rw [dC]; simp
          rw [e]; have := nonneg_of_lo (mem_sincosIv (hY y hy)).2 e3; linarith)
        refine ⟨bd_min ha.2.1 hb.2.1, bS, ?_, c1⟩
        rcases le_total (cos (R X.lo)) (cos (R X.hi)) with c | c
        · exact LoB.min_left (ha.2.2.2.1.mono (by rw [min_eq_left c] at m; exact m))
        · exact LoB.min_right (hb.2.2.2.1.mono (by rw [min_eq_right c] at m; exact m))
      · have m := N5Far.vex_Icc Real.differentiable_cos dC' hI (fun y hy => by
          have e : deriv (deriv cos) y = -cos y := by rw [dC]; simp
          rw [e]; have := nonpos_of_hi (mem_sincosIv (hY y hy)).2 e4; linarith)
        refine ⟨bnS, bd_max ha.2.2.1 hb.2.2.1, c0, ?_⟩
        rcases le_total (cos (R X.lo)) (cos (R X.hi)) with c | c
        · exact HiB.max_right (hb.2.2.2.2.mono (by rw [max_eq_right c] at m; exact m))
        · exact HiB.max_left (ha.2.2.2.2.mono (by rw [max_eq_left c] at m; exact m))
      · exact ⟨bnS, bS, c0, c1⟩
  · rw [sincosIv_inf hinf]
    unfold refS refC; dsimp only
    simp only [lt0S, Sle0, ↓reduceIte]
    exact ⟨mem_meet (mem_unit _ (abs_sin_le_one _)) (mem_unit _ (abs_sin_le_one _)),
      mem_meet (mem_unit _ (abs_cos_le_one _)) (mem_unit _ (abs_cos_le_one _))⟩

end N5F64
