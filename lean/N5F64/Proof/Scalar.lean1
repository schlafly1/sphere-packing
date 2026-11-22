/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Trig
/-!
# The scalar upper bounds (`ballDK`, `kapI`, `rhoS`, `iabs`, constant products, `sumHi`)

`BH a x`: `a` is in range and an upper bound of the real `x`, or `a ≥ B` (`+∞`). All the scalar code is built
from `addHi`, `fmulU` (of nonnegative quantities), `cdiv` and `sumHi`, which preserve `BH`.
-/
set_option autoImplicit false

namespace N5F64
open Real Iv

/-- a (possibly infinite) upper bound in range -/
def BH (a : Int64) (x : ℝ) : Prop := Bd a ∧ HiB a x

lemma BH.mono {a : Int64} {x y : ℝ} (h : BH a x) (hxy : y ≤ x) : BH a y := ⟨h.1, h.2.mono hxy⟩
lemma BH.of_eq {a : Int64} {x y : ℝ} (h : BH a x) (e : x = y) : BH a y := e ▸ h

/-- reading off a strict test: a finite comparison with a larger end -/
lemma BH.lt {a b : Int64} {x : ℝ} (h : BH a x) (hlt : a < b) (hb : Bd b) : x < R b := by
  rw [lt_iff] at hlt; unfold Bd at hb
  have := h.2.resolve_left (by omega)
  exact this.trans_lt (R_lt_R hlt)

lemma bh_addHi {a b : Int64} {x y : ℝ} (ha : BH a x) (hb : BH b y) : BH (addHi a b) (x + y) :=
  ⟨bd_addHi ha.1 hb.1, hib_addHi ha.1 hb.1 ha.2 hb.2⟩

lemma bh_fmulU {a b : Int64} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (ha : BH a x) (hb : BH b y) :
    BH (fmulU a b) (x * y) :=
  ⟨bd_fmulU a b, cU_pp hx0 hy0 ha.2 hb.2⟩

lemma bh_pt {a : Int64} (ha : Bd a) : BH a (R a) := ⟨ha, Or.inr le_rfl⟩

lemma bh_sumHi_nil : BH (sumHi []) 0 := by
  unfold sumHi; exact ⟨bd_zero, Or.inr (by rw [R_zero' zero_toInt])⟩

lemma bh_sumHi_cons {a : Int64} {l : List Int64} {x y : ℝ} (ha : BH a x) (hl : BH (sumHi l) y) :
    BH (sumHi (a :: l)) (x + y) := by
  unfold sumHi; exact bh_addHi ha hl

/-! ### constant products -/

lemma R_c127 : R (0x00FE000000000000 : Int64) = 127 / 128 := by
  rw [R_of (n := 0x00FE000000000000) (by decide)]; norm_num
lemma R_c34 : R (0x00C0000000000000 : Int64) = 3 / 4 := by
  rw [R_of (n := 0x00C0000000000000) (by decide)]; norm_num
lemma R_c37 : R (0x0094000000000000 : Int64) = 37 / 64 := by
  rw [R_of (n := 0x0094000000000000) (by decide)]; norm_num

lemma bh_const {c : Int64} {k : ℝ} (hk : R c = k) (hc : Bd c) {a : Int64} {x : ℝ} (hx0 : 0 ≤ x) (hk0 : 0 ≤ k)
    (ha : BH a x) : BH (fmulU a c) (k * x) := by
  rw [mul_comm]; exact bh_fmulU hx0 hk0 ha (by rw [← hk]; exact bh_pt hc)

lemma bh_c127 {a : Int64} {x : ℝ} (hx0 : 0 ≤ x) (ha : BH a x) : BH (c127 a) (127 / 128 * x) :=
  bh_const R_c127 (by unfold Bd; decide) hx0 (by norm_num) ha
lemma bh_c34 {a : Int64} {x : ℝ} (hx0 : 0 ≤ x) (ha : BH a x) : BH (c34 a) (3 / 4 * x) :=
  bh_const R_c34 (by unfold Bd; decide) hx0 (by norm_num) ha
lemma bh_c37 {a : Int64} {x : ℝ} (hx0 : 0 ≤ x) (ha : BH a x) : BH (c37 a) (37 / 64 * x) :=
  bh_const R_c37 (by unfold Bd; decide) hx0 (by norm_num) ha

lemma bh_c23 {a : Int64} {x : ℝ} (ha : BH a x) : BH (c23 a) (2 / 3 * x) := by
  have hy := bh_addHi ha ha
  unfold c23; dsimp only
  split_ifs with hb
  · rw [le_iff, B_toInt] at hb; exact ⟨bd_B, Or.inl (by rw [B_toInt])⟩
  · rw [le_iff, B_toInt] at hb
    have h3 : (0 : Int) < (3 : Int64).toInt := by rw [three_toInt]; norm_num
    refine ⟨bd_cdiv hy.1 h3, Or.inr ?_⟩
    have := hy.2.resolve_left (by omega)
    have c := le_R_cdiv hy.1 h3
    rw [three_toInt] at c; push_cast at c
    linarith

/-! ### `iabs`, `kapI` -/

theorem bh_iabs {I : Iv} {x : ℝ} (hx : I.Mem x) : BH (iabs I) |x| := by
  obtain ⟨bl, bh, lx, hx'⟩ := hx
  unfold iabs
  have bA : Bd (if I.lo < 0 then 0 - I.lo else I.lo) := by split_ifs; exacts [bd_neg bl, bl]
  have bB : Bd (if I.hi < 0 then 0 - I.hi else I.hi) := by split_ifs; exacts [bd_neg bh, bh]
  refine ⟨bd_max bA bB, ?_⟩
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0]; apply HiB.max_right
    split_ifs with hn
    · rw [lt_iff, zero_toInt] at hn
      rcases hx' with h | h
      · omega
      · have := R_neg (a := I.hi) hn; linarith
    · exact hx'
  · rw [abs_of_neg h0]; apply HiB.max_left
    split_ifs with hn
    · exact hib_neg bl lx
    · rw [lt_iff, zero_toInt] at hn
      rcases lx with h | h
      · omega
      · have := R_nonneg (a := I.lo) (by omega); linarith

theorem bh_kapI (s : Bool) (mt : Int64) : BH (kapI s mt) (if s then 2 * |cos (R mt / 2)| else 1) := by
  cases s
  · simp only [kapI, Bool.false_eq_true, ite_false]; rw [← R_S]; exact bh_pt bd_S
  · simp only [kapI, ite_true]
    have h2 : (0 : Int) < (2 : Int64).toInt := by rw [two_toInt]; norm_num
    have hm := (mem_sincosIv (mem_divInt (mem_pt mt) h2)).2
    rw [two_toInt] at hm; push_cast at hm
    have hc := bh_iabs hm
    exact (bh_addHi hc hc).of_eq (by ring)

/-! ### the ball radius `D` -/

/-- the midpoint radius is a (possibly infinite) bound of the distance -/
lemma bh_midr {I : Iv} {x : ℝ} (hx : I.Mem x) : BH (midr I).2 |x - R (midr I).1| := by
  obtain ⟨-, br, -, h⟩ := midr_sound hx
  exact ⟨br, h⟩

theorem bh_ballDK {K : Int64} {κ : ℝ} (hK : BH K κ) (hκ : 0 ≤ κ) {T Ψ Φ : Iv} {t ψ φ : ℝ} (ht : T.Mem t)
    (hψ : Ψ.Mem ψ) (hφ : Φ.Mem φ) :
    BH (ballDK K T Ψ Φ) (127 / 128 * (|t - R (midr T).1| + κ * |ψ - R (midr Ψ).1|) +
      3 / 4 * |φ - R (midr Φ).1|) := by
  unfold ballDK
  exact bh_addHi (bh_c127 (by positivity) (bh_addHi (bh_midr ht) (bh_fmulU hκ (abs_nonneg _) hK (bh_midr hψ))))
    (bh_c34 (abs_nonneg _) (bh_midr hφ))

/-- (`N5Far.ballD_sound`, 64-bit) -/
theorem bh_ballD (s : Bool) {T Ψ Φ : Iv} {t ψ φ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) (hφ : Φ.Mem φ) :
    BH (ballD s T Ψ Φ) (127 / 128 * (|t - R (midr T).1| + (if s then 2 * |cos (R (midr T).1 / 2)| else 1) *
      |ψ - R (midr Ψ).1|) + 3 / 4 * |φ - R (midr Φ).1|) :=
  bh_ballDK (bh_kapI s _) (by split_ifs <;> positivity) ht hψ hφ

/-! ### the second-order remainder `ρ` -/

/-- the real remainder bound (as `N5Far.rhoR`) -/
noncomputable def rhoR (s : Bool) (t0 a b c : ℝ) : ℝ :=
  if s then 37 / 64 * (b ^ 2 + c ^ 2) + b * c + 2 * a * b + 2 * |cos (t0 / 2)| * a * c +
      (37 / 64 * |sin t0| + (1 + cos t0) * (1 + 2 / 3 * a)) * a ^ 2
  else 37 / 64 * (a ^ 2 + b ^ 2 + c ^ 2) + a * b + a * c + b * c

theorem bh_rhoS (s : Bool) {sc : Iv × Iv} {t0 : ℝ} (hsc : sc.1.Mem (sin t0) ∧ sc.2.Mem (cos t0)) {K : Int64}
    (hK : BH K (2 * |cos (t0 / 2)|)) {r : I3} {a b c : ℝ} (ha0 : 0 ≤ a) (ha : BH r.p a) (hb0 : 0 ≤ b)
    (hb : BH r.t b) (hc0 : 0 ≤ c) (hc : BH r.f c) :
    BH (rhoS s sc K r) (127 / 128 * rhoR s t0 a b c) := by
  cases s
  · simp only [rhoS, rhoR, Bool.false_eq_true, ite_false]
    have pp := bh_fmulU ha0 ha0 ha ha
    have tt := bh_fmulU hb0 hb0 hb hb
    have ff := bh_fmulU hc0 hc0 hc hc
    have q := bh_c37 (by positivity) (bh_sumHi_cons pp (bh_sumHi_cons tt (bh_sumHi_cons ff bh_sumHi_nil)))
    have L := bh_sumHi_cons q (bh_sumHi_cons (bh_fmulU ha0 hb0 ha hb) (bh_sumHi_cons (bh_fmulU ha0 hc0 ha hc)
      (bh_sumHi_cons (bh_fmulU hb0 hc0 hb hc) bh_sumHi_nil)))
    exact (bh_c127 (by positivity) L).of_eq (by ring)
  · simp only [rhoS, rhoR, ite_true]
    have hc1 : 0 ≤ 1 + cos t0 := by linarith [neg_one_le_cos t0]
    have SN := bh_iabs hsc.1
    have C1 : BH (addHi S sc.2.hi) (1 + cos t0) := by
      have := bh_addHi (bh_pt bd_S) ⟨hsc.2.2.1, hsc.2.2.2.2⟩; rwa [R_S] at this
    have rp2 := bh_fmulU ha0 ha0 ha ha
    have ptt := bh_fmulU ha0 hb0 ha hb
    have T1 := bh_c37 (by positivity) (bh_addHi (bh_fmulU hb0 hb0 hb hb) (bh_fmulU hc0 hc0 hc hc))
    have T2 := bh_fmulU hb0 hc0 hb hc
    have T3 := bh_addHi ptt ptt
    have T4 := bh_fmulU (by positivity) hc0 (bh_fmulU (by positivity) ha0 hK ha) hc
    have T5 := bh_c37 (by positivity) (bh_fmulU (abs_nonneg _) (by positivity) SN rp2)
    have T6 := bh_fmulU hc1 (by positivity) C1 rp2
    have T7 := bh_c23 (bh_fmulU (by positivity) ha0 (bh_fmulU hc1 (by positivity) C1 rp2) ha)
    have L := bh_sumHi_cons T1 (bh_sumHi_cons T2 (bh_sumHi_cons T3 (bh_sumHi_cons T4 (bh_sumHi_cons T5
      (bh_sumHi_cons T6 (bh_sumHi_cons T7 bh_sumHi_nil))))))
    exact (bh_c127 (by positivity) L).of_eq (by ring)

/-- (`N5Far.rhoI_sound`, 64-bit) -/
theorem bh_rhoI (s : Bool) (mt : Int64) {r : I3} {a b c : ℝ} (ha0 : 0 ≤ a) (ha : BH r.p a) (hb0 : 0 ≤ b)
    (hb : BH r.t b) (hc0 : 0 ≤ c) (hc : BH r.f c) :
    BH (rhoI s mt r) (127 / 128 * rhoR s (R mt) a b c) := by
  unfold rhoI
  have hk := bh_kapI true mt
  simp only [ite_true] at hk
  exact bh_rhoS s (mem_sincosIv (mem_pt mt)) hk ha0 ha hb0 hb hc0 hc

/-! ### the two scalar decision tests -/

/-- the `qNormL` comparison `sumHi [lin, nw·ρ, U·D] < lo` gives a strict real inequality -/
theorem sum3_lt {l a b lo : Int64} {x y z : ℝ} (hl : BH l x) (ha : BH a y) (hb : BH b z) (blo : Bd lo)
    (h : sumHi [l, a, b] < lo) : x + y + z < R lo := by
  have := (bh_sumHi_cons hl (bh_sumHi_cons ha (bh_sumHi_cons hb bh_sumHi_nil))).lt h blo
  linarith

/-- the `okV` comparison `nw·D < l` -/
theorem okV_scalar {V : V3I} {w : WA} {D : Int64} (h : okV V w D = true) (bl : Bd (dotW V w.w).lo)
    {ν δ : ℝ} (hν0 : 0 ≤ ν) (hδ0 : 0 ≤ δ) (hν : BH w.nw ν) (hδ : BH D δ) :
    0 < (dotW V w.w).lo.toInt ∧ ν * δ < R (dotW V w.w).lo := by
  simp only [okV, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  rw [lt_iff, zero_toInt] at h0
  exact ⟨h0, (bh_fmulU hν0 hδ0 hν hδ).lt h1 bl⟩

end N5F64
