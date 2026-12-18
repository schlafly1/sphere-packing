/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.TableGeom
import FourSqExact.ShellCheck

/-! # Four squares, exact optimality: verified pure-integer pair-table verifier

Pure-integer scaled interval arithmetic (scale `S = 2^44`, reusing `ShellCheck.Iv`) and streaming
`ByteArray` verifier for the 90×90 pair-table certificate (`n4-exact/table/table_90x90.cert`, 8,100 cells).
Every definition and theorem in this file uses **standard axioms only** (`[propext, Classical.choice, Quot.sound]`):

* `piHalfIv_mem`: `2^44`-scaled enclosure of `π/2` proved via Machin's formula
  `π/4 = 4 arctan(1/5) − arctan(1/239)`.
* `scIv`, `scIv_mem`: unconditional `2^44`-scaled `cos`/`sin` interval evaluation on `ℝ`, using
  `ShellCalculus` degree-12/13 Taylor bounds with one half-angle step and `π/2`-shift reduction.
* `sinRdIv_mem`, `cosRdIv_mem`, `tworLoS_le`: verified enclosures of `sin Rd`, `cos Rd`, and `2 * rOf Rd`.
* `gBranch_taylor2`: exact 2nd-order Taylor lower bound for `u · (Rz(p) Ry(q) Rz(r) v)` with uniform
  Hessian bound `H = 9/8` (`‖u‖₂ ‖v‖₂ ≤ 9/8` for all canonical square normals and boundary points `bptS k s`).
* `checkLeaf`, `walkCell`, `checkTableCert`, `checkTableCert_sound`: streaming `ByteArray` verifier
  proving `checkTableCert s = true → TableSound (tabDataOfCert s)`. -/

namespace FourSqExact.TableCheck

open Real SphereTriangles SquaresN3 FourSquares Matrix Filter Topology Finset
open FourSqExact.ShellCheck

/-! ### Section 1: Verified enclosure of `π / 2` via Machin's formula -/

private lemma arctan_series_bounds {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (m : ℕ) :
    (∑ i ∈ range (2 * m), (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤ arctan c ∧
    arctan c ≤ (∑ i ∈ range (2 * m + 1), (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
  have hs := Real.hasSum_arctan (x := c) (by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1)
  set f : ℕ → ℝ := fun n => c ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) with hf
  have hfa : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [hf]
    have hp : 0 ≤ c ^ (2 * n + 1) := pow_nonneg hc0 _
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have e : c ^ (2 * (n + 1) + 1) = c ^ (2 * n + 1) * c ^ 2 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have := mul_le_mul_of_nonneg_left hc2 hp
    nlinarith
  have hfl : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 (arctan c)) := by
    have e : (fun n => ∑ i ∈ range n, (-1) ^ i * f i) =
        fun n => ∑ i ∈ range n, (-1) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
      funext n; congr 1; funext i; simp only [hf]; ring
    rw [e]; exact hs.tendsto_sum_nat
  have h1 := hfa.alternating_series_le_tendsto hfl m
  have h2 := hfa.tendsto_le_alternating_series hfl m
  have hrew : ∀ n, (∑ i ∈ range n, (-1 : ℝ) ^ i * f i) =
      ∑ i ∈ range n, (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
    intro n; congr 1; funext i; simp only [hf]; ring
  rw [hrew] at h1
  rw [hrew] at h2
  exact ⟨h1, h2⟩

private lemma machin_pi_div_four : π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239) := by
  have h1 : arctan (1 / 5) + arctan (1 / 5) = arctan ((1 / 5 + 1 / 5) / (1 - 1 / 5 * (1 / 5))) :=
    arctan_add (by norm_num)
  have h1' : 2 * arctan (1 / 5) = arctan (5 / 12) := by
    have : (1 / 5 + 1 / 5 : ℝ) / (1 - 1 / 5 * (1 / 5)) = 5 / 12 := by norm_num
    rw [this] at h1; linarith
  have h2 : arctan (5 / 12) + arctan (5 / 12) =
      arctan ((5 / 12 + 5 / 12) / (1 - 5 / 12 * (5 / 12))) :=
    arctan_add (by norm_num)
  have h2' : 4 * arctan (1 / 5) = arctan (120 / 119) := by
    have : (5 / 12 + 5 / 12 : ℝ) / (1 - 5 / 12 * (5 / 12)) = 120 / 119 := by norm_num
    rw [this] at h2; linarith
  have h3 : arctan 1 + arctan (1 / 239) = arctan ((1 + 1 / 239) / (1 - 1 * (1 / 239))) :=
    arctan_add (by norm_num)
  have h3' : π / 4 + arctan (1 / 239) = arctan (120 / 119) := by
    have : (1 + 1 / 239 : ℝ) / (1 - 1 * (1 / 239)) = 120 / 119 := by norm_num
    rw [this, arctan_one] at h3; exact h3
  linarith

def piHalfIv : Iv := (27633741218861, 27633741218862)

lemma piHalfIv_mem : piHalfIv.Mem (π / 2) := by
  obtain ⟨h5lo, h5hi⟩ := arctan_series_bounds (c := 1 / 5) (by norm_num) (by norm_num) 6
  obtain ⟨h239lo, h239hi⟩ := arctan_series_bounds (c := 1 / 239) (by norm_num) (by norm_num) 2
  have hm := machin_pi_div_four
  have h5lo' : (19739555984988075 / 100000000000000000 : ℝ) ≤ arctan (1 / 5) :=
    le_trans (by norm_num [Finset.sum_range_succ]) h5lo
  have h5hi' : arctan (1 / 5) ≤ (19739555984988076 / 100000000000000000 : ℝ) :=
    le_trans h5hi (by norm_num [Finset.sum_range_succ])
  have h239lo' : (418407600207472 / 100000000000000000 : ℝ) ≤ arctan (1 / 239) :=
    le_trans (by norm_num [Finset.sum_range_succ]) h239lo
  have h239hi' : arctan (1 / 239) ≤ (418407600207473 / 100000000000000000 : ℝ) :=
    le_trans h239hi (by norm_num [Finset.sum_range_succ])
  simp only [Iv.Mem, piHalfIv, S_real_eq]
  rw [show π / 2 * 17592186044416 = 2 * (π / 4) * 17592186044416 by ring, hm]
  push_cast
  have hexp : 2 * (4 * arctan (1 / 5) - arctan (1 / 239)) * 17592186044416 =
      140737488355328 * arctan (1 / 5) - 35184372088832 * arctan (1 / 239) := by ring
  rw [hexp]
  have a1 : (140737488355328 : ℝ) * (19739555984988075 / 100000000000000000) ≤
      140737488355328 * arctan (1 / 5) := mul_le_mul_of_nonneg_left h5lo' (by norm_num)
  have a2 : 140737488355328 * arctan (1 / 5) ≤
      (140737488355328 : ℝ) * (19739555984988076 / 100000000000000000) :=
    mul_le_mul_of_nonneg_left h5hi' (by norm_num)
  have b1 : (35184372088832 : ℝ) * (418407600207472 / 100000000000000000) ≤
      35184372088832 * arctan (1 / 239) := mul_le_mul_of_nonneg_left h239lo' (by norm_num)
  have b2 : 35184372088832 * arctan (1 / 239) ≤
      (35184372088832 : ℝ) * (418407600207473 / 100000000000000000) :=
    mul_le_mul_of_nonneg_left h239hi' (by norm_num)
  constructor
  · have hnum : (27633741218861 : ℝ) ≤
        140737488355328 * (19739555984988075 / 100000000000000000) -
        35184372088832 * (418407600207473 / 100000000000000000) := by norm_num
    linarith only [a1, b2, hnum]
  · have hnum : (140737488355328 : ℝ) * (19739555984988076 / 100000000000000000) -
        35184372088832 * (418407600207472 / 100000000000000000) ≤ 27633741218862 := by norm_num
    linarith only [a2, b1, hnum]

/-! ### Section 2: Unconditional `2^44`-scaled `cos` / `sin` interval arithmetic -/

@[inline] def iabsHi (a : Iv) : ℤ := max (-a.1) a.2

lemma iabsHi_mem {a : Iv} {x : ℝ} (ha : a.Mem x) : |x| * S_real ≤ (iabsHi a : ℝ) := by
  have hS := S_real_pos
  have h1 : (-a.1 : ℝ) ≤ (iabsHi a : ℝ) := by exact_mod_cast le_max_left (-a.1) a.2
  have h2 : (a.2 : ℝ) ≤ (iabsHi a : ℝ) := by exact_mod_cast le_max_right (-a.1) a.2
  have hxs : |x| * S_real = |x * S_real| := by rw [abs_mul, abs_of_pos hS]
  rw [hxs, abs_le]
  constructor <;> linarith [ha.1, ha.2]

/-- Degree-12/13 Taylor enclosure of `(cos x, sin x)` for `0 ≤ x` (`0 ≤ t.1`). -/
def scNonnegIv (t : Iv) : Iv × Iv :=
  let t2 := isqr t
  let t3 := imul t2 t
  let t4 := isqr t2
  let t5 := imul t4 t
  let t6 := imul t4 t2
  let t7 := imul t6 t
  let t8 := isqr t4
  let t9 := imul t8 t
  let t10 := imul t8 t2
  let t11 := imul t10 t
  let t12 := imul t8 t4
  let t13 := imul t12 t
  let one : Iv := (S_int, S_int)
  let p10 := isub (iadd (isub (iadd (isub one (idivNat t2 2)) (idivNat t4 24))
    (idivNat t6 720)) (idivNat t8 40320)) (idivNat t10 3628800)
  let rem12 := (idivNat t12 479001600).2
  let q11 := isub (iadd (isub (iadd (isub t (idivNat t3 6)) (idivNat t5 120))
    (idivNat t7 5040)) (idivNat t9 362880)) (idivNat t11 39916800)
  let rem13 := (idivNat t13 6227020800).2
  ((p10.1, p10.2 + rem12), (q11.1, q11.2 + rem13))

lemma scNonnegIv_mem {t : Iv} {x : ℝ} (ht : t.Mem x) (hnn : 0 ≤ t.1) :
    (scNonnegIv t).1.Mem (cos x) ∧ (scNonnegIv t).2.Mem (sin x) := by
  have hS := S_real_pos
  have hx : 0 ≤ x := by
    have h1 : (0 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hnn
    have h2 : (0 : ℝ) ≤ x * S_real := h1.trans ht.1
    nlinarith
  have ht2 : (isqr t).Mem (x ^ 2) := isqr_mem ht
  have ht3 : (imul (isqr t) t).Mem (x ^ 3) := by
    simpa [pow_succ] using imul_mem ht2 ht
  have ht4 : (isqr (isqr t)).Mem (x ^ 4) := by
    have h := isqr_mem ht2; rwa [show (x ^ 2) ^ 2 = x ^ 4 by ring] at h
  have ht5 : (imul (isqr (isqr t)) t).Mem (x ^ 5) := by
    simpa [pow_succ] using imul_mem ht4 ht
  have ht6 : (imul (isqr (isqr t)) (isqr t)).Mem (x ^ 6) := by
    have h := imul_mem ht4 ht2; rwa [show x ^ 4 * x ^ 2 = x ^ 6 by ring] at h
  have ht7 : (imul (imul (isqr (isqr t)) (isqr t)) t).Mem (x ^ 7) := by
    simpa [pow_succ] using imul_mem ht6 ht
  have ht8 : (isqr (isqr (isqr t))).Mem (x ^ 8) := by
    have h := isqr_mem ht4; rwa [show (x ^ 4) ^ 2 = x ^ 8 by ring] at h
  have ht9 : (imul (isqr (isqr (isqr t))) t).Mem (x ^ 9) := by
    simpa [pow_succ] using imul_mem ht8 ht
  have ht10 : (imul (isqr (isqr (isqr t))) (isqr t)).Mem (x ^ 10) := by
    have h := imul_mem ht8 ht2; rwa [show x ^ 8 * x ^ 2 = x ^ 10 by ring] at h
  have ht11 : (imul (imul (isqr (isqr (isqr t))) (isqr t)) t).Mem (x ^ 11) := by
    simpa [pow_succ] using imul_mem ht10 ht
  have ht12 : (imul (isqr (isqr (isqr t))) (isqr (isqr t))).Mem (x ^ 12) := by
    have h := imul_mem ht8 ht4; rwa [show x ^ 8 * x ^ 4 = x ^ 12 by ring] at h
  have ht13 : (imul (imul (isqr (isqr (isqr t))) (isqr (isqr t))) t).Mem (x ^ 13) := by
    simpa [pow_succ] using imul_mem ht12 ht
  have hone : Iv.Mem (S_int, S_int) 1 := by simp [Iv.Mem]
  have hp10 := isub_mem (iadd_mem (isub_mem (iadd_mem (isub_mem hone
    (idivNat_mem ht2 (d := 2) (by omega))) (idivNat_mem ht4 (d := 24) (by omega)))
    (idivNat_mem ht6 (d := 720) (by omega))) (idivNat_mem ht8 (d := 40320) (by omega)))
    (idivNat_mem ht10 (d := 3628800) (by omega))
  have hr12 := idivNat_mem ht12 (d := 479001600) (by omega)
  have hq11 := isub_mem (iadd_mem (isub_mem (iadd_mem (isub_mem ht
    (idivNat_mem ht3 (d := 6) (by omega))) (idivNat_mem ht5 (d := 120) (by omega)))
    (idivNat_mem ht7 (d := 5040) (by omega))) (idivNat_mem ht9 (d := 362880) (by omega)))
    (idivNat_mem ht11 (d := 39916800) (by omega))
  have hr13 := idivNat_mem ht13 (d := 6227020800) (by omega)
  have hc_lo := taylor10_le_cos hx
  have hc_hi := cos_le_taylor12 hx
  have hs_lo := taylor11_le_sin hx
  have hs_hi := sin_le_taylor13 hx
  simp only [scNonnegIv, Iv.Mem, Int.cast_add]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := hp10.1; push_cast at h1; nlinarith
  · have h2 := hp10.2; have h3 := hr12.2; push_cast at h2 h3; nlinarith
  · have h1 := hq11.1; push_cast at h1; nlinarith
  · have h2 := hq11.2; have h3 := hr13.2; push_cast at h2 h3; nlinarith

/-- Parity-extended `(cos x, sin x)` enclosure for any `t : Iv`. -/
def scAbsIv (t : Iv) : Iv × Iv :=
  if 0 ≤ t.1 then scNonnegIv t
  else if t.2 ≤ 0 then
    let r := scNonnegIv (ineg t)
    (r.1, ineg r.2)
  else
    let u : Iv := (0, max (-t.1) t.2)
    let r := scNonnegIv u
    let ms := iabsHi r.2
    (r.1, (-ms, ms))

lemma scAbsIv_mem {t : Iv} {x : ℝ} (ht : t.Mem x) :
    (scAbsIv t).1.Mem (cos x) ∧ (scAbsIv t).2.Mem (sin x) := by
  unfold scAbsIv
  split_ifs with h1 h2
  · exact scNonnegIv_mem ht h1
  · have hnt : (ineg t).Mem (-x) := ineg_mem ht
    have hnn : 0 ≤ (ineg t).1 := by simp only [ineg]; omega
    obtain ⟨hc, hs⟩ := scNonnegIv_mem hnt hnn
    rw [cos_neg] at hc
    have hs' := ineg_mem hs
    rw [sin_neg, neg_neg] at hs'
    exact ⟨hc, hs'⟩
  · have hu : Iv.Mem (0, max (-t.1) t.2) |x| :=
      ⟨by simpa using mul_nonneg (abs_nonneg x) S_real_pos.le, iabsHi_mem ht⟩
    obtain ⟨hc, hs⟩ := scNonnegIv_mem hu (le_refl 0)
    rw [cos_abs] at hc
    refine ⟨hc, ?_⟩
    have hS := S_real_pos
    have hms := iabsHi_mem hs
    have habs : |sin x| = |sin (|x|)| := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, sin_neg, abs_neg]
    rw [← habs] at hms
    have hxs : |sin x * S_real| ≤ (iabsHi (scNonnegIv (0, max (-t.1) t.2)).2 : ℝ) := by
      rwa [abs_mul, abs_of_pos hS]
    rw [abs_le] at hxs
    simp only [Iv.Mem, Int.cast_neg]
    exact hxs

/-- One double-angle reduction step `(cos x, sin x)` from `(cos(x/2), sin(x/2))`. -/
def scHalfIv (t : Iv) : Iv × Iv :=
  let h : Iv := (fdiv t.1 2, cdiv t.2 2)
  let cs := scAbsIv h
  let c2 := isqr cs.1
  let sc := imul cs.2 cs.1
  ((2 * c2.1 - S_int, 2 * c2.2 - S_int), (2 * sc.1, 2 * sc.2))

lemma scHalfIv_mem {t : Iv} {x : ℝ} (ht : t.Mem x) :
    (scHalfIv t).1.Mem (cos x) ∧ (scHalfIv t).2.Mem (sin x) := by
  have hh : Iv.Mem (fdiv t.1 2, cdiv t.2 2) (x / 2) := by
    simpa [idivNat] using idivNat_mem ht (d := 2) (by omega)
  obtain ⟨hc, hs⟩ := scAbsIv_mem hh
  have hc2 := isqr_mem hc
  have hsc := imul_mem hs hc
  have hcos : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
    have := cos_two_mul (x / 2); rwa [show 2 * (x / 2) = x by ring] at this
  have hsin : sin x = 2 * (sin (x / 2) * cos (x / 2)) := by
    have := sin_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at this; linarith
  simp only [scHalfIv, Iv.Mem, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hcos]; have := hc2.1; unfold S_real at *; linarith
  · rw [hcos]; have := hc2.2; unfold S_real at *; linarith
  · rw [hsin]; have := hsc.1; linarith
  · rw [hsin]; have := hsc.2; linarith

/-- Full `(cos x, sin x)` enclosure with `π / 2` shift reduction. -/
def scIv (t : Iv) : Iv × Iv :=
  if S_int < t.1 then
    let u := isub t piHalfIv
    let cs := scHalfIv u
    (ineg cs.2, cs.1)
  else if t.2 < -S_int then
    let u := iadd t piHalfIv
    let cs := scHalfIv u
    (cs.2, ineg cs.1)
  else
    scHalfIv t

lemma scIv_mem {t : Iv} {x : ℝ} (ht : t.Mem x) :
    (scIv t).1.Mem (cos x) ∧ (scIv t).2.Mem (sin x) := by
  unfold scIv
  split_ifs with h1 h2
  · have hu := isub_mem ht piHalfIv_mem
    obtain ⟨hc, hs⟩ := scHalfIv_mem hu
    have hcos : cos x = -sin (x - π / 2) := by rw [sin_sub_pi_div_two, neg_neg]
    have hsin : sin x = cos (x - π / 2) := by rw [cos_sub_pi_div_two]
    rw [hcos, hsin]
    exact ⟨ineg_mem hs, hc⟩
  · have hu := iadd_mem ht piHalfIv_mem
    obtain ⟨hc, hs⟩ := scHalfIv_mem hu
    have hcos : cos x = sin (x + π / 2) := by rw [sin_add_pi_div_two]
    have hsin : sin x = -cos (x + π / 2) := by rw [cos_add_pi_div_two, neg_neg]
    rw [hcos, hsin]
    exact ⟨hs, ineg_mem hc⟩
  · exact scHalfIv_mem ht

/-! ### Section 3: Enclosures of `sin Rd`, `cos Rd`, and `2 * rOf Rd` -/

def rdIv : Iv := (fdiv 4789308093465276 256, cdiv 4789308093465276 256)

lemma rdIv_mem : rdIv.Mem Rd := by
  have h1 := fdiv_mul_le 4789308093465276 (d := 256) (by omega)
  have h2 := le_cdiv_mul 4789308093465276 (d := 256) (by omega)
  simp only [Iv.Mem, rdIv, Rd, S_real_eq]
  push_cast at h1 h2
  constructor <;> linarith

def cosRdIv : Iv := (8547485031348, 8547485031368)
def sinRdIv : Iv := (15376134412124, 15376134412150)

lemma cosRdIv_eq : (scIv rdIv).1 = cosRdIv := by decide
lemma sinRdIv_eq : (scIv rdIv).2 = sinRdIv := by decide

lemma cosRdIv_mem : cosRdIv.Mem (cos Rd) := cosRdIv_eq ▸ (scIv_mem rdIv_mem).1
lemma sinRdIv_mem : sinRdIv.Mem (sin Rd) := sinRdIv_eq ▸ (scIv_mem rdIv_mem).2

/-- Verified `2^44`-scaled lower bound on `2 * rOf Rd`. -/
def tworLoS : ℤ := 31826266304790

lemma tworLoS_le : (tworLoS : ℝ) / S_real ≤ 2 * rOf Rd := by
  have hS := S_real_pos
  have hcRd := cosRdIv_mem; unfold cosRdIv at hcRd
  have hsRd := sinRdIv_mem; unfold sinRdIv at hsRd
  simp only [Iv.Mem, S_real_eq] at hcRd hsRd
  push_cast at hcRd hsRd
  have hcos_pos : (0 : ℝ) < cos Rd := by linarith
  have htan : tan Rd = sin Rd / cos Rd := tan_eq_sin_div_cos Rd
  have hcos2r : cos (2 * rOf Rd) = (2 * cos Rd ^ 2 - sin Rd ^ 2) / (2 * cos Rd ^ 2 + sin Rd ^ 2) := by
    rw [cos2r_eq, htan, div_pow]
    have hne : cos Rd ^ 2 ≠ 0 := by positivity
    have hd : 0 < 2 * cos Rd ^ 2 + sin Rd ^ 2 := by positivity
    field_simp
  have hc_hi : cos Rd ≤ 8547485031368 / 17592186044416 := by linarith [hcRd.2]
  have hs_lo : 15376134412124 / 17592186044416 ≤ sin Rd := by linarith [hsRd.1]
  have hc2 : cos Rd ^ 2 ≤ (8547485031368 / 17592186044416 : ℝ) ^ 2 := by nlinarith
  have hs2 : (15376134412124 / 17592186044416 : ℝ) ^ 2 ≤ sin Rd ^ 2 := by nlinarith
  have hcos2r_lt : cos (2 * rOf Rd) < (-4152951760000 / 17592186044416 : ℝ) := by
    rw [hcos2r, div_lt_iff₀ (by positivity)]
    have hc3 := mul_le_mul_of_nonneg_left hc2 (by norm_num : (0 : ℝ) ≤ 2 + 2 * (4152951760000 / 17592186044416))
    have hs3 := mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 1 - 4152951760000 / 17592186044416)
    have hnum : (2 + 2 * (4152951760000 / 17592186044416 : ℝ)) *
        (8547485031368 / 17592186044416 : ℝ) ^ 2 <
        (1 - 4152951760000 / 17592186044416) *
        (15376134412124 / 17592186044416 : ℝ) ^ 2 := by norm_num
    linarith only [hc3, hs3, hnum]
  have htl_mem : Iv.Mem (tworLoS, tworLoS) ((tworLoS : ℝ) / S_real) := by
    simp only [Iv.Mem]; rw [div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩
  have hcos_tl := (scIv_mem htl_mem).1
  have hval : (-4152951760000 : ℤ) < (scIv (tworLoS, tworLoS)).1.1 := by decide
  have hvalR : (-4152951760000 : ℝ) < ((scIv (tworLoS, tworLoS)).1.1 : ℝ) := by exact_mod_cast hval
  have hcos_tl_gt : (-4152951760000 / 17592186044416 : ℝ) < cos ((tworLoS : ℝ) / S_real) := by
    simp only [Iv.Mem, S_real_eq] at hcos_tl ⊢
    linarith [hcos_tl.1]
  have hlt_cos : cos (2 * rOf Rd) < cos ((tworLoS : ℝ) / S_real) := hcos2r_lt.trans hcos_tl_gt
  by_contra h
  have hlt : 2 * rOf Rd < (tworLoS : ℝ) / S_real := lt_of_not_ge h
  have := cos_lt_cos_of_nonneg_of_le_pi (by have := rOf_nonneg Rd_pos Rd_lt_half_pi; linarith)
    (by
      have hp := piHalfIv_mem; simp only [Iv.Mem, piHalfIv, S_real_eq] at hp
      push_cast at hp
      unfold tworLoS S_real S_int; norm_num; linarith) hlt
  linarith

/-! ### Section 4: 2nd-order Taylor bound for `gBranch` -/

/-- Derivative matrices of `mRz` and `mRy`. -/
noncomputable def mRz' (θ : ℝ) : M3 :=
  !![-sin θ, -cos θ, 0; cos θ, -sin θ, 0; 0, 0, 0]

noncomputable def mRz'' (θ : ℝ) : M3 :=
  !![-cos θ, sin θ, 0; -sin θ, -cos θ, 0; 0, 0, 0]

noncomputable def mRy' (θ : ℝ) : M3 :=
  !![-sin θ, 0, cos θ; 0, 0, 0; -cos θ, 0, -sin θ]

noncomputable def mRy'' (θ : ℝ) : M3 :=
  !![-cos θ, 0, -sin θ; 0, 0, 0; sin θ, 0, -cos θ]

private lemma dot_mRz_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRz θ).mulVec x) ((mRz θ).mulVec x) = dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith

private lemma dot_mRz'_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRz' θ).mulVec x) ((mRz' θ).mulVec x) ≤ dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRz', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 2)]

private lemma dot_mRz''_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRz'' θ).mulVec x) ((mRz'' θ).mulVec x) ≤ dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRz'', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 2)]

private lemma dot_mRy_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRy θ).mulVec x) ((mRy θ).mulVec x) = dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRy, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith

private lemma dot_mRy'_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRy' θ).mulVec x) ((mRy' θ).mulVec x) ≤ dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRy', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 1)]

private lemma dot_mRy''_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRy'' θ).mulVec x) ((mRy'' θ).mulVec x) ≤ dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRy'', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 1)]

private lemma dot_mRzT_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRz θ)ᵀ.mulVec x) ((mRz θ)ᵀ.mulVec x) = dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRz, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
  nlinarith

private lemma dot_mRz'T_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRz' θ)ᵀ.mulVec x) ((mRz' θ)ᵀ.mulVec x) ≤ dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRz', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 2)]

private lemma dot_mRz''T_mulVec (θ : ℝ) (x : Vec3) :
    dot ((mRz'' θ)ᵀ.mulVec x) ((mRz'' θ)ᵀ.mulVec x) ≤ dot x x := by
  have hcs := sin_sq_add_cos_sq θ
  simp [dot, mRz'', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 2)]

private lemma abs_dot_le_of_sq {a b : Vec3} {H : ℝ} (hH : 0 ≤ H)
    (h : dot a a * dot b b ≤ H ^ 2) : |dot a b| ≤ H := by
  have hcs : (dot a b) ^ 2 ≤ dot a a * dot b b := by
    unfold dot
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
               sq_nonneg (a 1 * b 2 - a 2 * b 1)]
  have hsq : (dot a b) ^ 2 ≤ H ^ 2 := hcs.trans h
  nlinarith [abs_nonneg (dot a b), sq_abs (dot a b)]

private lemma dot_mulVec_transpose (A : M3) (u w : Vec3) :
    dot u (A.mulVec w) = dot (Aᵀ.mulVec u) w := by
  simp only [dot, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]; ring

/-- One linear branch of `insideAt`: `u · (Rz(p) Ry(q) Rz(r) v)`. -/
noncomputable def gBranch (u v : Vec3) (p q r : ℝ) : ℝ :=
  dot ((mRz p)ᵀ.mulVec u) ((mRy q).mulVec ((mRz r).mulVec v))

lemma gBranch_eq_mulVec (u v : Vec3) (p q r : ℝ) :
    gBranch u v p q r = dot u ((mRz p * mRy q * mRz r).mulVec v) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_mulVec_transpose]
  rfl

noncomputable def gGradP (u v : Vec3) (p q r : ℝ) : ℝ :=
  dot ((mRz' p)ᵀ.mulVec u) ((mRy q).mulVec ((mRz r).mulVec v))

noncomputable def gGradQ (u v : Vec3) (p q r : ℝ) : ℝ :=
  dot ((mRz p)ᵀ.mulVec u) ((mRy' q).mulVec ((mRz r).mulVec v))

noncomputable def gGradR (u v : Vec3) (p q r : ℝ) : ℝ :=
  dot ((mRz p)ᵀ.mulVec u) ((mRy q).mulVec ((mRz' r).mulVec v))

private lemma nonneg_of_deriv_nonneg' {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; exact hnn x (le_of_lt (by simpa using hx)))
  have hle := hmono ((by simp : (0 : ℝ) ∈ Set.Ici 0)) ht ht
  linarith [hf0]

private lemma hasDerivAt_lin_cos (a b t : ℝ) :
    HasDerivAt (fun s => cos (a + s * b)) (-sin (a + t * b) * b) t := by
  have h1 : HasDerivAt (fun s => a + s * b) b t := by
    have := (hasDerivAt_id' t).mul_const b
    simpa using (hasDerivAt_const t a).fun_add this
  exact (hasDerivAt_cos (a + t * b)).comp t h1

private lemma hasDerivAt_lin_sin (a b t : ℝ) :
    HasDerivAt (fun s => sin (a + s * b)) (cos (a + t * b) * b) t := by
  have h1 : HasDerivAt (fun s => a + s * b) b t := by
    have := (hasDerivAt_id' t).mul_const b
    simpa using (hasDerivAt_const t a).fun_add this
  exact (hasDerivAt_sin (a + t * b)).comp t h1

private lemma hasDerivAt_dot3 {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (f' i) t)
    (hg : ∀ i : Fin 3, HasDerivAt (fun s => g s i) (g' i) t) :
    HasDerivAt (fun s => dot (f s) (g s)) (dot f' (g t) + dot (f t) g') t := by
  have h0 := (hf 0).fun_mul (hg 0)
  have h1 := (hf 1).fun_mul (hg 1)
  have h2 := (hf 2).fun_mul (hg 2)
  have hsum := (h0.fun_add h1).fun_add h2
  have heq : (f' 0 * g t 0 + f t 0 * g' 0 + (f' 1 * g t 1 + f t 1 * g' 1) +
      (f' 2 * g t 2 + f t 2 * g' 2)) = dot f' (g t) + dot (f t) g' := by unfold dot; ring
  rw [heq] at hsum
  exact hsum

private lemma hasDerivAt_mRzT (u : Vec3) (p0 dp t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => ((mRz (p0 + s * dp))ᵀ.mulVec u) i)
      (dp * ((mRz' (p0 + t * dp))ᵀ.mulVec u) i) t := by
  fin_cases i
  · simp [mRz, mRz', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
    have h := ((hasDerivAt_lin_cos p0 dp t).mul_const (u 0)).fun_add
      ((hasDerivAt_lin_sin p0 dp t).mul_const (u 1))
    convert h using 1; ring
  · simp [mRz, mRz', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
    have h := (((hasDerivAt_lin_sin p0 dp t).fun_neg).mul_const (u 0)).fun_add
      ((hasDerivAt_lin_cos p0 dp t).mul_const (u 1))
    convert h using 1 <;> first | (funext s; ring) | ring
  · simp [mRz, mRz', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
    exact hasDerivAt_const t (u 2)

private lemma hasDerivAt_mRz'T (u : Vec3) (p0 dp t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => ((mRz' (p0 + s * dp))ᵀ.mulVec u) i)
      (dp * ((mRz'' (p0 + t * dp))ᵀ.mulVec u) i) t := by
  fin_cases i
  · simp [mRz', mRz'', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
    have h := (((hasDerivAt_lin_sin p0 dp t).fun_neg).mul_const (u 0)).fun_add
      ((hasDerivAt_lin_cos p0 dp t).mul_const (u 1))
    convert h using 1 <;> first | (funext s; ring) | ring
  · simp [mRz', mRz'', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
    have h := (((hasDerivAt_lin_cos p0 dp t).fun_neg).mul_const (u 0)).fun_add
      (((hasDerivAt_lin_sin p0 dp t).fun_neg).mul_const (u 1))
    convert h using 1 <;> first | (funext s; ring) | ring
  · simp [mRz', mRz'', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
    exact hasDerivAt_const t 0

private lemma hasDerivAt_mRz (v : Vec3) (r0 dr t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => ((mRz (r0 + s * dr)).mulVec v) i)
      (dr * ((mRz' (r0 + t * dr)).mulVec v) i) t := by
  fin_cases i
  · simp [mRz, mRz', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := ((hasDerivAt_lin_cos r0 dr t).mul_const (v 0)).fun_add
      (((hasDerivAt_lin_sin r0 dr t).fun_neg).mul_const (v 1))
    convert h using 1 <;> first | (funext s; ring) | ring
  · simp [mRz, mRz', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := ((hasDerivAt_lin_sin r0 dr t).mul_const (v 0)).fun_add
      ((hasDerivAt_lin_cos r0 dr t).mul_const (v 1))
    convert h using 1; ring
  · simp [mRz, mRz', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact hasDerivAt_const t (v 2)

private lemma hasDerivAt_mRz' (v : Vec3) (r0 dr t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => ((mRz' (r0 + s * dr)).mulVec v) i)
      (dr * ((mRz'' (r0 + t * dr)).mulVec v) i) t := by
  fin_cases i
  · simp [mRz', mRz'', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := (((hasDerivAt_lin_sin r0 dr t).fun_neg).mul_const (v 0)).fun_add
      (((hasDerivAt_lin_cos r0 dr t).fun_neg).mul_const (v 1))
    convert h using 1 <;> first | (funext s; ring) | ring
  · simp [mRz', mRz'', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := ((hasDerivAt_lin_cos r0 dr t).mul_const (v 0)).fun_add
      (((hasDerivAt_lin_sin r0 dr t).fun_neg).mul_const (v 1))
    convert h using 1 <;> first | (funext s; ring) | ring
  · simp [mRz', mRz'', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact hasDerivAt_const t 0

private lemma hasDerivAt_mRy_vec {f : ℝ → Vec3} {f' : Vec3} {q0 dq t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (f' i) t) (i : Fin 3) :
    HasDerivAt (fun s => ((mRy (q0 + s * dq)).mulVec (f s)) i)
      (dq * ((mRy' (q0 + t * dq)).mulVec (f t)) i + ((mRy (q0 + t * dq)).mulVec f') i) t := by
  fin_cases i
  · simp [mRy, mRy', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := ((hasDerivAt_lin_cos q0 dq t).fun_mul (hf 0)).fun_add
      ((hasDerivAt_lin_sin q0 dq t).fun_mul (hf 2))
    convert h using 1; ring
  · simp [mRy, mRy', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact hf 1
  · simp [mRy, mRy', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := (((hasDerivAt_lin_sin q0 dq t).fun_neg).fun_mul (hf 0)).fun_add
      ((hasDerivAt_lin_cos q0 dq t).fun_mul (hf 2))
    convert h using 1 <;> first | (funext s; ring) | ring

private lemma hasDerivAt_mRy'_vec {f : ℝ → Vec3} {f' : Vec3} {q0 dq t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (f' i) t) (i : Fin 3) :
    HasDerivAt (fun s => ((mRy' (q0 + s * dq)).mulVec (f s)) i)
      (dq * ((mRy'' (q0 + t * dq)).mulVec (f t)) i + ((mRy' (q0 + t * dq)).mulVec f') i) t := by
  fin_cases i
  · simp [mRy', mRy'', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := (((hasDerivAt_lin_sin q0 dq t).fun_neg).fun_mul (hf 0)).fun_add
      ((hasDerivAt_lin_cos q0 dq t).fun_mul (hf 2))
    convert h using 1 <;> first | (funext s; ring) | ring
  · simp [mRy', mRy'', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact hasDerivAt_const t 0
  · simp [mRy', mRy'', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := (((hasDerivAt_lin_cos q0 dq t).fun_neg).fun_mul (hf 0)).fun_add
      (((hasDerivAt_lin_sin q0 dq t).fun_neg).fun_mul (hf 2))
    convert h using 1 <;> first | (funext s; ring) | ring

/-- **Exact 2nd-order Taylor lower bound for `gBranch`.** -/
theorem gBranch_taylor2 {u v : Vec3} {H : ℝ} (hH : 0 ≤ H) (huv : dot u u * dot v v ≤ H ^ 2)
    (p0 q0 r0 dp dq dr : ℝ) :
    gBranch u v p0 q0 r0 +
      (gGradP u v p0 q0 r0 * dp + gGradQ u v p0 q0 r0 * dq + gGradR u v p0 q0 r0 * dr) -
      (1 / 2) * H * (|dp| + |dq| + |dr|) ^ 2 ≤
    gBranch u v (p0 + dp) (q0 + dq) (r0 + dr) := by
  set p : ℝ → ℝ := fun s => p0 + s * dp
  set q : ℝ → ℝ := fun s => q0 + s * dq
  set r : ℝ → ℝ := fun s => r0 + s * dr
  set φ : ℝ → ℝ := fun s => gBranch u v (p s) (q s) (r s)
  set φ' : ℝ → ℝ := fun s =>
    dp * gGradP u v (p s) (q s) (r s) +
    dq * gGradQ u v (p s) (q s) (r s) +
    dr * gGradR u v (p s) (q s) (r s)
  set φ'' : ℝ → ℝ := fun s =>
    dp * dp * dot ((mRz'' (p s))ᵀ.mulVec u) ((mRy (q s)).mulVec ((mRz (r s)).mulVec v)) +
    2 * dp * dq * dot ((mRz' (p s))ᵀ.mulVec u) ((mRy' (q s)).mulVec ((mRz (r s)).mulVec v)) +
    2 * dp * dr * dot ((mRz' (p s))ᵀ.mulVec u) ((mRy (q s)).mulVec ((mRz' (r s)).mulVec v)) +
    dq * dq * dot ((mRz (p s))ᵀ.mulVec u) ((mRy'' (q s)).mulVec ((mRz (r s)).mulVec v)) +
    2 * dq * dr * dot ((mRz (p s))ᵀ.mulVec u) ((mRy' (q s)).mulVec ((mRz' (r s)).mulVec v)) +
    dr * dr * dot ((mRz (p s))ᵀ.mulVec u) ((mRy (q s)).mulVec ((mRz'' (r s)).mulVec v))
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 := hasDerivAt_dot3
      (f := fun s => (mRz (p s))ᵀ.mulVec u)
      (g := fun s => (mRy (q s)).mulVec ((mRz (r s)).mulVec v))
      (f' := fun i => dp * ((mRz' (p t))ᵀ.mulVec u) i)
      (g' := fun i => dq * ((mRy' (q t)).mulVec ((mRz (r t)).mulVec v)) i +
        ((mRy (q t)).mulVec (fun j => dr * ((mRz' (r t)).mulVec v) j)) i)
      (hasDerivAt_mRzT u p0 dp t)
      (hasDerivAt_mRy_vec (f := fun s => (mRz (r s)).mulVec v) (q0 := q0) (dq := dq)
        (f' := fun j => dr * ((mRz' (r t)).mulVec v) j) (hasDerivAt_mRz v r0 dr t))
    have dsmulL : ∀ (c : ℝ) (a b : Vec3), dot (fun i => c * a i) b = c * dot a b := by
      intro c a b; unfold dot; ring
    have daddR : ∀ (a b c : Vec3), dot a (fun i => b i + c i) = dot a b + dot a c := by
      intro a b c; unfold dot; ring
    have dsmulR : ∀ (c : ℝ) (a b : Vec3), dot a (fun i => c * b i) = c * dot a b := by
      intro c a b; unfold dot; ring
    have mvsmul : ∀ (A : M3) (c : ℝ) (x : Vec3), A.mulVec (fun j => c * x j) = fun i => c * (A.mulVec x) i := by
      intro A c x; funext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have heq : (dot (fun i => dp * ((mRz' (p t))ᵀ.mulVec u) i) ((mRy (q t)).mulVec ((mRz (r t)).mulVec v)) +
        dot ((mRz (p t))ᵀ.mulVec u) (fun i => dq * ((mRy' (q t)).mulVec ((mRz (r t)).mulVec v)) i +
          ((mRy (q t)).mulVec (fun j => dr * ((mRz' (r t)).mulVec v) j)) i)) = φ' t := by
      simp only [dsmulL, daddR, mvsmul, dsmulR, φ', gGradP, gGradQ, gGradR]; ring
    rw [heq] at h1; exact h1
  have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hP := hasDerivAt_dot3
      (f := fun s => (mRz' (p s))ᵀ.mulVec u)
      (g := fun s => (mRy (q s)).mulVec ((mRz (r s)).mulVec v))
      (f' := fun i => dp * ((mRz'' (p t))ᵀ.mulVec u) i)
      (g' := fun i => dq * ((mRy' (q t)).mulVec ((mRz (r t)).mulVec v)) i +
        ((mRy (q t)).mulVec (fun j => dr * ((mRz' (r t)).mulVec v) j)) i)
      (hasDerivAt_mRz'T u p0 dp t)
      (hasDerivAt_mRy_vec (f := fun s => (mRz (r s)).mulVec v) (q0 := q0) (dq := dq)
        (f' := fun j => dr * ((mRz' (r t)).mulVec v) j) (hasDerivAt_mRz v r0 dr t))
    have hQ := hasDerivAt_dot3
      (f := fun s => (mRz (p s))ᵀ.mulVec u)
      (g := fun s => (mRy' (q s)).mulVec ((mRz (r s)).mulVec v))
      (f' := fun i => dp * ((mRz' (p t))ᵀ.mulVec u) i)
      (g' := fun i => dq * ((mRy'' (q t)).mulVec ((mRz (r t)).mulVec v)) i +
        ((mRy' (q t)).mulVec (fun j => dr * ((mRz' (r t)).mulVec v) j)) i)
      (hasDerivAt_mRzT u p0 dp t)
      (hasDerivAt_mRy'_vec (f := fun s => (mRz (r s)).mulVec v) (q0 := q0) (dq := dq)
        (f' := fun j => dr * ((mRz' (r t)).mulVec v) j) (hasDerivAt_mRz v r0 dr t))
    have hR := hasDerivAt_dot3
      (f := fun s => (mRz (p s))ᵀ.mulVec u)
      (g := fun s => (mRy (q s)).mulVec ((mRz' (r s)).mulVec v))
      (f' := fun i => dp * ((mRz' (p t))ᵀ.mulVec u) i)
      (g' := fun i => dq * ((mRy' (q t)).mulVec ((mRz' (r t)).mulVec v)) i +
        ((mRy (q t)).mulVec (fun j => dr * ((mRz'' (r t)).mulVec v) j)) i)
      (hasDerivAt_mRzT u p0 dp t)
      (hasDerivAt_mRy_vec (f := fun s => (mRz' (r s)).mulVec v) (q0 := q0) (dq := dq)
        (f' := fun j => dr * ((mRz'' (r t)).mulVec v) j) (hasDerivAt_mRz' v r0 dr t))
    have hsum := ((hP.const_mul dp).fun_add (hQ.const_mul dq)).fun_add (hR.const_mul dr)
    have dsmulL : ∀ (c : ℝ) (a b : Vec3), dot (fun i => c * a i) b = c * dot a b := by
      intro c a b; unfold dot; ring
    have daddR : ∀ (a b c : Vec3), dot a (fun i => b i + c i) = dot a b + dot a c := by
      intro a b c; unfold dot; ring
    have dsmulR : ∀ (c : ℝ) (a b : Vec3), dot a (fun i => c * b i) = c * dot a b := by
      intro c a b; unfold dot; ring
    have mvsmul : ∀ (A : M3) (c : ℝ) (x : Vec3), A.mulVec (fun j => c * x j) = fun i => c * (A.mulVec x) i := by
      intro A c x; funext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have heq : dp * (dot (fun i => dp * ((mRz'' (p t))ᵀ.mulVec u) i) ((mRy (q t)).mulVec ((mRz (r t)).mulVec v)) +
        dot ((mRz' (p t))ᵀ.mulVec u) (fun i => dq * ((mRy' (q t)).mulVec ((mRz (r t)).mulVec v)) i +
          ((mRy (q t)).mulVec (fun j => dr * ((mRz' (r t)).mulVec v) j)) i)) +
      dq * (dot (fun i => dp * ((mRz' (p t))ᵀ.mulVec u) i) ((mRy' (q t)).mulVec ((mRz (r t)).mulVec v)) +
        dot ((mRz (p t))ᵀ.mulVec u) (fun i => dq * ((mRy'' (q t)).mulVec ((mRz (r t)).mulVec v)) i +
          ((mRy' (q t)).mulVec (fun j => dr * ((mRz' (r t)).mulVec v) j)) i)) +
      dr * (dot (fun i => dp * ((mRz' (p t))ᵀ.mulVec u) i) ((mRy (q t)).mulVec ((mRz' (r t)).mulVec v)) +
        dot ((mRz (p t))ᵀ.mulVec u) (fun i => dq * ((mRy' (q t)).mulVec ((mRz' (r t)).mulVec v)) i +
          ((mRy (q t)).mulVec (fun j => dr * ((mRz'' (r t)).mulVec v) j)) i)) = φ'' t := by
      simp only [dsmulL, daddR, mvsmul, dsmulR, φ'']; ring
    rw [heq] at hsum; exact hsum
  set M : ℝ := H * (|dp| + |dq| + |dr|) ^ 2
  have hbd : ∀ t, -M ≤ φ'' t := by
    intro t
    have hnnU : 0 ≤ dot u u := dot_nonneg u
    have hnnV : 0 ≤ dot v v := dot_nonneg v
    have bpp : |dot ((mRz'' (p t))ᵀ.mulVec u) ((mRy (q t)).mulVec ((mRz (r t)).mulVec v))| ≤ H :=
      abs_dot_le_of_sq hH (by
        have h1 := dot_mRz''T_mulVec (p t) u
        rw [dot_mRy_mulVec, dot_mRz_mulVec]
        exact (mul_le_mul_of_nonneg_right h1 hnnV).trans huv)
    have bpq : |dot ((mRz' (p t))ᵀ.mulVec u) ((mRy' (q t)).mulVec ((mRz (r t)).mulVec v))| ≤ H :=
      abs_dot_le_of_sq hH (by
        have h1 := dot_mRz'T_mulVec (p t) u
        have h2 : dot ((mRy' (q t)).mulVec ((mRz (r t)).mulVec v))
            ((mRy' (q t)).mulVec ((mRz (r t)).mulVec v)) ≤ dot v v :=
          (dot_mRy'_mulVec _ _).trans (le_of_eq (dot_mRz_mulVec _ _))
        exact (mul_le_mul h1 h2 (dot_nonneg _) hnnU).trans huv)
    have bpr : |dot ((mRz' (p t))ᵀ.mulVec u) ((mRy (q t)).mulVec ((mRz' (r t)).mulVec v))| ≤ H :=
      abs_dot_le_of_sq hH (by
        have h1 := dot_mRz'T_mulVec (p t) u
        have h2 : dot ((mRy (q t)).mulVec ((mRz' (r t)).mulVec v))
            ((mRy (q t)).mulVec ((mRz' (r t)).mulVec v)) ≤ dot v v := by
          rw [dot_mRy_mulVec]; exact dot_mRz'_mulVec _ _
        exact (mul_le_mul h1 h2 (dot_nonneg _) hnnU).trans huv)
    have bqq : |dot ((mRz (p t))ᵀ.mulVec u) ((mRy'' (q t)).mulVec ((mRz (r t)).mulVec v))| ≤ H :=
      abs_dot_le_of_sq hH (by
        rw [dot_mRzT_mulVec]
        have h2 : dot ((mRy'' (q t)).mulVec ((mRz (r t)).mulVec v))
            ((mRy'' (q t)).mulVec ((mRz (r t)).mulVec v)) ≤ dot v v :=
          (dot_mRy''_mulVec _ _).trans (le_of_eq (dot_mRz_mulVec _ _))
        exact (mul_le_mul_of_nonneg_left h2 hnnU).trans huv)
    have bqr : |dot ((mRz (p t))ᵀ.mulVec u) ((mRy' (q t)).mulVec ((mRz' (r t)).mulVec v))| ≤ H :=
      abs_dot_le_of_sq hH (by
        rw [dot_mRzT_mulVec]
        have h2 : dot ((mRy' (q t)).mulVec ((mRz' (r t)).mulVec v))
            ((mRy' (q t)).mulVec ((mRz' (r t)).mulVec v)) ≤ dot v v :=
          (dot_mRy'_mulVec _ _).trans (dot_mRz'_mulVec _ _)
        exact (mul_le_mul_of_nonneg_left h2 hnnU).trans huv)
    have brr : |dot ((mRz (p t))ᵀ.mulVec u) ((mRy (q t)).mulVec ((mRz'' (r t)).mulVec v))| ≤ H :=
      abs_dot_le_of_sq hH (by
        rw [dot_mRzT_mulVec, dot_mRy_mulVec]
        exact (mul_le_mul_of_nonneg_left (dot_mRz''_mulVec _ _) hnnU).trans huv)
    have term : ∀ c x : ℝ, |x| ≤ H → -(|c| * H) ≤ c * x := by
      intro c x hx
      have h1 : |c * x| ≤ |c| * H := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)
      linarith [(abs_le.1 h1).1]
    have t1 := term (dp * dp) _ bpp
    have t2 := term (2 * dp * dq) _ bpq
    have t3 := term (2 * dp * dr) _ bpr
    have t4 := term (dq * dq) _ bqq
    have t5 := term (2 * dq * dr) _ bqr
    have t6 := term (dr * dr) _ brr
    have e1 : |dp * dp| = |dp| * |dp| := abs_mul dp dp
    have e2 : |2 * dp * dq| = 2 * |dp| * |dq| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e3 : |2 * dp * dr| = 2 * |dp| * |dr| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e4 : |dq * dq| = |dq| * |dq| := abs_mul dq dq
    have e5 : |2 * dq * dr| = 2 * |dq| * |dr| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e6 : |dr * dr| = |dr| * |dr| := abs_mul dr dr
    rw [e1] at t1; rw [e2] at t2; rw [e3] at t3; rw [e4] at t4; rw [e5] at t5; rw [e6] at t6
    have hexp : M = (|dp| * |dp| + 2 * |dp| * |dq| + 2 * |dp| * |dr| +
        |dq| * |dq| + 2 * |dq| * |dr| + |dr| * |dr|) * H := by simp only [M]; ring
    simp only [φ'']
    linarith
  have h1 : ∀ t, 0 ≤ t → 0 ≤ φ' t - φ' 0 + M * t := by
    apply nonneg_of_deriv_nonneg' (by simp)
    · intro x
      have := ((hφ' x).fun_sub (hasDerivAt_const x (φ' 0))).fun_add ((hasDerivAt_id' x).const_mul M)
      convert this using 1
    · intro x _; linarith [hbd x]
  have h2 : ∀ t, 0 ≤ t → 0 ≤ φ t - φ 0 - φ' 0 * t + (1 / 2) * M * t ^ 2 := by
    apply nonneg_of_deriv_nonneg' (by simp)
    · intro x
      have := (((hφ x).fun_sub (hasDerivAt_const x (φ 0))).fun_sub ((hasDerivAt_id' x).const_mul (φ' 0))).fun_add
        ((hasDerivAt_pow 2 x).const_mul ((1 / 2) * M))
      convert this using 1
    · intro x hx; linarith [h1 x hx]
  have hfinal := h2 1 (by norm_num)
  simp only [φ, φ', p, q, r, M, zero_mul, add_zero, one_mul, mul_one, one_pow] at hfinal
  linarith

/-! ### Section 5: Leaf witness checker and soundness -/

def qcosI (k : Fin 4) : ℤ :=
  match k with | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0

def qsinI (k : Fin 4) : ℤ :=
  match k with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1

lemma qcosI_cast (k : Fin 4) : (qcosI k : ℝ) = qcos k := by fin_cases k <;> simp [qcosI, qcos]
lemma qsinI_cast (k : Fin 4) : (qsinI k : ℝ) = qsin k := by fin_cases k <;> simp [qsinI, qsin]

@[inline] def iscaleInt (c : ℤ) (a : Iv) : Iv :=
  if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

lemma iscaleInt_mem (c : ℤ) {a : Iv} {x : ℝ} (ha : a.Mem x) :
    (iscaleInt c a).Mem ((c : ℝ) * x) := by
  simp only [iscaleInt, Iv.Mem]
  split_ifs with h
  · have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
    push_cast
    constructor <;> nlinarith [ha.1, ha.2]
  · have hc : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    push_cast
    constructor <;> nlinarith [ha.1, ha.2]

private lemma mRz_iv_mem {c s : Iv} {θ : ℝ} {v : Iv3} {x : Vec3}
    (hc : c.Mem (cos θ)) (hs : s.Mem (sin θ)) (hv : v.Mem x) :
    Iv3.Mem (isub (imul c v.1) (imul s v.2.1), iadd (imul s v.1) (imul c v.2.1), v.2.2)
      ((mRz θ).mulVec x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mRz, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using
      isub_mem (imul_mem hc hv.1) (imul_mem hs hv.2.1)
  · simpa [mRz, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      iadd_mem (imul_mem hs hv.1) (imul_mem hc hv.2.1)
  · simpa [mRz, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hv.2.2

private lemma mRz'_iv_mem {c s : Iv} {θ : ℝ} {v : Iv3} {x : Vec3}
    (hc : c.Mem (cos θ)) (hs : s.Mem (sin θ)) (hv : v.Mem x) :
    Iv3.Mem (isub (ineg (imul s v.1)) (imul c v.2.1), isub (imul c v.1) (imul s v.2.1), (0, 0))
      ((mRz' θ).mulVec x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mRz', Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using
      isub_mem (ineg_mem (imul_mem hs hv.1)) (imul_mem hc hv.2.1)
  · simpa [mRz', Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using
      isub_mem (imul_mem hc hv.1) (imul_mem hs hv.2.1)
  · simp [mRz', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Iv.Mem]

private lemma mRy_iv_mem {c s : Iv} {θ : ℝ} {v : Iv3} {x : Vec3}
    (hc : c.Mem (cos θ)) (hs : s.Mem (sin θ)) (hv : v.Mem x) :
    Iv3.Mem (iadd (imul c v.1) (imul s v.2.2), v.2.1, isub (imul c v.2.2) (imul s v.1))
      ((mRy θ).mulVec x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mRy, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      iadd_mem (imul_mem hc hv.1) (imul_mem hs hv.2.2)
  · simpa [mRy, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hv.2.1
  · simpa [mRy, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg, add_comm] using
      isub_mem (imul_mem hc hv.2.2) (imul_mem hs hv.1)

private lemma mRy'_iv_mem {c s : Iv} {θ : ℝ} {v : Iv3} {x : Vec3}
    (hc : c.Mem (cos θ)) (hs : s.Mem (sin θ)) (hv : v.Mem x) :
    Iv3.Mem (isub (imul c v.2.2) (imul s v.1), (0, 0), isub (ineg (imul c v.1)) (imul s v.2.2))
      ((mRy' θ).mulVec x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mRy', Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg, add_comm] using
      isub_mem (imul_mem hc hv.2.2) (imul_mem hs hv.1)
  · simp [mRy', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Iv.Mem]
  · simpa [mRy', Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using
      isub_mem (ineg_mem (imul_mem hc hv.1)) (imul_mem hs hv.2.2)

private lemma mRy_z0_iv_mem {c s : Iv} {θ : ℝ} {v : Iv3} {x : Vec3}
    (hc : c.Mem (cos θ)) (hs : s.Mem (sin θ)) (hv : v.Mem x) (hx2 : x 2 = 0) :
    Iv3.Mem (imul c v.1, v.2.1, ineg (imul s v.1)) ((mRy θ).mulVec x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mRy, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx2] using imul_mem hc hv.1
  · simpa [mRy, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hv.2.1
  · simpa [mRy, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx2] using ineg_mem (imul_mem hs hv.1)

private lemma mRzT_iv_mem {c s : Iv} {θ : ℝ} {u : Iv3} {x : Vec3}
    (hc : c.Mem (cos θ)) (hs : s.Mem (sin θ)) (hu : u.Mem x) :
    Iv3.Mem (iadd (imul c u.1) (imul s u.2.1), isub (imul c u.2.1) (imul s u.1), u.2.2)
      ((mRz θ)ᵀ.mulVec x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mRz, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three] using
      iadd_mem (imul_mem hc hu.1) (imul_mem hs hu.2.1)
  · simpa [mRz, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
      sub_eq_add_neg, add_comm] using
      isub_mem (imul_mem hc hu.2.1) (imul_mem hs hu.1)
  · simpa [mRz, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three] using hu.2.2

private lemma mRz'T_iv_mem {c s : Iv} {θ : ℝ} {u : Iv3} {x : Vec3}
    (hc : c.Mem (cos θ)) (hs : s.Mem (sin θ)) (hu : u.Mem x) :
    Iv3.Mem (isub (imul c u.2.1) (imul s u.1), isub (ineg (imul c u.1)) (imul s u.2.1), (0, 0))
      ((mRz' θ)ᵀ.mulVec x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mRz', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
      sub_eq_add_neg, add_comm] using
      isub_mem (imul_mem hc hu.2.1) (imul_mem hs hu.1)
  · simpa [mRz', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
      sub_eq_add_neg] using
      isub_mem (ineg_mem (imul_mem hc hu.1)) (imul_mem hs hu.2.1)
  · simp [mRz', Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three, Iv.Mem]

/-- One linear-branch check inside `checkLeaf`. -/
@[inline] def checkBranchIv (cp sp : Iv) (w1 dw1 z1 : Iv3) (rp rq rr rem2 : ℤ) (sg1 sg2 : Bool) : Bool :=
  let ux := if sg1 then cosRdIv else ineg cosRdIv
  let uy := if sg2 then cosRdIv else ineg cosRdIv
  let uz := sinRdIv
  let u1 : Iv3 := (iadd (imul cp ux) (imul sp uy), isub (imul cp uy) (imul sp ux), uz)
  let du1 : Iv3 := (isub (imul cp uy) (imul sp ux), isub (ineg (imul cp ux)) (imul sp uy), (0, 0))
  let val := idot u1 w1
  let gp := idot du1 w1
  let gq := idot u1 dw1
  let gr := idot u1 z1
  let lin := cdiv (iabsHi gp * rp + iabsHi gq * rq + iabsHi gr * rr) S_int
  val.1 > lin + rem2

/-- Pure-integer leaf checker matching `gen_table_cert.c` bit-for-bit. -/
def checkLeaf (alo ahi blo bhi wlo whi : ℤ) (d : Bool) (k : Fin 4) (s8 : Fin 8) : Bool :=
  let a0 := fdiv (alo + ahi) 2
  let ra := ahi - a0
  let b0 := fdiv (blo + bhi) 2
  let rb := bhi - b0
  let w0 := fdiv (wlo + whi) 2
  let rw := whi - w0
  let rsum := ra + rb + rw
  let rem2 := cdiv (9 * rsum * rsum) (16 * S_int)
  let p0 := if d then -a0 else -b0
  let q0 := if d then w0 else -w0
  let r0 := if d then b0 else a0
  let rp := if d then ra else rb
  let rq := rw
  let rr := if d then rb else ra
  let (cp, sp) := scIv (p0, p0)
  let (cq, sq) := scIv (q0, q0)
  let (cr, sr) := scIv (r0, r0)
  let s8i : ℤ := (s8.val : ℤ)
  let cx : ℤ := (8 - s8i) * qcosI k + s8i * qcosI (k + 1)
  let cy : ℤ := (8 - s8i) * qsinI k + s8i * qsinI (k + 1)
  let vx := idivNat (iscaleInt cx sinRdIv) 8
  let vy := idivNat (iscaleInt cy sinRdIv) 8
  let vz := cosRdIv
  let v1 : Iv3 := (isub (imul cr vx) (imul sr vy), iadd (imul sr vx) (imul cr vy), vz)
  let dv1 : Iv3 := (isub (ineg (imul sr vx)) (imul cr vy), isub (imul cr vx) (imul sr vy), (0, 0))
  let w1 : Iv3 := (iadd (imul cq v1.1) (imul sq v1.2.2), v1.2.1, isub (imul cq v1.2.2) (imul sq v1.1))
  let dw1 : Iv3 := (isub (imul cq v1.2.2) (imul sq v1.1), (0, 0), isub (ineg (imul cq v1.1)) (imul sq v1.2.2))
  let z1 : Iv3 := (imul cq dv1.1, dv1.2.1, ineg (imul sq dv1.1))
  checkBranchIv cp sp w1 dw1 z1 rp rq rr rem2 false false &&
  checkBranchIv cp sp w1 dw1 z1 rp rq rr rem2 false true &&
  checkBranchIv cp sp w1 dw1 z1 rp rq rr rem2 true false &&
  checkBranchIv cp sp w1 dw1 z1 rp rq rr rem2 true true

/-- Box in `ℝ³` represented by 6 `2^44`-scaled integers. -/
noncomputable def boxOfI (alo ahi blo bhi wlo whi : ℤ) : TabBox :=
  ⟨(alo : ℝ) / S_real, (ahi : ℝ) / S_real,
   (blo : ℝ) / S_real, (bhi : ℝ) / S_real,
   (wlo : ℝ) / S_real, (whi : ℝ) / S_real⟩

private lemma bptS_dot_le_one (k : Fin 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dot (bptS k s) (bptS k s) ≤ 1 := by
  have hcs := sin_sq_add_cos_sq Rd
  have hq : ((1 - s) * qcos k + s * qcos (k + 1)) ^ 2 +
      ((1 - s) * qsin k + s * qsin (k + 1)) ^ 2 = (1 - s) ^ 2 + s ^ 2 := by
    fin_cases k <;> simp [qcos, qsin] <;> ring
  have hss : (1 - s) ^ 2 + s ^ 2 ≤ 1 := by nlinarith
  have hd : dot (bptS k s) (bptS k s) =
      sin Rd ^ 2 * (((1 - s) * qcos k + s * qcos (k + 1)) ^ 2 +
        ((1 - s) * qsin k + s * qsin (k + 1)) ^ 2) + cos Rd ^ 2 := by
    simp [dot, bptS]; ring
  rw [hd, hq]
  nlinarith [sq_nonneg (sin Rd)]

private lemma normal_dot_le_Hsq (sg1 sg2 : Bool) :
    let u : Vec3 := ![if sg1 then cos Rd else -cos Rd, if sg2 then cos Rd else -cos Rd, sin Rd]
    dot u u ≤ (9 / 8 : ℝ) ^ 2 := by
  have hcs := sin_sq_add_cos_sq Rd
  have hc := cosRdIv_mem; unfold cosRdIv at hc
  simp only [Iv.Mem, S_real_eq] at hc
  push_cast at hc
  dsimp only
  cases sg1 <;> cases sg2 <;> simp [dot] <;> nlinarith [hc.1, hc.2]

private lemma insideAt_of_branches {F : Rot} {M : M3} (hF : ∀ v, F.app v = M.mulVec v) (p : Vec3)
    (h : ∀ sg1 sg2 : Bool,
      0 < dot ![if sg1 then cos Rd else -cos Rd, if sg2 then cos Rd else -cos Rd, sin Rd]
            (Mᵀ.mulVec p)) :
    0 < insideAt F p := by
  have hq0 : (Mᵀ.mulVec p) 0 = dot p (F.app ex) := by
    rw [hF ex]; simp [dot, ex, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]; ring
  have hq1 : (Mᵀ.mulVec p) 1 = dot p (F.app ey) := by
    rw [hF ey]; simp [dot, ey, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]; ring
  have hq2 : (Mᵀ.mulVec p) 2 = dot p (F.app ez) := by
    rw [hF ez]; simp [dot, ez, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]; ring
  have hff := h false false
  have hft := h false true
  have htf := h true false
  have htt := h true true
  simp [dot, hq0, hq1, hq2] at hff hft htf htt
  unfold insideAt dot at *
  rcases le_total 0 (p 0 * F.app ex 0 + p 1 * F.app ex 1 + p 2 * F.app ex 2) with hx | hx <;>
    rcases le_total 0 (p 0 * F.app ey 0 + p 1 * F.app ey 1 + p 2 * F.app ey 2) with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith

private lemma mRy_neg (θ : ℝ) : mRy (-θ) = (mRy θ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mRy, cos_neg, sin_neg]

private lemma midpoint_radius {lo hi : ℤ} {x : ℝ}
    (h1 : (lo : ℝ) / S_real ≤ x) (h2 : x ≤ (hi : ℝ) / S_real) :
    |x - (fdiv (lo + hi) 2 : ℝ) / S_real| ≤ ((hi - fdiv (lo + hi) 2 : ℤ) : ℝ) / S_real := by
  have hS := S_real_pos
  have hf := fdiv_mul_le (lo + hi) (d := 2) (by omega)
  push_cast at hf
  rw [abs_le]
  push_cast
  constructor
  · rw [le_sub_iff_add_le, ← neg_div]
    have : -((hi : ℝ) - (fdiv (lo + hi) 2 : ℝ)) / S_real + (fdiv (lo + hi) 2 : ℝ) / S_real ≤
        (lo : ℝ) / S_real := by
      rw [← add_div, div_le_div_iff_of_pos_right hS]; linarith
    linarith
  · rw [sub_le_iff_le_add]
    have : ((hi : ℝ) - (fdiv (lo + hi) 2 : ℝ)) / S_real + (fdiv (lo + hi) 2 : ℝ) / S_real =
        (hi : ℝ) / S_real := by rw [← add_div]; ring
    linarith

private lemma taylor_iv_pos {val gp gq gr dp dq dr : ℝ} {vLo gP gQ gR rp rq rr rsum : ℤ}
    (hv : (vLo : ℝ) ≤ val * S_real)
    (hgp : |gp| * S_real ≤ (gP : ℝ))
    (hgq : |gq| * S_real ≤ (gQ : ℝ))
    (hgr : |gr| * S_real ≤ (gR : ℝ))
    (hdp : |dp| ≤ (rp : ℝ) / S_real)
    (hdq : |dq| ≤ (rq : ℝ) / S_real)
    (hdr : |dr| ≤ (rr : ℝ) / S_real)
    (hrsum : (rp : ℝ) + (rq : ℝ) + (rr : ℝ) = (rsum : ℝ))
    (hstrict : vLo > cdiv (gP * rp + gQ * rq + gR * rr) S_int + cdiv (9 * rsum * rsum) (16 * S_int)) :
    0 < val + (gp * dp + gq * dq + gr * dr) - (1 / 2) * (9 / 8 : ℝ) * (|dp| + |dq| + |dr|) ^ 2 := by
  have hS := S_real_pos
  have hlin_bd : -(gp * dp + gq * dq + gr * dr) * S_real ≤
      (cdiv (gP * rp + gQ * rq + gR * rr) S_int : ℝ) := by
    have hp1 : -(gp * dp) ≤ |gp| * |dp| := by
      have := neg_abs_le (gp * dp); rw [abs_mul] at this; linarith
    have hq1 : -(gq * dq) ≤ |gq| * |dq| := by
      have := neg_abs_le (gq * dq); rw [abs_mul] at this; linarith
    have hr1 : -(gr * dr) ≤ |gr| * |dr| := by
      have := neg_abs_le (gr * dr); rw [abs_mul] at this; linarith
    have mp : |gp| * |dp| * S_real * S_real ≤ (gP : ℝ) * (rp : ℝ) := by
      have hdp' : |dp| * S_real ≤ (rp : ℝ) := (le_div_iff₀ hS).1 hdp
      have hgP : 0 ≤ (gP : ℝ) := le_trans (by positivity) hgp
      have := mul_le_mul hgp hdp' (by positivity) hgP; nlinarith
    have mq : |gq| * |dq| * S_real * S_real ≤ (gQ : ℝ) * (rq : ℝ) := by
      have hdq' : |dq| * S_real ≤ (rq : ℝ) := (le_div_iff₀ hS).1 hdq
      have hgQ : 0 ≤ (gQ : ℝ) := le_trans (by positivity) hgq
      have := mul_le_mul hgq hdq' (by positivity) hgQ; nlinarith
    have mr : |gr| * |dr| * S_real * S_real ≤ (gR : ℝ) * (rr : ℝ) := by
      have hdr' : |dr| * S_real ≤ (rr : ℝ) := (le_div_iff₀ hS).1 hdr
      have hgR : 0 ≤ (gR : ℝ) := le_trans (by positivity) hgr
      have := mul_le_mul hgr hdr' (by positivity) hgR; nlinarith
    have hc := le_cdiv_mul (gP * rp + gQ * rq + gR * rr) S_int_pos
    push_cast at hc
    have htot : -(gp * dp + gq * dq + gr * dr) ≤ |gp| * |dp| + |gq| * |dq| + |gr| * |dr| := by linarith
    have hmul := mul_le_mul_of_nonneg_right htot (show 0 ≤ S_real * S_real by positivity)
    exact le_of_mul_le_mul_right (by linarith) hS
  have hrem_bd : (1 / 2) * (9 / 8 : ℝ) * (|dp| + |dq| + |dr|) ^ 2 * S_real ≤
      (cdiv (9 * rsum * rsum) (16 * S_int) : ℝ) := by
    have hsum : |dp| + |dq| + |dr| ≤ (rsum : ℝ) / S_real := by
      rw [← hrsum, add_div, add_div]; linarith
    have hsq : (|dp| + |dq| + |dr|) ^ 2 ≤ ((rsum : ℝ) / S_real) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg dp, abs_nonneg dq, abs_nonneg dr]) hsum
    have hc := le_cdiv_mul (9 * rsum * rsum) (d := 16 * S_int) (by unfold S_int; omega)
    push_cast at hc
    have h1 : (9 / 16 : ℝ) * ((rsum : ℝ) / S_real) ^ 2 * S_real * (16 * S_real) =
        9 * (rsum : ℝ) * (rsum : ℝ) := by field_simp
    have h2 : (9 / 16 : ℝ) * ((rsum : ℝ) / S_real) ^ 2 * S_real ≤
        (cdiv (9 * rsum * rsum) (16 * S_int) : ℝ) :=
      le_of_mul_le_mul_right (by linarith) (show 0 < 16 * S_real by positivity)
    have h3 : (1 / 2) * (9 / 8 : ℝ) * (|dp| + |dq| + |dr|) ^ 2 * S_real ≤
        (9 / 16 : ℝ) * ((rsum : ℝ) / S_real) ^ 2 * S_real := by nlinarith
    exact h3.trans h2
  have hstrictR : ((cdiv (gP * rp + gQ * rq + gR * rr) S_int : ℝ) +
      (cdiv (9 * rsum * rsum) (16 * S_int) : ℝ)) < (vLo : ℝ) := by exact_mod_cast hstrict
  have hposS : 0 < (val + (gp * dp + gq * dq + gr * dr) -
      (1 / 2) * (9 / 8 : ℝ) * (|dp| + |dq| + |dr|) ^ 2) * S_real := by linarith
  exact (mul_pos_iff_of_pos_right hS).1 hposS

private lemma checkBranchIv_sound {cp sp : Iv} {w1 dw1 z1 : Iv3} {rp rq rr rsum : ℤ}
    {p0R q0R r0R p q r : ℝ} {v : Vec3} {sg1 sg2 : Bool}
    (hcp : cp.Mem (cos p0R)) (hsp : sp.Mem (sin p0R))
    (hw1 : w1.Mem ((mRy q0R).mulVec ((mRz r0R).mulVec v)))
    (hdw1 : dw1.Mem ((mRy' q0R).mulVec ((mRz r0R).mulVec v)))
    (hz1 : z1.Mem ((mRy q0R).mulVec ((mRz' r0R).mulVec v)))
    (hv1 : dot v v ≤ 1)
    (hdp : |p - p0R| ≤ (rp : ℝ) / S_real)
    (hdq : |q - q0R| ≤ (rq : ℝ) / S_real)
    (hdr : |r - r0R| ≤ (rr : ℝ) / S_real)
    (hrsum : (rp : ℝ) + (rq : ℝ) + (rr : ℝ) = (rsum : ℝ))
    (hok : checkBranchIv cp sp w1 dw1 z1 rp rq rr (cdiv (9 * rsum * rsum) (16 * S_int)) sg1 sg2 = true) :
    0 < gBranch ![if sg1 then cos Rd else -cos Rd, if sg2 then cos Rd else -cos Rd, sin Rd] v p q r := by
  set u : Vec3 := ![if sg1 then cos Rd else -cos Rd, if sg2 then cos Rd else -cos Rd, sin Rd]
  have huu : Iv3.Mem (if sg1 then cosRdIv else ineg cosRdIv, if sg2 then cosRdIv else ineg cosRdIv, sinRdIv) u := by
    refine ⟨?_, ?_, by simpa [u] using sinRdIv_mem⟩
    · cases sg1 <;> simp only [u, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
      · exact ineg_mem cosRdIv_mem
      · exact cosRdIv_mem
    · cases sg2 <;> simp only [u, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte]
      · exact ineg_mem cosRdIv_mem
      · exact cosRdIv_mem
  have hu1 := mRzT_iv_mem hcp hsp huu
  have hdu1 := mRz'T_iv_mem hcp hsp huu
  have hval := idot_mem hu1 hw1
  have hgp := idot_mem hdu1 hw1
  have hgq := idot_mem hu1 hdw1
  have hgr := idot_mem hu1 hz1
  have hstrict : (idot (iadd (imul cp (if sg1 then cosRdIv else ineg cosRdIv))
        (imul sp (if sg2 then cosRdIv else ineg cosRdIv)),
      isub (imul cp (if sg2 then cosRdIv else ineg cosRdIv))
        (imul sp (if sg1 then cosRdIv else ineg cosRdIv)), sinRdIv) w1).1 >
      cdiv (iabsHi (idot (isub (imul cp (if sg2 then cosRdIv else ineg cosRdIv))
            (imul sp (if sg1 then cosRdIv else ineg cosRdIv)),
          isub (ineg (imul cp (if sg1 then cosRdIv else ineg cosRdIv)))
            (imul sp (if sg2 then cosRdIv else ineg cosRdIv)), (0, 0)) w1) * rp +
        iabsHi (idot (iadd (imul cp (if sg1 then cosRdIv else ineg cosRdIv))
            (imul sp (if sg2 then cosRdIv else ineg cosRdIv)),
          isub (imul cp (if sg2 then cosRdIv else ineg cosRdIv))
            (imul sp (if sg1 then cosRdIv else ineg cosRdIv)), sinRdIv) dw1) * rq +
        iabsHi (idot (iadd (imul cp (if sg1 then cosRdIv else ineg cosRdIv))
            (imul sp (if sg2 then cosRdIv else ineg cosRdIv)),
          isub (imul cp (if sg2 then cosRdIv else ineg cosRdIv))
            (imul sp (if sg1 then cosRdIv else ineg cosRdIv)), sinRdIv) z1) * rr) S_int +
      cdiv (9 * rsum * rsum) (16 * S_int) := by
    unfold checkBranchIv at hok
    exact of_decide_eq_true hok
  have hpos := taylor_iv_pos hval.1 (iabsHi_mem hgp) (iabsHi_mem hgq) (iabsHi_mem hgr)
    hdp hdq hdr hrsum hstrict
  have htay := gBranch_taylor2 (u := u) (v := v) (H := 9 / 8) (by norm_num)
    (by
      have hcRd := cosRdIv_mem; unfold cosRdIv at hcRd
      simp only [Iv.Mem, S_real_eq] at hcRd; push_cast at hcRd
      have hc_lo : (0 : ℝ) ≤ cos Rd := by linarith
      have hc_hi : cos Rd ≤ 1 / 2 := by linarith
      have hu_eq : dot u u = 1 + cos Rd ^ 2 := by
        have hsc := sin_sq_add_cos_sq Rd
        cases sg1 <;> cases sg2 <;> simp [u, dot] <;> nlinarith
      have hu : dot u u ≤ (9 / 8 : ℝ) ^ 2 := by nlinarith
      have hnn : 0 ≤ dot u u := by unfold dot; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have hv0 : 0 ≤ dot v v := by unfold dot; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      nlinarith)
    p0R q0R r0R (p - p0R) (q - q0R) (r - r0R)
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel] at htay
  exact lt_of_lt_of_le hpos htay

theorem checkLeaf_sound {alo ahi blo bhi wlo whi : ℤ} {d : Bool} {k : Fin 4} {s8 : Fin 8}
    (hok : checkLeaf alo ahi blo bhi wlo whi d k s8 = true) :
    (TabBoxTree.leaf d k ((s8.val : ℝ) / 8)).Valid (boxOfI alo ahi blo bhi wlo whi) := by
  have hS := S_real_pos
  have hs0 : (0 : ℝ) ≤ (s8.val : ℝ) / 8 := by positivity
  have hs1 : (s8.val : ℝ) / 8 ≤ 1 := by
    have : (s8.val : ℝ) ≤ 8 := by exact_mod_cast s8.isLt.le
    linarith
  refine ⟨hs0, hs1, fun a b w hm => ?_⟩
  simp only [TabBox.Mem, boxOfI] at hm
  obtain ⟨ha1, ha2, hb1, hb2, hw1, hw2⟩ := hm
  set a0 := fdiv (alo + ahi) 2; set ra := ahi - a0
  set b0 := fdiv (blo + bhi) 2; set rb := bhi - b0
  set w0 := fdiv (wlo + whi) 2; set rw_ := whi - w0
  set rsum := ra + rb + rw_
  set p0 : ℤ := if d then -a0 else -b0
  set q0 : ℤ := if d then w0 else -w0
  set r0 : ℤ := if d then b0 else a0
  set rp : ℤ := if d then ra else rb
  set rq : ℤ := rw_
  set rr : ℤ := if d then rb else ra
  set p : ℝ := if d then -a else -b
  set q : ℝ := if d then w else -w
  set r : ℝ := if d then b else a
  set p0R : ℝ := (p0 : ℝ) / S_real
  set q0R : ℝ := (q0 : ℝ) / S_real
  set r0R : ℝ := (r0 : ℝ) / S_real
  have hdp : |p - p0R| ≤ (rp : ℝ) / S_real := by
    cases d <;> simp only [p, p0R, p0, rp, Bool.false_eq_true, ↓reduceIte, Int.cast_neg]
    · have : -b - -(b0 : ℝ) / S_real = -(b - (b0 : ℝ) / S_real) := by ring
      rw [this, abs_neg]; exact midpoint_radius hb1 hb2
    · have : -a - -(a0 : ℝ) / S_real = -(a - (a0 : ℝ) / S_real) := by ring
      rw [this, abs_neg]; exact midpoint_radius ha1 ha2
  have hdq : |q - q0R| ≤ (rq : ℝ) / S_real := by
    cases d <;> simp only [q, q0R, q0, rq, Bool.false_eq_true, ↓reduceIte, Int.cast_neg]
    · have : -w - -(w0 : ℝ) / S_real = -(w - (w0 : ℝ) / S_real) := by ring
      rw [this, abs_neg]; exact midpoint_radius hw1 hw2
    · exact midpoint_radius hw1 hw2
  have hdr : |r - r0R| ≤ (rr : ℝ) / S_real := by
    cases d <;> simp only [r, r0R, r0, rr, Bool.false_eq_true, ↓reduceIte]
    · exact midpoint_radius ha1 ha2
    · exact midpoint_radius hb1 hb2
  have hrp_sum : (rp : ℝ) + (rq : ℝ) + (rr : ℝ) = (rsum : ℝ) := by
    cases d <;> simp only [rp, rq, rr, rsum, Bool.false_eq_true, ↓reduceIte, Int.cast_add] <;> ring
  have hp0m : Iv.Mem (p0, p0) p0R := by simp only [Iv.Mem, p0R, div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩
  have hq0m : Iv.Mem (q0, q0) q0R := by simp only [Iv.Mem, q0R, div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩
  have hr0m : Iv.Mem (r0, r0) r0R := by simp only [Iv.Mem, r0R, div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hcp, hsp⟩ := scIv_mem hp0m
  obtain ⟨hcq, hsq⟩ := scIv_mem hq0m
  obtain ⟨hcr, hsr⟩ := scIv_mem hr0m
  set sR_ : ℝ := (s8.val : ℝ) / 8
  set v : Vec3 := bptS k sR_
  set s8i : ℤ := (s8.val : ℤ)
  set cx : ℤ := (8 - s8i) * qcosI k + s8i * qcosI (k + 1)
  set cy : ℤ := (8 - s8i) * qsinI k + s8i * qsinI (k + 1)
  have hvx : (idivNat (iscaleInt cx sinRdIv) 8).Mem (v 0) := by
    have h1 := idivNat_mem (iscaleInt_mem cx sinRdIv_mem) (d := 8) (by omega)
    convert h1 using 1
    simp [cx, s8i, v, bptS, sR_, qcosI_cast]; ring
  have hvy : (idivNat (iscaleInt cy sinRdIv) 8).Mem (v 1) := by
    have h1 := idivNat_mem (iscaleInt_mem cy sinRdIv_mem) (d := 8) (by omega)
    convert h1 using 1
    simp [cy, s8i, v, bptS, sR_, qsinI_cast]; ring
  have hvz : cosRdIv.Mem (v 2) := by simpa [v, bptS] using cosRdIv_mem
  set cp := (scIv (p0, p0)).1; set sp := (scIv (p0, p0)).2
  set cq := (scIv (q0, q0)).1; set sq := (scIv (q0, q0)).2
  set cr := (scIv (r0, r0)).1; set sr := (scIv (r0, r0)).2
  set vv : Iv3 := (idivNat (iscaleInt cx sinRdIv) 8, idivNat (iscaleInt cy sinRdIv) 8, cosRdIv)
  have hvv : vv.Mem v := ⟨hvx, hvy, hvz⟩
  set v1 : Iv3 := (isub (imul cr vv.1) (imul sr vv.2.1), iadd (imul sr vv.1) (imul cr vv.2.1), vv.2.2)
  set dv1 : Iv3 := (isub (ineg (imul sr vv.1)) (imul cr vv.2.1), isub (imul cr vv.1) (imul sr vv.2.1), (0, 0))
  set w1 : Iv3 := (iadd (imul cq v1.1) (imul sq v1.2.2), v1.2.1, isub (imul cq v1.2.2) (imul sq v1.1))
  set dw1 : Iv3 := (isub (imul cq v1.2.2) (imul sq v1.1), (0, 0), isub (ineg (imul cq v1.1)) (imul sq v1.2.2))
  set z1 : Iv3 := (imul cq dv1.1, dv1.2.1, ineg (imul sq dv1.1))
  have hv1 : v1.Mem ((mRz r0R).mulVec v) := mRz_iv_mem hcr hsr hvv
  have hdv1 : dv1.Mem ((mRz' r0R).mulVec v) := mRz'_iv_mem hcr hsr hvv
  have hw1 : w1.Mem ((mRy q0R).mulVec ((mRz r0R).mulVec v)) := mRy_iv_mem hcq hsq hv1
  have hdw1 : dw1.Mem ((mRy' q0R).mulVec ((mRz r0R).mulVec v)) := mRy'_iv_mem hcq hsq hv1
  have hz1 : z1.Mem ((mRy q0R).mulVec ((mRz' r0R).mulVec v)) :=
    mRy_z0_iv_mem hcq hsq hdv1 (by simp [mRz', Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hv_le : dot v v ≤ 1 := bptS_dot_le_one k hs0 hs1
  simp only [checkLeaf, Bool.and_eq_true] at hok
  have hbranch : ∀ sg1 sg2 : Bool,
      0 < gBranch ![if sg1 then cos Rd else -cos Rd, if sg2 then cos Rd else -cos Rd, sin Rd] v p q r := by
    intro sg1 sg2
    apply checkBranchIv_sound hcp hsp hw1 hdw1 hz1 hv_le hdp hdq hdr hrp_sum
    cases sg1 <;> cases sg2
    · exact hok.1.1.1
    · exact hok.1.1.2
    · exact hok.1.2
    · exact hok.2
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply insideAt_of_branches (rotY_rotZ_mulVec w b)
    intro sg1 sg2
    have hmv : (mRy w * mRz b)ᵀ.mulVec ((rotZ a).app v) = (mRz (-b) * mRy (-w) * mRz a).mulVec v := by
      rw [rotZ_mulVec, Matrix.transpose_mul, ← mRz_neg, ← mRy_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmv, ← gBranch_eq_mulVec]
    exact hbranch sg1 sg2
  · simp only [↓reduceIte]
    apply insideAt_of_branches (rotZ_mulVec a)
    intro sg1 sg2
    have hmv : (mRz a)ᵀ.mulVec (((rotY w).comp (rotZ b)).app v) = (mRz (-a) * mRy w * mRz b).mulVec v := by
      rw [rotY_rotZ_mulVec, ← mRz_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmv, ← gBranch_eq_mulVec]
    exact hbranch sg1 sg2

/-! ### Section 6: `TabData` geometry and streaming `ByteArray` table verifier -/

noncomputable def cellD_q : ℝ := 5030569068109113 / 288230376151711744
noncomputable def tpad_q : ℝ := 1 / 1000000000

def cellLoI (i : ℕ) : ℤ :=
  fdiv ((i : ℤ) * 5030569068109113 * 1000000000 - 288230376151711744) 16384000000000

def cellHiI (i : ℕ) : ℤ :=
  cdiv (((i + 1 : ℕ) : ℤ) * 5030569068109113 * 1000000000 + 288230376151711744) 16384000000000

lemma cellLoI_le (i : ℕ) : (cellLoI i : ℝ) / S_real ≤ (i : ℝ) * cellD_q - tpad_q := by
  have h := fdiv_mul_le ((i : ℤ) * 5030569068109113 * 1000000000 - 288230376151711744)
    (d := 16384000000000) (by omega)
  simp only [cellLoI, cellD_q, tpad_q, S_real_eq]
  push_cast at h ⊢
  linarith

lemma le_cellHiI (i : ℕ) : ((i + 1 : ℕ) : ℝ) * cellD_q + tpad_q ≤ (cellHiI i : ℝ) / S_real := by
  have h := le_cdiv_mul (((i + 1 : ℕ) : ℤ) * 5030569068109113 * 1000000000 + 288230376151711744)
    (d := 16384000000000) (by omega)
  simp only [cellHiI, cellD_q, tpad_q, S_real_eq]
  push_cast at h ⊢
  linarith

/-- Parse a non-negative decimal integer from `bs` starting at `pos`. -/
def parseNatAcc (bs : ByteArray) (pos : Nat) (acc : Nat) (fuel : Nat) : Option (Nat × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if h : pos < bs.size then
      let b := bs[pos]
      if 48 ≤ b && b ≤ 57 then
        parseNatAcc bs (pos + 1) (acc * 10 + (b.toNat - 48)) fuel'
      else
        some (acc, pos)
    else
      some (acc, pos)

def parseNat (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if h : pos < bs.size then
    let b := bs[pos]
    if 48 ≤ b && b ≤ 57 then
      parseNatAcc bs (pos + 1) (b.toNat - 48) 20
    else none
  else none

/-- Skip to the byte immediately after the next `'\n'`. -/
def skipNL (bs : ByteArray) (p : Nat) : Nat → Nat
  | 0 => p
  | f' + 1 =>
    if h : p < bs.size then
      if bs[p] == 10 then p + 1 else skipNL bs (p + 1) f'
    else p

/-- Extract the 8,100 integer `TL` bounds (in units of `2^-23`) from a table certificate string. -/
def extractTLsGo (bs : ByteArray) (pos : Nat) (rem : Nat) (acc : Array Nat) : Array Nat :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    match parseNat bs pos with
    | none => acc
    | some (tl, p1) =>
      extractTLsGo bs (skipNL bs p1 (bs.size - p1 + 1)) rem' (acc.push tl)

def extractTLs (s : String) : Array Nat :=
  extractTLsGo s.toUTF8 0 8100 (Array.mkEmpty 8100)

/-- The `TabData` defined by the 8,100 exact `2^-23` bounds in `s`. -/
noncomputable def tabDataOfCert (s : String) : TabData where
  TN := 90
  TL i j := (((extractTLs s).getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608
  cell i := ((i : ℝ) * cellD_q - tpad_q, ((i + 1 : ℕ) : ℝ) * cellD_q + tpad_q)

/-- Streaming preorder tree checker for a single table cell. -/
def walkCell (bs : ByteArray) (pos : Nat) (alo ahi blo bhi wlo whi : ℤ) :
    Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if h : pos < bs.size then
      let b := bs[pos]
      if b == 33 then -- '!' splitA
        let m := fdiv (alo + ahi) 2
        if alo < m && m < ahi then
          match walkCell bs (pos + 1) alo m blo bhi wlo whi fuel with
          | none => none
          | some p1 => walkCell bs p1 m ahi blo bhi wlo whi fuel
        else none
      else if b == 35 then -- '#' splitB
        let m := fdiv (blo + bhi) 2
        if blo < m && m < bhi then
          match walkCell bs (pos + 1) alo ahi blo m wlo whi fuel with
          | none => none
          | some p1 => walkCell bs p1 alo ahi m bhi wlo whi fuel
        else none
      else if b == 36 then -- '$' splitW
        let m := fdiv (wlo + whi) 2
        if wlo < m && m < whi then
          match walkCell bs (pos + 1) alo ahi blo bhi wlo m fuel with
          | none => none
          | some p1 => walkCell bs p1 alo ahi blo bhi m whi fuel
        else none
      else if 48 ≤ b && b < 112 then
        let code := b.toNat - 48
        let d : Bool := 32 ≤ code
        let k : Fin 4 := ⟨(code / 8) % 4, Nat.mod_lt _ (by omega)⟩
        let s8 : Fin 8 := ⟨code % 8, Nat.mod_lt _ (by omega)⟩
        if checkLeaf alo ahi blo bhi wlo whi d k s8 then some (pos + 1) else none
      else none
    else none

lemma walkCell_sound (bs : ByteArray) :
    ∀ (fuel : Nat) (pos : Nat) (alo ahi blo bhi wlo whi : ℤ) (pEnd : Nat),
      walkCell bs pos alo ahi blo bhi wlo whi fuel = some pEnd →
      ∃ t : TabBoxTree, t.Valid (boxOfI alo ahi blo bhi wlo whi)
  | 0, _, _, _, _, _, _, _, _, h => by simp [walkCell] at h
  | fuel + 1, pos, alo, ahi, blo, bhi, wlo, whi, pEnd, h => by
    unfold walkCell at h
    dsimp only at h
    split_ifs at h with hpos hA hAm hB hBm hW hWm hL hLeaf
    · cases h1 : walkCell bs (pos + 1) alo (fdiv (alo + ahi) 2) blo bhi wlo whi fuel with
      | none => rw [h1] at h; simp at h
      | some p1 =>
        rw [h1] at h
        obtain ⟨tl, htl⟩ := walkCell_sound bs fuel _ _ _ _ _ _ _ _ h1
        obtain ⟨tr, htr⟩ := walkCell_sound bs fuel _ _ _ _ _ _ _ _ h
        exact ⟨TabBoxTree.splitA (((fdiv (alo + ahi) 2 : ℤ) : ℝ) / S_real) tl tr, htl, htr⟩
    · cases h1 : walkCell bs (pos + 1) alo ahi blo (fdiv (blo + bhi) 2) wlo whi fuel with
      | none => rw [h1] at h; simp at h
      | some p1 =>
        rw [h1] at h
        obtain ⟨tl, htl⟩ := walkCell_sound bs fuel _ _ _ _ _ _ _ _ h1
        obtain ⟨tr, htr⟩ := walkCell_sound bs fuel _ _ _ _ _ _ _ _ h
        exact ⟨TabBoxTree.splitB (((fdiv (blo + bhi) 2 : ℤ) : ℝ) / S_real) tl tr, htl, htr⟩
    · cases h1 : walkCell bs (pos + 1) alo ahi blo bhi wlo (fdiv (wlo + whi) 2) fuel with
      | none => rw [h1] at h; simp at h
      | some p1 =>
        rw [h1] at h
        obtain ⟨tl, htl⟩ := walkCell_sound bs fuel _ _ _ _ _ _ _ _ h1
        obtain ⟨tr, htr⟩ := walkCell_sound bs fuel _ _ _ _ _ _ _ _ h
        exact ⟨TabBoxTree.splitW (((fdiv (wlo + whi) 2 : ℤ) : ℝ) / S_real) tl tr, htl, htr⟩
    · exact ⟨TabBoxTree.leaf _ _ _, checkLeaf_sound hLeaf⟩

/-- Check all 8,100 cells sequentially against the `TL` values extracted from `s`. -/
def checkCellsGo (bs : ByteArray) (tls : Array Nat) (pos : Nat) (idx : Nat) : Nat → Bool
  | 0 => pos == bs.size
  | rem + 1 =>
    match parseNat bs pos with
    | none => false
    | some (tl, p1) =>
      if tl != tls.getD idx 0 then false
      else if h1 : p1 < bs.size then
        if bs[p1] != 32 then false -- ' '
        else
          let p2 := p1 + 1
          let i := idx / 90
          let j := idx % 90
          let whi : ℤ := (tl : ℤ) * 2097152 -- 2^21
          if h2 : p2 < bs.size then
            if bs[p2] == 37 then -- '%' trivial
              if whi < tworLoS then
                let p3 := p2 + 1
                if h3 : p3 < bs.size then
                  if bs[p3] == 10 then checkCellsGo bs tls (p3 + 1) (idx + 1) rem else false
                else false
              else false
            else
              match walkCell bs p2 (cellLoI i) (cellHiI i) (cellLoI j) (cellHiI j) tworLoS whi 60 with
              | none => false
              | some p3 =>
                if h3 : p3 < bs.size then
                  if bs[p3] == 10 then checkCellsGo bs tls (p3 + 1) (idx + 1) rem else false
                else false
          else false
      else false

def checkTableCert (s : String) : Bool :=
  let bs := s.toUTF8
  let tls := extractTLs s
  if tls.size != 8100 then false
  else checkCellsGo bs tls 0 0 8100

private lemma checkCellsGo_sound (bs : ByteArray) (tls : Array Nat) :
    ∀ (rem : Nat) (pos : Nat) (idx : Nat),
      checkCellsGo bs tls pos idx rem = true →
      ∀ k, idx ≤ k → k < idx + rem →
        let i := k / 90
        let j := k % 90
        let whi : ℤ := ((tls.getD k 0 : Nat) : ℤ) * 2097152
        whi < tworLoS ∨
          ∃ t : TabBoxTree, t.Valid (boxOfI (cellLoI i) (cellHiI i) (cellLoI j) (cellHiI j) tworLoS whi)
  | 0, _, _, _, _, hk1, hk2 => by omega
  | rem + 1, pos, idx, h, k, hk1, hk2 => by
    unfold checkCellsGo at h
    cases hp : parseNat bs pos with
    | none => rw [hp] at h; simp at h
    | some pair =>
      rcases pair with ⟨tl, p1⟩
      rw [hp] at h
      dsimp only at h
      split_ifs at h with htl hp1 hsp hp2 htriv hwhi hp3 hnl
      · have htl_eq : tl = tls.getD idx 0 := by
          by_contra hne; exact htl (bne_iff_ne.2 hne)
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · left; subst htl_eq; exact hwhi
        · exact checkCellsGo_sound bs tls rem (p1 + 1 + 1 + 1) (idx + 1) h k hlt (by omega)
      · cases hw : walkCell bs (p1 + 1) (cellLoI (idx / 90)) (cellHiI (idx / 90))
            (cellLoI (idx % 90)) (cellHiI (idx % 90)) tworLoS ((tl : ℤ) * 2097152) 60 with
        | none => rw [hw] at h; simp at h
        | some p3 =>
          rw [hw] at h
          dsimp only at h
          split_ifs at h with hp3' hnl'
          have htl_eq : tl = tls.getD idx 0 := by
            by_contra hne; exact htl (bne_iff_ne.2 hne)
          rcases eq_or_lt_of_le hk1 with rfl | hlt
          · right; subst htl_eq; exact walkCell_sound bs 60 _ _ _ _ _ _ _ _ hw
          · exact checkCellsGo_sound bs tls rem (p3 + 1) (idx + 1) h k hlt (by omega)

/-- **Soundness of `checkTableCert`** (standard axioms only): a passing certificate proves
    `TableSound (tabDataOfCert s)`. -/
theorem checkTableCert_sound (s : String) (hok : checkTableCert s = true) :
    TableSound (tabDataOfCert s) := by
  unfold checkTableCert at hok
  dsimp only at hok
  split_ifs at hok with hsz
  apply tableSound_of_witness
  intro i j hi hj a b w ha1 ha2 hb1 hb2 hw1 hw2
  simp only [tabDataOfCert] at hi hj ha1 ha2 hb1 hb2 hw2
  have hk_lt : i * 90 + j < 8100 := by omega
  have hcell := checkCellsGo_sound s.toUTF8 (extractTLs s) 8100 0 0 hok (i * 90 + j) (Nat.zero_le _) hk_lt
  have hi_eq : (i * 90 + j) / 90 = i := by omega
  have hj_eq : (i * 90 + j) % 90 = j := by omega
  rw [hi_eq, hj_eq] at hcell
  have hS := S_real_pos
  have hwhi_eq : (((((extractTLs s).getD (i * 90 + j) 0 : Nat) : ℤ) * 2097152 : ℤ) : ℝ) / S_real =
      (((extractTLs s).getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608 := by
    simp only [S_real_eq, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]; ring
  rcases hcell with htriv | ⟨t, ht⟩
  · exfalso
    have h1 : (((((extractTLs s).getD (i * 90 + j) 0 : Nat) : ℤ) * 2097152 : ℤ) : ℝ) < (tworLoS : ℝ) := by
      exact_mod_cast htriv
    have h2 : (((extractTLs s).getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608 < (tworLoS : ℝ) / S_real := by
      rw [← hwhi_eq]; exact div_lt_div_of_pos_right h1 hS
    linarith [tworLoS_le]
  · refine t.sound _ ht a b w ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (cellLoI_le i).trans ha1
    · exact ha2.trans (le_cellHiI i)
    · exact (cellLoI_le j).trans hb1
    · exact hb2.trans (le_cellHiI j)
    · exact tworLoS_le.trans hw1
    · simpa only [boxOfI, hwhi_eq] using hw2

end FourSqExact.TableCheck
