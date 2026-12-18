/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.TableCheck

/-! # Unconditional pure-integer verifier for the N = 4 global cover certificates

Every definition and theorem in this file uses **standard axioms only**
(`[propext, Classical.choice, Quot.sound]`): it does NOT import `TableCert.lean` or `ShellCert.lean`
and contains zero `native_decide`.

* Exact binary64 box tracking (`Box64`): matches C `root_box`, `chunk_box`, `split_var`, `split_mid`.
* `rootBox64_covers_domainAt_Rd`: proves `domainAt Rd ⊆ boxOf64 rootBox64`.
* `valid_of_chunks`: assembles `2^D0` valid chunk trees into a single valid `GTree` over `rootBox64`.
* Five leaf atoms: `checkMinpair`, `checkCap`, `checkVert`, `checkTab`, `checkCollar`.
* Streaming `ByteArray` parser: `walkGlobal`, `checkChunk`, `checkChunk_sound`, `checkChunkRange`,
  `checkChunkRange_sound`. -/

namespace FourSqExact.GlobalCheck

open Real SphereTriangles SquaresN3 FourSquares Matrix Filter Topology Finset
open FourSqExact FourSqExact.Cand FourSqExact.CenterData FourSqExact.ShellCheck FourSqExact.TableCheck

/-! ### Section 1: Exact `UInt64` binary64 box tracking and `2^44` enclosures -/

@[inline] def f64Exp (u : UInt64) : Nat := ((u >>> 52) &&& 0x7ff).toNat
@[inline] def f64Mant (u : UInt64) : Nat := (u &&& 0xfffffffffffff).toNat

noncomputable def f64Val (u : UInt64) : ℝ :=
  let e := f64Exp u
  if e == 0 then 0
  else ((4503599627370496 + f64Mant u : Nat) : ℝ) * (2 : ℝ) ^ ((e : ℤ) - 1075)

@[inline] def f64ToLo44 (u : UInt64) : ℤ :=
  let e := f64Exp u
  if e == 0 then 0
  else
    let m : Nat := 4503599627370496 + f64Mant u
    if 1031 ≤ e then ((m <<< (e - 1031) : Nat) : ℤ)
    else
      let sh := 1031 - e
      if 54 ≤ sh then 0 else ((m >>> sh : Nat) : ℤ)

@[inline] def f64ToHi44 (u : UInt64) : ℤ :=
  let e := f64Exp u
  if e == 0 then 0
  else
    let m : Nat := 4503599627370496 + f64Mant u
    if 1031 ≤ e then ((m <<< (e - 1031) : Nat) : ℤ)
    else
      let sh := 1031 - e
      if 54 ≤ sh then 1
      else
        let q := m >>> sh
        if (m &&& ((1 <<< sh) - 1)) == 0 then (q : ℤ) else ((q + 1 : Nat) : ℤ)

@[inline] def f64ToIv (lo hi : UInt64) : Iv := (f64ToLo44 lo, f64ToHi44 hi)

private lemma two_pow_44_eq : ((2 : ℝ) ^ (44 : ℤ)) = S_real := by
  rw [S_real_eq]; norm_num

private lemma f64Mant_lt (u : UInt64) : f64Mant u < 4503599627370496 := by
  unfold f64Mant
  have h1 : (u &&& 0xfffffffffffff).toNat ≤ (0xfffffffffffff : UInt64).toNat := by
    rw [UInt64.toNat_and]; exact Nat.and_le_right
  have h2 : (0xfffffffffffff : UInt64).toNat = 4503599627370495 := by decide
  omega

private lemma f64Val_mul_S (u : UInt64) (he : f64Exp u ≠ 0) :
    f64Val u * S_real = ((4503599627370496 + f64Mant u : Nat) : ℝ) * (2 : ℝ) ^ ((f64Exp u : ℤ) - 1031) := by
  unfold f64Val
  have hne : (f64Exp u == 0) = false := beq_false_of_ne he
  dsimp only; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← two_pow_44_eq, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; omega

lemma f64ToLo44_le (u : UInt64) : ((f64ToLo44 u : ℤ) : ℝ) ≤ f64Val u * S_real := by
  unfold f64ToLo44
  by_cases he : f64Exp u = 0
  · simp [f64Val, he]
  · have hne : (f64Exp u == 0) = false := beq_false_of_ne he
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [f64Val_mul_S u he]
    set e := f64Exp u
    set m := 4503599627370496 + f64Mant u
    split_ifs with h1 h2
    · rw [Nat.shiftLeft_eq]
      have hcast : ((m * 2 ^ (e - 1031) : Nat) : ℝ) = (m : ℝ) * (2 : ℝ) ^ (e - 1031) := by push_cast; rfl
      rw [Int.cast_natCast, hcast]
      have hexp : ((e : ℤ) - 1031) = ((e - 1031 : Nat) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    · simp only [Int.cast_zero]; positivity
    · rw [Nat.shiftRight_eq_div_pow, Int.cast_natCast]
      have hexp : ((e : ℤ) - 1031) = -((1031 - e : Nat) : ℤ) := by omega
      rw [hexp, _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self m (2 ^ (1031 - e))

lemma le_f64ToHi44 (u : UInt64) : f64Val u * S_real ≤ ((f64ToHi44 u : ℤ) : ℝ) := by
  unfold f64ToHi44
  by_cases he : f64Exp u = 0
  · simp [f64Val, he]
  · have hne : (f64Exp u == 0) = false := beq_false_of_ne he
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [f64Val_mul_S u he]
    set e := f64Exp u
    set m := 4503599627370496 + f64Mant u
    split_ifs with h1 h2 h3
    · rw [Nat.shiftLeft_eq]
      have hcast : ((m * 2 ^ (e - 1031) : Nat) : ℝ) = (m : ℝ) * (2 : ℝ) ^ (e - 1031) := by push_cast; rfl
      rw [Int.cast_natCast, hcast]
      have hexp : ((e : ℤ) - 1031) = ((e - 1031 : Nat) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    · simp only [Int.cast_one]
      have hexp : ((e : ℤ) - 1031) = -((1031 - e : Nat) : ℤ) := by omega
      rw [hexp, _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
      have hm : m < 2 ^ 53 := by have := f64Mant_lt u; omega
      have hp : (2 : Nat) ^ 53 ≤ 2 ^ (1031 - e) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast le_trans (le_of_lt hm) hp
    · rw [Nat.shiftRight_eq_div_pow, Int.cast_natCast]
      have hexp : ((e : ℤ) - 1031) = -((1031 - e : Nat) : ℤ) := by omega
      rw [hexp, _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hrem : m % 2 ^ (1031 - e) = 0 := by
        have hb : m &&& ((1 <<< (1031 - e)) - 1) = 0 := beq_iff_eq.mp h3
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod] at hb
        exact hb
      have heq : (m / 2 ^ (1031 - e)) * 2 ^ (1031 - e) = m := by
        have := Nat.div_add_mod m (2 ^ (1031 - e))
        rw [hrem, add_zero, mul_comm] at this; exact this
      exact_mod_cast le_of_eq heq.symm
    · rw [Nat.shiftRight_eq_div_pow, Int.cast_natCast]
      have hexp : ((e : ℤ) - 1031) = -((1031 - e : Nat) : ℤ) := by omega
      rw [hexp, _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hlt : m < (m / 2 ^ (1031 - e) + 1) * 2 ^ (1031 - e) := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add (Nat.pos_of_ne_zero (by positivity))
      exact_mod_cast le_of_lt hlt

lemma f64ToIv_mem {lo hi : UInt64} {x : ℝ} (hlo : f64Val lo ≤ x) (hhi : x ≤ f64Val hi) :
    (f64ToIv lo hi).Mem x := by
  have hS := S_real_pos
  exact ⟨(f64ToLo44_le lo).trans (mul_le_mul_of_nonneg_right hlo hS.le),
         (mul_le_mul_of_nonneg_right hhi hS.le).trans (le_f64ToHi44 hi)⟩

structure Box64 where
  lo0 : UInt64
  hi0 : UInt64
  lo1 : UInt64
  hi1 : UInt64
  lo2 : UInt64
  hi2 : UInt64
  lo3 : UInt64
  hi3 : UInt64
  lo4 : UInt64
  hi4 : UInt64
  lo5 : UInt64
  hi5 : UInt64
  lo6 : UInt64
  hi6 : UInt64
  lo7 : UInt64
  hi7 : UInt64
  lo8 : UInt64
  hi8 : UInt64

@[inline] def Box64.lo (b : Box64) (v : Fin 9) : UInt64 :=
  match v.val with
  | 0 => b.lo0 | 1 => b.lo1 | 2 => b.lo2 | 3 => b.lo3 | 4 => b.lo4
  | 5 => b.lo5 | 6 => b.lo6 | 7 => b.lo7 | _ => b.lo8

@[inline] def Box64.hi (b : Box64) (v : Fin 9) : UInt64 :=
  match v.val with
  | 0 => b.hi0 | 1 => b.hi1 | 2 => b.hi2 | 3 => b.hi3 | 4 => b.hi4
  | 5 => b.hi5 | 6 => b.hi6 | 7 => b.hi7 | _ => b.hi8

@[inline] def Box64.setLo (b : Box64) (v : Fin 9) (u : UInt64) : Box64 :=
  match v.val with
  | 0 => { b with lo0 := u } | 1 => { b with lo1 := u } | 2 => { b with lo2 := u }
  | 3 => { b with lo3 := u } | 4 => { b with lo4 := u } | 5 => { b with lo5 := u }
  | 6 => { b with lo6 := u } | 7 => { b with lo7 := u } | _ => { b with lo8 := u }

@[inline] def Box64.setHi (b : Box64) (v : Fin 9) (u : UInt64) : Box64 :=
  match v.val with
  | 0 => { b with hi0 := u } | 1 => { b with hi1 := u } | 2 => { b with hi2 := u }
  | 3 => { b with hi3 := u } | 4 => { b with hi4 := u } | 5 => { b with hi5 := u }
  | 6 => { b with hi6 := u } | 7 => { b with hi7 := u } | _ => { b with hi8 := u }

noncomputable def boxOf64 (b : Box64) : Box where
  lo v := f64Val (b.lo v)
  hi v := f64Val (b.hi v)

lemma boxOf64_setHi (b : Box64) (v : Fin 9) (u : UInt64) :
    boxOf64 (b.setHi v u) = boxLower (boxOf64 b) v (f64Val u) := by
  unfold boxOf64 boxLower; congr 1
  · funext i; fin_cases v <;> fin_cases i <;> rfl
  · funext i; fin_cases v <;> fin_cases i <;> simp [Box64.setHi, Box64.hi]

lemma boxOf64_setLo (b : Box64) (v : Fin 9) (u : UInt64) :
    boxOf64 (b.setLo v u) = boxUpper (boxOf64 b) v (f64Val u) := by
  unfold boxOf64 boxUpper; congr 1
  · funext i; fin_cases v <;> fin_cases i <;> simp [Box64.setLo, Box64.lo]
  · funext i; fin_cases v <;> fin_cases i <;> rfl

@[inline] def f64Mid (a b : UInt64) : UInt64 :=
  (0.5 * Float.ofBits a + 0.5 * Float.ofBits b).toBits

@[inline] def splitVar64 (b : Box64) : Fin 9 :=
  let w0 := Float.ofBits b.hi0 - Float.ofBits b.lo0
  let w1 := Float.ofBits b.hi1 - Float.ofBits b.lo1
  let (v, best) := if w1 > w0 then ((1 : Fin 9), w1) else ((0 : Fin 9), w0)
  let w2 := Float.ofBits b.hi2 - Float.ofBits b.lo2
  let (v, best) := if w2 > best then ((2 : Fin 9), w2) else (v, best)
  let w3 := Float.ofBits b.hi3 - Float.ofBits b.lo3
  let (v, best) := if w3 > best then ((3 : Fin 9), w3) else (v, best)
  let w4 := Float.ofBits b.hi4 - Float.ofBits b.lo4
  let (v, best) := if w4 > best then ((4 : Fin 9), w4) else (v, best)
  let w5 := Float.ofBits b.hi5 - Float.ofBits b.lo5
  let (v, best) := if w5 > best then ((5 : Fin 9), w5) else (v, best)
  let w6 := Float.ofBits b.hi6 - Float.ofBits b.lo6
  let (v, best) := if w6 > best then ((6 : Fin 9), w6) else (v, best)
  let w7 := Float.ofBits b.hi7 - Float.ofBits b.lo7
  let (v, best) := if w7 > best then ((7 : Fin 9), w7) else (v, best)
  let w8 := Float.ofBits b.hi8 - Float.ofBits b.lo8
  if w8 > best then (8 : Fin 9) else v

def tworLo64  : UInt64 := 0x3ffcf2214cbd13bc
def acos3Hi64 : UInt64 := 0x3ffe91f42805715d
def hpHi64    : UInt64 := 0x3ff921fb54442d1a
def piHi64    : UInt64 := 0x400921fb54442d19
def tpHi64    : UInt64 := 0x401921fb54442d1a

def rootBox64 : Box64 where
  lo0 := tworLo64
  hi0 := acos3Hi64
  lo1 := 0
  hi1 := hpHi64
  lo2 := 0
  hi2 := hpHi64
  lo3 := tworLo64
  hi3 := piHi64
  lo4 := 0
  hi4 := piHi64
  lo5 := 0
  hi5 := hpHi64
  lo6 := tworLo64
  hi6 := piHi64
  lo7 := 0
  hi7 := tpHi64
  lo8 := 0
  hi8 := hpHi64

def chunkBox64Go (b : Box64) : Nat → Nat → Box64
  | 0, _ => b
  | l + 1, k =>
    let v := splitVar64 b
    let m := f64Mid (b.lo v) (b.hi v)
    if ((k >>> l) &&& 1) == 1 then chunkBox64Go (b.setLo v m) l k
    else chunkBox64Go (b.setHi v m) l k

def chunkBox64 (D0 k : Nat) : Box64 := chunkBox64Go rootBox64 D0 k

private lemma chunkBox64Go_mod (b : Box64) : ∀ (d k : Nat),
    chunkBox64Go b d (k % 2 ^ d) = chunkBox64Go b d k
  | 0, _ => rfl
  | l + 1, k => by
    simp only [chunkBox64Go]
    have hbit : ((k % 2 ^ (l + 1)) >>> l) &&& 1 = (k >>> l) &&& 1 := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have h1 : k % 2 ^ (l + 1) / 2 ^ l = (k / 2 ^ l) % 2 := by
        rw [Nat.pow_succ, mul_comm (2 ^ l) 2, Nat.mod_mul_left_div_self]
      rw [h1, Nat.mod_mod]
    rw [hbit]
    have hmod : (k % 2 ^ (l + 1)) % 2 ^ l = k % 2 ^ l :=
      Nat.mod_mod_of_dvd k ⟨2, by rw [Nat.pow_succ, mul_comm]⟩
    split_ifs
    · rw [← chunkBox64Go_mod _ l (k % 2 ^ (l + 1)), hmod, chunkBox64Go_mod]
    · rw [← chunkBox64Go_mod _ l (k % 2 ^ (l + 1)), hmod, chunkBox64Go_mod]

lemma valid_of_chunksGo (T : TabData) : ∀ (d : Nat) (b : Box64),
    (∀ k < 2 ^ d, ∃ gt : GTree, gt.Valid T (boxOf64 (chunkBox64Go b d k))) →
    ∃ gt : GTree, gt.Valid T (boxOf64 b)
  | 0, b, h => h 0 (by omega)
  | l + 1, b, h => by
    let v := splitVar64 b
    let m := f64Mid (b.lo v) (b.hi v)
    have hL : ∀ k < 2 ^ l, ∃ gt : GTree, gt.Valid T (boxOf64 (chunkBox64Go (b.setHi v m) l k)) := by
      intro k hk
      have hk' : k < 2 ^ (l + 1) := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega))
      have hbit : (k >>> l) &&& 1 = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hk]; rfl
      have hstep : chunkBox64Go b (l + 1) k = chunkBox64Go (b.setHi v m) l k := by
        simp [chunkBox64Go, v, m, hbit]
      rw [← hstep]; exact h k hk'
    have hR : ∀ k < 2 ^ l, ∃ gt : GTree, gt.Valid T (boxOf64 (chunkBox64Go (b.setLo v m) l k)) := by
      intro k hk
      have hk' : 2 ^ l + k < 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
      have hbit : ((2 ^ l + k) >>> l) &&& 1 = 1 := by
        rw [Nat.shiftRight_eq_div_pow]
        have hd : (2 ^ l + k) / 2 ^ l = 1 := by
          rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hk]
        rw [hd]; rfl
      have hstep : chunkBox64Go b (l + 1) (2 ^ l + k) = chunkBox64Go (b.setLo v m) l k := by
        simp only [chunkBox64Go, v, m, hbit, beq_self_eq_true, ↓reduceIte]
        rw [← chunkBox64Go_mod _ l (2 ^ l + k), Nat.add_mod_left, Nat.mod_eq_of_lt hk]
      rw [← hstep]; exact h (2 ^ l + k) hk'
    obtain ⟨gtL, hgtL⟩ := valid_of_chunksGo T l (b.setHi v m) hL
    obtain ⟨gtR, hgtR⟩ := valid_of_chunksGo T l (b.setLo v m) hR
    refine ⟨GTree.node v (f64Val m) gtL gtR, ?_, ?_⟩
    · rwa [← boxOf64_setHi]
    · rwa [← boxOf64_setLo]

theorem valid_of_chunks (T : TabData) (D0 : Nat)
    (h : ∀ k < 2 ^ D0, ∃ gt : GTree, gt.Valid T (boxOf64 (chunkBox64 D0 k))) :
    ∃ gt : GTree, gt.Valid T (boxOf64 rootBox64) :=
  valid_of_chunksGo T D0 rootBox64 h

/-! ### Section 2: `rootBox64` covers `domainAt Rd` and verified constants -/

private lemma arctan_series_bounds {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (m : ℕ) :
    (∑ i ∈ range (2 * m), (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤ arctan c ∧
    arctan c ≤ (∑ i ∈ range (2 * m + 1), (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
  have hs := Real.hasSum_arctan (x := c) (by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1)
  set f : ℕ → ℝ := fun n => c ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) with hf
  have hfa : Antitone f := by
    apply antitone_nat_of_succ_le; intro n; simp only [hf]
    have hp : 0 ≤ c ^ (2 * n + 1) := pow_nonneg hc0 _
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have e : c ^ (2 * (n + 1) + 1) = c ^ (2 * n + 1) * c ^ 2 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hc2 hp]
  have hfl : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 (arctan c)) := by
    have e : (fun n => ∑ i ∈ range n, (-1) ^ i * f i) =
        fun n => ∑ i ∈ range n, (-1) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
      funext n; congr 1; funext i; simp only [hf]; ring
    rw [e]; exact hs.tendsto_sum_nat
  have h1 := hfa.alternating_series_le_tendsto hfl m
  have h2 := hfa.tendsto_le_alternating_series hfl m
  have hrew : ∀ n, (∑ i ∈ range n, (-1) ^ i * f i) =
      ∑ i ∈ range n, (-1) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
    intro n; congr 1; funext i; simp only [hf]; ring
  rw [hrew] at h1 h2; exact ⟨h1, h2⟩

private lemma machin_pi_div_four : π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239) := by
  have h1 : arctan (1 / 5) + arctan (1 / 5) = arctan ((1 / 5 + 1 / 5) / (1 - 1 / 5 * (1 / 5))) :=
    arctan_add (by norm_num)
  have h1' : 2 * arctan (1 / 5) = arctan (5 / 12) := by
    have : (1 / 5 + 1 / 5 : ℝ) / (1 - 1 / 5 * (1 / 5)) = 5 / 12 := by norm_num
    rw [this] at h1; linarith
  have h2 : arctan (5 / 12) + arctan (5 / 12) =
      arctan ((5 / 12 + 5 / 12) / (1 - 5 / 12 * (5 / 12))) := arctan_add (by norm_num)
  have h2' : 4 * arctan (1 / 5) = arctan (120 / 119) := by
    have : (5 / 12 + 5 / 12 : ℝ) / (1 - 5 / 12 * (5 / 12)) = 120 / 119 := by norm_num
    rw [this] at h2; linarith
  have h3 : arctan 1 + arctan (1 / 239) = arctan ((1 + 1 / 239) / (1 - 1 * (1 / 239))) :=
    arctan_add (by norm_num)
  have h3' : π / 4 + arctan (1 / 239) = arctan (120 / 119) := by
    have : (1 + 1 / 239 : ℝ) / (1 - 1 * (1 / 239)) = 120 / 119 := by norm_num
    rw [this, arctan_one] at h3; exact h3
  linarith

private lemma pi_bounds_20 :
    (3141592653589793230 / 1000000000000000000 : ℝ) ≤ π ∧
    π ≤ (3141592653589793245 / 1000000000000000000 : ℝ) := by
  obtain ⟨h5lo, h5hi⟩ := arctan_series_bounds (c := 1 / 5) (by norm_num) (by norm_num) 7
  obtain ⟨h239lo, h239hi⟩ := arctan_series_bounds (c := 1 / 239) (by norm_num) (by norm_num) 3
  have hm := machin_pi_div_four
  have h5lo' : (19739555984988075836 / 100000000000000000000 : ℝ) ≤ arctan (1 / 5) :=
    le_trans (by norm_num [Finset.sum_range_succ]) h5lo
  have h5hi' : arctan (1 / 5) ≤ (19739555984988075838 / 100000000000000000000 : ℝ) :=
    le_trans h5hi (by norm_num [Finset.sum_range_succ])
  have h239lo' : (418407600207472386 / 100000000000000000000 : ℝ) ≤ arctan (1 / 239) :=
    le_trans (by norm_num [Finset.sum_range_succ]) h239lo
  have h239hi' : arctan (1 / 239) ≤ (418407600207472387 / 100000000000000000000 : ℝ) :=
    le_trans h239hi (by norm_num [Finset.sum_range_succ])
  constructor <;> linarith

private lemma f64Val_tworLo64 : f64Val tworLo64 = 2036881045800175 / 2 ^ 50 := by
  unfold f64Val tworLo64 f64Exp f64Mant; norm_num
private lemma f64Val_acos3Hi64 : f64Val acos3Hi64 = 8604727130812765 / 2 ^ 52 := by
  unfold f64Val acos3Hi64 f64Exp f64Mant; norm_num
private lemma f64Val_hpHi64 : f64Val hpHi64 = 3537118876014221 / 2 ^ 51 := by
  unfold f64Val hpHi64 f64Exp f64Mant; norm_num
private lemma f64Val_piHi64 : f64Val piHi64 = 7074237752028441 / 2 ^ 51 := by
  unfold f64Val piHi64 f64Exp f64Mant; norm_num
private lemma f64Val_tpHi64 : f64Val tpHi64 = 3537118876014221 / 2 ^ 49 := by
  unfold f64Val tpHi64 f64Exp f64Mant; norm_num

private lemma pi_le_piHi64 : π ≤ f64Val piHi64 := by rw [f64Val_piHi64]; linarith [pi_bounds_20.2]
private lemma pi_div_two_le_hpHi64 : π / 2 ≤ f64Val hpHi64 := by rw [f64Val_hpHi64]; linarith [pi_bounds_20.2]
private lemma two_pi_le_tpHi64 : 2 * π ≤ f64Val tpHi64 := by rw [f64Val_tpHi64]; linarith [pi_bounds_20.2]

private lemma nonneg_of_deriv_nonneg' {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; exact hp x (interior_subset hx))
  exact h0.trans (hmono (Set.mem_Ici.2 le_rfl) ht ht)

private lemma taylor14_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
      t ^ 12 / 479001600 - t ^ 14 / 87178291200 ≤ cos t := by
  have h := nonneg_of_deriv_nonneg'
    (f := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200))
    (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800) - sin x)
    (by simp)
    (fun x => by
      have h1 := (hasDerivAt_cos x).sub
        ((((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add
          ((hasDerivAt_pow 12 x).div_const 479001600)).sub ((hasDerivAt_pow 14 x).div_const 87178291200))
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [sin_le_taylor13 hx]) t ht
  linarith

private lemma taylor15_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 +
      t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 ≤ sin t := by
  have h := nonneg_of_deriv_nonneg'
    (f := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000))
    (f' := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200))
    (by simp)
    (fun x => by
      have h1 := (hasDerivAt_sin x).sub
        ((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
          ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add
          ((hasDerivAt_pow 13 x).div_const 6227020800)).sub ((hasDerivAt_pow 15 x).div_const 1307674368000))
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [taylor14_le_cos hx]) t ht
  linarith

private lemma cos_le_taylor16 {t : ℝ} (ht : 0 ≤ t) :
    cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
      t ^ 12 / 479001600 - t ^ 14 / 87178291200 + t ^ 16 / 20922789888000 := by
  have h := nonneg_of_deriv_nonneg'
    (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000) - cos x)
    (f' := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000))
    (by simp)
    (fun x => by
      have h1 := (((((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add
        ((hasDerivAt_pow 12 x).div_const 479001600)).sub ((hasDerivAt_pow 14 x).div_const 87178291200)).add
        ((hasDerivAt_pow 16 x).div_const 20922789888000)).sub (hasDerivAt_cos x)
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [taylor15_le_sin hx]) t ht
  linarith

private lemma sin_le_taylor17 {t : ℝ} (ht : 0 ≤ t) :
    sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 +
      t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 + t ^ 17 / 355687428096000 := by
  have h := nonneg_of_deriv_nonneg'
    (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
      x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000) - sin x)
    (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000) - cos x)
    (by simp)
    (fun x => by
      have h1 := (((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add
        ((hasDerivAt_pow 13 x).div_const 6227020800)).sub ((hasDerivAt_pow 15 x).div_const 1307674368000)).add
        ((hasDerivAt_pow 17 x).div_const 355687428096000)).sub (hasDerivAt_sin x)
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [cos_le_taylor16 hx]) t ht
  linarith

private lemma arccos_neg_one_third_le_acos3Hi64 : arccos (-1 / 3) ≤ f64Val acos3Hi64 := by
  have hpi := pi_bounds_20; have ha := f64Val_acos3Hi64
  set z0 : ℝ := 8604727130812765 / 2 ^ 52 - 3141592653589793245 / 2000000000000000000
  have hz0_le : z0 ≤ f64Val acos3Hi64 - π / 2 := by rw [ha]; linarith [hpi.2]
  have hs0 : (1 / 3 : ℝ) < sin z0 := by
    have hsb := taylor15_le_sin (t := z0) (by simp only [z0]; norm_num)
    have hnum : (1 / 3 : ℝ) < z0 - z0 ^ 3 / 6 + z0 ^ 5 / 120 - z0 ^ 7 / 5040 + z0 ^ 9 / 362880 -
        z0 ^ 11 / 39916800 + z0 ^ 13 / 6227020800 - z0 ^ 15 / 1307674368000 := by
      simp only [z0]; norm_num
    linarith
  have hsin_mono : sin z0 ≤ sin (f64Val acos3Hi64 - π / 2) :=
    sin_le_sin_of_le_of_le_pi_div_two (by simp only [z0]; linarith [pi_pos]) (by rw [ha]; linarith [hpi.1]) hz0_le
  have hcos : cos (f64Val acos3Hi64) = -sin (f64Val acos3Hi64 - π / 2) := by
    rw [← cos_add_pi_div_two, show f64Val acos3Hi64 - π / 2 + π / 2 = f64Val acos3Hi64 by ring]
  have hcos_lt : cos (f64Val acos3Hi64) < -1 / 3 := by linarith
  by_contra h
  have hlt : f64Val acos3Hi64 < arccos (-1 / 3) := lt_of_not_ge h
  have hcos_arccos : cos (arccos (-1 / 3)) = -1 / 3 := cos_arccos (by norm_num) (by norm_num)
  have hmono := cos_lt_cos_of_nonneg_of_le_pi (by rw [ha]; norm_num) (arccos_le_pi _) hlt
  linarith

private lemma cos2r_hi_20 :
    cos (2 * rOf Rd) < (-415295177539356 / 1759218604441600 : ℝ) := by
  have hpi := pi_bounds_20
  set u0 : ℝ := 3141592653589793245 / 2000000000000000000 - 4789308093465276 / 2 ^ 52
  have hu_le : π / 2 - Rd ≤ u0 := by unfold Rd; linarith [hpi.2]
  have hu_nn : 0 ≤ π / 2 - Rd := by unfold Rd; linarith [hpi.1]
  have hcosRd_le : cos Rd ≤ sin u0 := by
    rw [← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by simp only [u0]; linarith [hpi.1]) hu_le
  have hsinRd_ge : cos u0 ≤ sin Rd := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hu_nn (by simp only [u0]; linarith [hpi.1]) hu_le
  have hsu0 : sin u0 ≤ (48586827184404886 / 100000000000000000 : ℝ) := by
    have hsb := sin_le_taylor17 (t := u0) (by simp only [u0]; norm_num)
    have hnum : u0 - u0 ^ 3 / 6 + u0 ^ 5 / 120 - u0 ^ 7 / 5040 + u0 ^ 9 / 362880 -
        u0 ^ 11 / 39916800 + u0 ^ 13 / 6227020800 - u0 ^ 15 / 1307674368000 +
        u0 ^ 17 / 355687428096000 ≤ 48586827184404886 / 100000000000000000 := by
      simp only [u0]; norm_num
    linarith
  have hcu0 : (87403204884905525 / 100000000000000000 : ℝ) ≤ cos u0 := by
    have hcb := taylor14_le_cos (t := u0) (by simp only [u0]; norm_num)
    have hnum : (87403204884905525 / 100000000000000000 : ℝ) ≤
        1 - u0 ^ 2 / 2 + u0 ^ 4 / 24 - u0 ^ 6 / 720 + u0 ^ 8 / 40320 -
        u0 ^ 10 / 3628800 + u0 ^ 12 / 479001600 - u0 ^ 14 / 87178291200 := by
      simp only [u0]; norm_num
    linarith
  have hc_hi : cos Rd ≤ 48586827184404886 / 100000000000000000 := hcosRd_le.trans hsu0
  have hs_lo : 87403204884905525 / 100000000000000000 ≤ sin Rd := hcu0.trans hsinRd_ge
  have hc_pos : 0 < cos Rd := cosRd_pos
  have hcos2r : cos (2 * rOf Rd) = (2 * cos Rd ^ 2 - sin Rd ^ 2) / (2 * cos Rd ^ 2 + sin Rd ^ 2) := by
    rw [cos2r_eq, tan_eq_sin_div_cos Rd, div_pow]
    have hne : cos Rd ^ 2 ≠ 0 := by positivity
    have hd : 0 < 2 * cos Rd ^ 2 + sin Rd ^ 2 := by positivity
    field_simp
  have hc2 : cos Rd ^ 2 ≤ (48586827184404886 / 100000000000000000 : ℝ) ^ 2 := by nlinarith
  have hs2 : (87403204884905525 / 100000000000000000 : ℝ) ^ 2 ≤ sin Rd ^ 2 := by nlinarith
  rw [hcos2r, div_lt_iff₀ (by positivity)]
  have hc3 := mul_le_mul_of_nonneg_left hc2 (by norm_num : (0 : ℝ) ≤ 2 + 2 * (415295177539356 / 1759218604441600))
  have hs3 := mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 1 - 415295177539356 / 1759218604441600)
  have hnum : (2 + 2 * (415295177539356 / 1759218604441600 : ℝ)) *
      (48586827184404886 / 100000000000000000 : ℝ) ^ 2 <
      (1 - 415295177539356 / 1759218604441600) *
      (87403204884905525 / 100000000000000000 : ℝ) ^ 2 := by norm_num
  linarith only [hc3, hs3, hnum]

private lemma tworLo64_le_two_rOf_Rd : f64Val tworLo64 ≤ 2 * rOf Rd := by
  have hpi := pi_bounds_20; have ht := f64Val_tworLo64
  set w0 : ℝ := 2036881045800175 / 2 ^ 50 - 3141592653589793230 / 2000000000000000000
  have hw_le : f64Val tworLo64 - π / 2 ≤ w0 := by rw [ht]; linarith [hpi.1]
  have hsin_le : sin (f64Val tworLo64 - π / 2) ≤ sin w0 :=
    sin_le_sin_of_le_of_le_pi_div_two (by rw [ht]; linarith [hpi.2]) (by simp only [w0]; linarith [hpi.1]) hw_le
  have hsw0 : sin w0 < (415295177539356 / 1759218604441600 : ℝ) := by
    have hsb := sin_le_taylor13 (t := w0) (by simp only [w0]; norm_num)
    have hnum : w0 - w0 ^ 3 / 6 + w0 ^ 5 / 120 - w0 ^ 7 / 5040 + w0 ^ 9 / 362880 -
        w0 ^ 11 / 39916800 + w0 ^ 13 / 6227020800 < 415295177539356 / 1759218604441600 := by
      simp only [w0]; norm_num
    linarith
  have hcos_tw : cos (f64Val tworLo64) = -sin (f64Val tworLo64 - π / 2) := by
    rw [← cos_add_pi_div_two, show f64Val tworLo64 - π / 2 + π / 2 = f64Val tworLo64 by ring]
  have hlt_cos : cos (2 * rOf Rd) < cos (f64Val tworLo64) := by linarith [cos2r_hi_20]
  by_contra h
  have hlt : 2 * rOf Rd < f64Val tworLo64 := lt_of_not_ge h
  have hmono := cos_lt_cos_of_nonneg_of_le_pi
    (by have := rOf_nonneg Rd_pos Rd_lt_half_pi; linarith) (by rw [ht]; linarith [hpi.1]) hlt
  linarith

theorem rootBox64_covers_domainAt_Rd :
    ∀ x, (domainAt Rd).Mem x → (boxOf64 rootBox64).Mem x := by
  intro x hx i; have hi := hx i
  have h0 : f64Val 0 = 0 := by unfold f64Val f64Exp; rfl
  fin_cases i
  · exact ⟨tworLo64_le_two_rOf_Rd.trans hi.1, hi.2.trans arccos_neg_one_third_le_acos3Hi64⟩
  · exact ⟨by simpa [boxOf64, rootBox64, Box64.lo, domainAt, h0] using hi.1, (show x 1 ≤ π / 2 from hi.2).trans pi_div_two_le_hpHi64⟩
  · exact ⟨by simpa [boxOf64, rootBox64, Box64.lo, domainAt, h0] using hi.1, (show x 2 ≤ π / 2 from hi.2).trans pi_div_two_le_hpHi64⟩
  · exact ⟨tworLo64_le_two_rOf_Rd.trans hi.1, (show x 3 ≤ π from hi.2).trans pi_le_piHi64⟩
  · exact ⟨by simpa [boxOf64, rootBox64, Box64.lo, domainAt, h0] using hi.1, (show x 4 ≤ π from hi.2).trans pi_le_piHi64⟩
  · exact ⟨by simpa [boxOf64, rootBox64, Box64.lo, domainAt, h0] using hi.1, (show x 5 ≤ π / 2 from hi.2).trans pi_div_two_le_hpHi64⟩
  · exact ⟨tworLo64_le_two_rOf_Rd.trans hi.1, (show x 6 ≤ π from hi.2).trans pi_le_piHi64⟩
  · exact ⟨by simpa [boxOf64, rootBox64, Box64.lo, domainAt, h0] using hi.1, (show x 7 ≤ 2 * π from hi.2).trans two_pi_le_tpHi64⟩
  · exact ⟨by simpa [boxOf64, rootBox64, Box64.lo, domainAt, h0] using hi.1, (show x 8 ≤ π / 2 from hi.2).trans pi_div_two_le_hpHi64⟩

def cos2rHiS : ℤ := -4152951775393
lemma cos2rHiS_bound : cos (2 * rOf Rd) * S_real ≤ (cos2rHiS : ℝ) := by
  have h := cos2r_hi_20; simp only [cos2rHiS, S_real_eq]; push_cast; linarith

def rhoCSqLo : ℤ := 395824185999
lemma rhoCSqLo_bound : (rhoCSqLo : ℝ) ≤ rhoC ^ 2 * S_real := by
  simp only [rhoCSqLo, rhoC, S_real_eq]; norm_num

/-! ### Section 3: Interval arithmetic extensions (`iabs`, `idivPos`, `imm`, `atanIv`, `atan2Iv`) -/

@[inline] def iabs (a : Iv) : Iv :=
  if 0 ≤ a.1 then a else if a.2 ≤ 0 then (-a.2, -a.1) else (0, max (-a.1) a.2)

lemma iabs_mem {a : Iv} {x : ℝ} (ha : a.Mem x) : (iabs a).Mem |x| := by
  have hS := S_real_pos; unfold iabs
  split_ifs with h1 h2
  · have hx : 0 ≤ x := nonneg_of_mul_nonneg_left ((Int.cast_nonneg h1).trans ha.1) hS
    rwa [abs_of_nonneg hx]
  · have hx : x ≤ 0 := nonpos_of_mul_nonpos_left (ha.2.trans (Int.cast_nonpos.2 h2)) hS
    rw [abs_of_nonpos hx]; exact ineg_mem ha
  · refine ⟨by simp only [Int.cast_zero]; exact mul_nonneg (abs_nonneg x) hS.le, ?_⟩
    rw [← abs_of_pos hS, ← abs_mul, abs_le]
    have hm1 : (-a.1 : ℝ) ≤ (max (-a.1) a.2 : ℤ) := by exact_mod_cast le_max_left (-a.1) a.2
    have hm2 : (a.2 : ℝ) ≤ (max (-a.1) a.2 : ℤ) := by exact_mod_cast le_max_right (-a.1) a.2
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

@[inline] def idivPos (a b : Iv) : Iv :=
  let lo := if 0 ≤ a.1 then fdiv (a.1 * S_int) b.2 else fdiv (a.1 * S_int) b.1
  let hi := if 0 ≤ a.2 then cdiv (a.2 * S_int) b.1 else cdiv (a.2 * S_int) b.2
  (lo, hi)

lemma idivPos_mem {a b : Iv} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) (hb0 : 0 < b.1) :
    (idivPos a b).Mem (x / y) := by
  have hS := S_real_pos
  have hb1 : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hb0
  have hb2 : (0 : ℝ) < (b.2 : ℝ) := lt_of_lt_of_le hb1 (hb.1.trans hb.2)
  have hb2_int : (0 : ℤ) < b.2 := by exact_mod_cast hb2
  have hy : 0 < y := pos_of_mul_pos_left (lt_of_lt_of_le hb1 hb.1) hS.le
  unfold idivPos; constructor
  · show ((if 0 ≤ a.1 then fdiv (a.1 * S_int) b.2 else fdiv (a.1 * S_int) b.1 : ℤ) : ℝ) ≤ (x / y) * S_real
    rw [div_mul_eq_mul_div, le_div_iff₀ hy]
    split_ifs with ha1
    · have hf := fdiv_mul_le (a.1 * S_int) hb2_int
      have hfn : (0 : ℤ) ≤ fdiv (a.1 * S_int) b.2 := Int.ediv_nonneg (mul_nonneg ha1 S_int_pos.le) hb2_int.le
      have h1 := mul_le_mul_of_nonneg_left hb.2 (show (0 : ℝ) ≤ (fdiv (a.1 * S_int) b.2 : ℤ) by exact_mod_cast hfn)
      have h2 : ((fdiv (a.1 * S_int) b.2 : ℤ) : ℝ) * (b.2 : ℝ) ≤ (a.1 : ℝ) * S_real := by simpa [Int.cast_mul, S_real] using hf
      have h3 := mul_le_mul_of_nonneg_right ha.1 hS.le; nlinarith
    · have hf := fdiv_mul_le (a.1 * S_int) hb0
      have ha1R : (a.1 : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha1)
      have h2 : ((fdiv (a.1 * S_int) b.1 : ℤ) : ℝ) * (b.1 : ℝ) ≤ (a.1 : ℝ) * S_real := by simpa [Int.cast_mul, S_real] using hf
      have hfn : ((fdiv (a.1 * S_int) b.1 : ℤ) : ℝ) ≤ 0 := by nlinarith
      have h1 := mul_le_mul_of_nonpos_left hb.1 hfn
      have h3 := mul_le_mul_of_nonneg_right ha.1 hS.le; nlinarith
  · show (x / y) * S_real ≤ ((if 0 ≤ a.2 then cdiv (a.2 * S_int) b.1 else cdiv (a.2 * S_int) b.2 : ℤ) : ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ hy]
    split_ifs with ha2
    · have hc := le_cdiv_mul (a.2 * S_int) hb0
      have ha2R : (0 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast ha2
      have h2 : (a.2 : ℝ) * S_real ≤ ((cdiv (a.2 * S_int) b.1 : ℤ) : ℝ) * (b.1 : ℝ) := by simpa [Int.cast_mul, S_real] using hc
      have hcn : (0 : ℝ) ≤ ((cdiv (a.2 * S_int) b.1 : ℤ) : ℝ) := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right ha.2 hS.le
      have h3 := mul_le_mul_of_nonneg_left hb.1 hcn; nlinarith
    · have hc := le_cdiv_mul (a.2 * S_int) hb2_int
      have hle : cdiv (a.2 * S_int) b.2 ≤ 0 := by
        unfold cdiv
        have ha2' : a.2 < 0 := lt_of_not_ge ha2
        have hneg : 0 ≤ -(a.2 * S_int) := by nlinarith [S_int_pos]
        exact neg_nonpos.2 (Int.ediv_nonneg hneg hb2_int.le)
      have hcn : ((cdiv (a.2 * S_int) b.2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
      have h1 := mul_le_mul_of_nonneg_right ha.2 hS.le
      have h2 : (a.2 : ℝ) * S_real ≤ ((cdiv (a.2 * S_int) b.2 : ℤ) : ℝ) * (b.2 : ℝ) := by simpa [Int.cast_mul, S_real] using hc
      have h3 := mul_le_mul_of_nonpos_left hb.2 hcn; nlinarith

@[inline] def iscaleZ (c : ℤ) (a : Iv) : Iv :=
  if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

lemma iscaleZ_mem (c : ℤ) {a : Iv} {x : ℝ} (ha : a.Mem x) :
    (iscaleZ c a).Mem ((c : ℝ) * x) := by
  unfold iscaleZ; split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [Iv.Mem, Int.cast_mul]; exact ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
  · have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    simp only [Iv.Mem, Int.cast_mul]; exact ⟨by nlinarith [ha.2], by nlinarith [ha.1]⟩

@[inline] def imm (A B : Iv33) : Iv33 :=
  let Bt := imT B
  ((idot A.1 Bt.1, idot A.1 Bt.2.1, idot A.1 Bt.2.2),
   (idot A.2.1 Bt.1, idot A.2.1 Bt.2.1, idot A.2.1 Bt.2.2),
   (idot A.2.2 Bt.1, idot A.2.2 Bt.2.1, idot A.2.2 Bt.2.2))

lemma imm_mem {A B : Iv33} {M N : M3} (hA : A.Mem M) (hB : B.Mem N) :
    (imm A B).Mem (M * N) := by
  have hBt := imT_mem hB
  have hA0 : A.1.Mem (fun k => M 0 k) := ⟨hA.1, hA.2.1, hA.2.2.1⟩
  have hA1 : A.2.1.Mem (fun k => M 1 k) := ⟨hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1⟩
  have hA2 : A.2.2.Mem (fun k => M 2 k) := ⟨hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2⟩
  have hB0 : (imT B).1.Mem (fun k => Nᵀ 0 k) := ⟨hBt.1, hBt.2.1, hBt.2.2.1⟩
  have hB1 : (imT B).2.1.Mem (fun k => Nᵀ 1 k) := ⟨hBt.2.2.2.1, hBt.2.2.2.2.1, hBt.2.2.2.2.2.1⟩
  have hB2 : (imT B).2.2.Mem (fun k => Nᵀ 2 k) := ⟨hBt.2.2.2.2.2.2.1, hBt.2.2.2.2.2.2.2.1, hBt.2.2.2.2.2.2.2.2⟩
  have hdot : ∀ (i j : Fin 3) (r c : Iv3), r.Mem (fun k => M i k) → c.Mem (fun k => Nᵀ j k) →
      (idot r c).Mem ((M * N) i j) := by
    intro i j r c hr hc; convert idot_mem hr hc using 1
    simp [Matrix.mul_apply, dot, Fin.sum_univ_three]
  exact ⟨hdot 0 0 _ _ hA0 hB0, hdot 0 1 _ _ hA0 hB1, hdot 0 2 _ _ hA0 hB2,
         hdot 1 0 _ _ hA1 hB0, hdot 1 1 _ _ hA1 hB1, hdot 1 2 _ _ hA1 hB2,
         hdot 2 0 _ _ hA2 hB0, hdot 2 1 _ _ hA2 hB1, hdot 2 2 _ _ hA2 hB2⟩

@[inline] def iv0 : Iv := (0, 0)
@[inline] def iv1 : Iv := (S_int, S_int)
lemma iv0_mem : iv0.Mem 0 := by simp [Iv.Mem, iv0]
lemma iv1_mem : iv1.Mem 1 := by simp [Iv.Mem, iv1, S_real]

def piIv : Iv := (55267482437722, 55267482437723)

lemma piIv_mem : piIv.Mem π := by
  have h := pi_bounds_20; simp only [Iv.Mem, piIv, S_real_eq]; push_cast; constructor <;> linarith [h.1, h.2]

/-! ### Section 3b: Exact monotonicity-based `cos` / `sin` enclosures for wide global boxes -/

def scPt (a : ℤ) : Iv × Iv :=
  let q := fdiv a piHalfIv.1
  let u := isub (a, a) (iscaleZ q piHalfIv)
  let cs := scIv u
  let r := q.emod 4
  if r == 0 then cs
  else if r == 1 then (ineg cs.2, cs.1)
  else if r == 2 then (ineg cs.1, ineg cs.2)
  else (cs.2, ineg cs.1)

lemma scPt_mem (a : ℤ) :
    (scPt a).1.Mem (cos ((a : ℝ) / S_real)) ∧ (scPt a).2.Mem (sin ((a : ℝ) / S_real)) := by
  unfold scPt
  have hS := S_real_pos
  set q := fdiv a piHalfIv.1
  set x := (a : ℝ) / S_real
  have ha : Iv.Mem (a, a) x := by
    simp only [Iv.Mem, x]; rw [div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩
  have hu := isub_mem ha (iscaleZ_mem q piHalfIv_mem)
  obtain ⟨hc, hs⟩ := scIv_mem hu
  set r := x - (q : ℝ) * (π / 2)
  have hq_div : q = 4 * (q / 4) + q.emod 4 := by
    change q = 4 * (q / 4) + q % 4; linarith [Int.mul_ediv_add_emod q 4]
  have hrem_nn : 0 ≤ q.emod 4 := Int.emod_nonneg q (by decide)
  have hrem_lt : q.emod 4 < 4 := Int.emod_lt_of_pos q (by decide)
  have hx_eq : x = r + (q.emod 4 : ℝ) * (π / 2) + ((q / 4 : ℤ) : ℝ) * (2 * π) := by
    have hqR : (q : ℝ) = 4 * ((q / 4 : ℤ) : ℝ) + (q.emod 4 : ℝ) := by exact_mod_cast hq_div
    simp only [r]; rw [hqR]; ring
  rw [hx_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  dsimp only; split_ifs with h0 h1 h2
  · have hr0 : q.emod 4 = 0 := beq_iff_eq.mp h0
    rw [hr0]; simp [hc, hs]
  · have hr1 : q.emod 4 = 1 := beq_iff_eq.mp h1
    rw [hr1]; simp only [Int.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨ineg_mem hs, hc⟩
  · have hr2 : q.emod 4 = 2 := beq_iff_eq.mp h2
    rw [hr2]
    have h2eq : r + ((2 : ℤ) : ℝ) * (π / 2) = r + π := by norm_num; ring
    rw [h2eq, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨ineg_mem hc, ineg_mem hs⟩
  · have hr3 : q.emod 4 = 3 := by
      have hn0 : q.emod 4 ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      have hn1 : q.emod 4 ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
      have hn2 : q.emod 4 ≠ 2 := fun h => h2 (beq_iff_eq.mpr h)
      omega
    rw [hr3]
    have h3eq : r + ((3 : ℤ) : ℝ) * (π / 2) = (r + π) + π / 2 := by norm_num; ring
    rw [h3eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi, neg_neg]
    exact ⟨hs, ineg_mem hc⟩

private def ivMeetsMulPi (t : Iv) (m : ℤ) : Bool :=
  let mp := iscaleZ m piIv
  decide (t.1 ≤ mp.2) && decide (mp.1 ≤ t.2)

private lemma ivMeetsMulPi_of_mem {t : Iv} {m : ℤ} (h : t.Mem ((m : ℝ) * π)) :
    ivMeetsMulPi t m = true := by
  unfold ivMeetsMulPi
  have hmp := iscaleZ_mem m piIv_mem
  have h1 : (t.1 : ℝ) ≤ ((iscaleZ m piIv).2 : ℝ) := h.1.trans hmp.2
  have h2 : ((iscaleZ m piIv).1 : ℝ) ≤ (t.2 : ℝ) := hmp.1.trans h.2
  have h1' : t.1 ≤ (iscaleZ m piIv).2 := by exact_mod_cast h1
  have h2' : (iscaleZ m piIv).1 ≤ t.2 := by exact_mod_cast h2
  simp [h1', h2']

private lemma cos_antitone_on_even_pi (k : ℤ) {u v : ℝ}
    (hu : (2 * k : ℝ) * π ≤ u) (huv : u ≤ v) (hv : v ≤ (2 * k + 1 : ℝ) * π) :
    cos v ≤ cos u := by
  have h1 : cos u = cos (u - (k : ℝ) * (2 * π)) := by
    rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, Real.cos_add_int_mul_two_pi]
  have h2 : cos v = cos (v - (k : ℝ) * (2 * π)) := by
    rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, Real.cos_add_int_mul_two_pi]
  rw [h1, h2]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma cos_monotone_on_odd_pi (k : ℤ) {u v : ℝ}
    (hu : (2 * k + 1 : ℝ) * π ≤ u) (huv : u ≤ v) (hv : v ≤ (2 * k + 2 : ℝ) * π) :
    cos u ≤ cos v := by
  have h1 : cos u = -cos (u - (2 * k + 1 : ℝ) * π) := by
    have : u = (u - (2 * k + 1 : ℝ) * π) + π + (k : ℝ) * (2 * π) := by ring
    conv_lhs => rw [this, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  have h2 : cos v = -cos (v - (2 * k + 1 : ℝ) * π) := by
    have : v = (v - (2 * k + 1 : ℝ) * π) + π + (k : ℝ) * (2 * π) := by ring
    conv_lhs => rw [this, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  rw [h1, h2, neg_le_neg_iff]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

def cosIvG (t : Iv) : Iv :=
  if t.2 < t.1 then (0, 0)
  else if t.1 < -4 * piIv.1 || 4 * piIv.1 < t.2 then (-S_int, S_int)
  else
    let ca := (scPt t.1).1
    let cb := (scPt t.2).1
    let hasEven :=
      ivMeetsMulPi t (-4) || ivMeetsMulPi t (-2) || ivMeetsMulPi t 0 ||
      ivMeetsMulPi t 2 || ivMeetsMulPi t 4
    let hasOdd :=
      ivMeetsMulPi t (-3) || ivMeetsMulPi t (-1) || ivMeetsMulPi t 1 || ivMeetsMulPi t 3
    let lo := if hasOdd then -S_int else max (-S_int) (min ca.1 cb.1)
    let hi := if hasEven then S_int else min S_int (max ca.2 cb.2)
    (lo, hi)

lemma cosIvG_mem {t : Iv} {x : ℝ} (ht : t.Mem x) : (cosIvG t).Mem (cos x) := by
  have hS := S_real_pos
  have hpi := Real.pi_pos
  unfold cosIvG
  have hle : ¬ t.2 < t.1 := by
    have : (t.1 : ℝ) ≤ (t.2 : ℝ) := ht.1.trans ht.2
    have : t.1 ≤ t.2 := by exact_mod_cast this
    omega
  simp only [hle, ↓reduceIte]
  by_cases hrange : (decide (t.1 < -4 * piIv.1) || decide (4 * piIv.1 < t.2)) = true
  · simp only [hrange, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_neg, S_real]; nlinarith [Real.neg_one_le_cos x]
    · simp only [S_real]; nlinarith [Real.cos_le_one x]
  · simp only [hrange, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
    set a := (t.1 : ℝ) / S_real
    set b := (t.2 : ℝ) / S_real
    have hax : a ≤ x := (div_le_iff₀ hS).2 ht.1
    have hxb : x ≤ b := (le_div_iff₀ hS).2 ht.2
    set ca := (scPt t.1).1
    set cb := (scPt t.2).1
    have hca : ca.Mem (cos a) := (scPt_mem t.1).1
    have hcb : cb.Mem (cos b) := (scPt_mem t.2).1
    have ha_ge : -4 * π ≤ a := by
      have h1 : ((-4 * piIv.1 : ℤ) : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hrange.1
      have hpi1 : (piIv.1 : ℝ) ≤ π * S_real := piIv_mem.1
      rw [le_div_iff₀ hS]; push_cast at h1; nlinarith
    have hb_le : b ≤ 4 * π := by
      have h1 : (t.2 : ℝ) ≤ ((4 * piIv.1 : ℤ) : ℝ) := by exact_mod_cast hrange.2
      have hpi1 : (piIv.1 : ℝ) ≤ π * S_real := piIv_mem.1
      rw [div_le_iff₀ hS]; push_cast at h1; nlinarith
    constructor
    · dsimp only; split_ifs with hodd
      · simp only [Int.cast_neg, S_real]; nlinarith [Real.neg_one_le_cos x]
      · simp only [Bool.or_eq_true, not_or] at hodd
        have hnot : ∀ m : ℤ, m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3 → ¬ t.Mem ((m : ℝ) * π) := by
          intro m hm hmem
          have htrue := ivMeetsMulPi_of_mem hmem
          rcases hm with rfl | rfl | rfl | rfl
          · exact hodd.1.1.1 htrue
          · exact hodd.1.1.2 htrue
          · exact hodd.1.2 htrue
          · exact hodd.2 htrue
        have hnot_in : ∀ m : ℤ, m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3 → (m : ℝ) * π < a ∨ b < (m : ℝ) * π := by
          intro m hm
          by_contra h
          push Not at h
          exact hnot m hm ⟨(div_le_iff₀ hS).1 h.1, (le_div_iff₀ hS).1 h.2⟩
        have hmin : min (cos a) (cos b) ≤ cos x := by
          set k := ⌊(x - π) / (2 * π)⌋
          have hk_lo : (2 * k + 1 : ℝ) * π ≤ x := by
            have := Int.floor_le ((x - π) / (2 * π))
            rw [le_div_iff₀ (by linarith)] at this; linarith
          have hk_hi : x < (2 * k + 3 : ℝ) * π := by
            have := Int.lt_floor_add_one ((x - π) / (2 * π))
            rw [div_lt_iff₀ (by linarith)] at this; linarith
          have hk_ge : -3 ≤ k := by
            by_contra h; push Not at h
            have hle' : (k : ℝ) ≤ -4 := by exact_mod_cast (show k ≤ -4 by omega)
            nlinarith
          have hk_le : k ≤ 1 := by
            by_contra h; push Not at h
            have hge' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
            nlinarith
          -- Cases on k ∈ {-3, -2, -1, 0, 1}:
          have hk_cases : k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
          rcases hk_cases with hk | hk | hk | hk | hk <;> (rw [hk] at hk_lo hk_hi; push_cast at hk_lo hk_hi)
          · -- k = -3: x ∈ [-5π, -3π), and -4π ≤ a ≤ x < -3π, so x ∈ [-4π, -3π)
            have hb3 : b < (-3 : ℝ) * π := by
              rcases hnot_in (-3) (Or.inl rfl) with h | h
              · push_cast at h; linarith
              · exact_mod_cast h
            have hcos : cos b ≤ cos x := cos_antitone_on_even_pi (-2) (by push_cast; linarith) hxb (by push_cast; linarith)
            exact (min_le_right _ _).trans hcos
          · -- k = -2: x ∈ [-3π, -π)
            have ha3 : (-3 : ℝ) * π < a := by
              rcases hnot_in (-3) (Or.inl rfl) with h | h <;> (push_cast at h; linarith)
            have hb1 : b < (-1 : ℝ) * π := by
              rcases hnot_in (-1) (Or.inr (Or.inl rfl)) with h | h <;> (push_cast at h; linarith)
            rcases le_total x (-2 * π) with hx2 | hx2
            · exact (min_le_left _ _).trans (cos_monotone_on_odd_pi (-2) (by push_cast; linarith) hax (by push_cast; linarith))
            · exact (min_le_right _ _).trans (cos_antitone_on_even_pi (-1) (by push_cast; linarith) hxb (by push_cast; linarith))
          · -- k = -1: x ∈ [-π, π)
            have ha1 : (-1 : ℝ) * π < a := by
              rcases hnot_in (-1) (Or.inr (Or.inl rfl)) with h | h <;> (push_cast at h; linarith)
            have hb1 : b < (1 : ℝ) * π := by
              rcases hnot_in 1 (Or.inr (Or.inr (Or.inl rfl))) with h | h <;> (push_cast at h; linarith)
            rcases le_total x 0 with hx0 | hx0
            · exact (min_le_left _ _).trans (cos_monotone_on_odd_pi (-1) (by push_cast; linarith) hax (by push_cast; linarith))
            · exact (min_le_right _ _).trans (cos_antitone_on_even_pi 0 (by push_cast; linarith) hxb (by push_cast; linarith))
          · -- k = 0: x ∈ [π, 3π)
            have ha1 : (1 : ℝ) * π < a := by
              rcases hnot_in 1 (Or.inr (Or.inr (Or.inl rfl))) with h | h <;> (push_cast at h; linarith)
            have hb3 : b < (3 : ℝ) * π := by
              rcases hnot_in 3 (Or.inr (Or.inr (Or.inr rfl))) with h | h <;> (push_cast at h; linarith)
            rcases le_total x (2 * π) with hx2 | hx2
            · exact (min_le_left _ _).trans (cos_monotone_on_odd_pi 0 (by push_cast; linarith) hax (by push_cast; linarith))
            · exact (min_le_right _ _).trans (cos_antitone_on_even_pi 1 (by push_cast; linarith) hxb (by push_cast; linarith))
          · -- k = 1: x ∈ [3π, 4π]
            have ha3 : (3 : ℝ) * π < a := by
              rcases hnot_in 3 (Or.inr (Or.inr (Or.inr rfl))) with h | h <;> (push_cast at h; linarith)
            exact (min_le_left _ _).trans (cos_monotone_on_odd_pi 1 (by push_cast; linarith) hax (by push_cast; linarith))
        rw [Int.cast_max, Int.cast_min, Int.cast_neg]
        refine max_le ?_ ?_
        · simp only [S_real]; nlinarith [Real.neg_one_le_cos x]
        · have hmin' : min (ca.1 : ℝ) (cb.1 : ℝ) ≤ min (cos a) (cos b) * S_real := by
            rw [min_mul_of_nonneg _ _ hS.le]; exact min_le_min hca.1 hcb.1
          exact hmin'.trans (mul_le_mul_of_nonneg_right hmin hS.le)
    · dsimp only; split_ifs with heven
      · simp only [S_real]; nlinarith [Real.cos_le_one x]
      · simp only [Bool.or_eq_true, not_or] at heven
        have hnot : ∀ m : ℤ, m = -4 ∨ m = -2 ∨ m = 0 ∨ m = 2 ∨ m = 4 → ¬ t.Mem ((m : ℝ) * π) := by
          intro m hm hmem
          have htrue := ivMeetsMulPi_of_mem hmem
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact heven.1.1.1.1 htrue
          · exact heven.1.1.1.2 htrue
          · exact heven.1.1.2 htrue
          · exact heven.1.2 htrue
          · exact heven.2 htrue
        have hnot_in : ∀ m : ℤ, m = -4 ∨ m = -2 ∨ m = 0 ∨ m = 2 ∨ m = 4 → (m : ℝ) * π < a ∨ b < (m : ℝ) * π := by
          intro m hm
          by_contra h
          push Not at h
          exact hnot m hm ⟨(div_le_iff₀ hS).1 h.1, (le_div_iff₀ hS).1 h.2⟩
        have hmax : cos x ≤ max (cos a) (cos b) := by
          set k := ⌊x / (2 * π)⌋
          have hk_lo : (2 * k : ℝ) * π ≤ x := by
            have := Int.floor_le (x / (2 * π))
            rw [le_div_iff₀ (by linarith)] at this; linarith
          have hk_hi : x < (2 * k + 2 : ℝ) * π := by
            have := Int.lt_floor_add_one (x / (2 * π))
            rw [div_lt_iff₀ (by linarith)] at this; linarith
          have hk_ge : -2 ≤ k := by
            by_contra h; push Not at h
            have hle' : (k : ℝ) ≤ -3 := by exact_mod_cast (show k ≤ -3 by omega)
            nlinarith
          have hk_le : k ≤ 1 := by
            by_contra h; push Not at h
            have hge' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
            have hx4 : x = 4 * π := by nlinarith
            rcases hnot_in 4 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) with h4 | h4 <;> (push_cast at h4; linarith)
          have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
          rcases hk_cases with hk | hk | hk | hk <;> (rw [hk] at hk_lo hk_hi; push_cast at hk_lo hk_hi)
          · have ha4 : (-4 : ℝ) * π < a := by
              rcases hnot_in (-4) (Or.inl rfl) with h | h <;> (push_cast at h; linarith)
            have hb2 : b < (-2 : ℝ) * π := by
              rcases hnot_in (-2) (Or.inr (Or.inl rfl)) with h | h <;> (push_cast at h; linarith)
            rcases le_total x (-3 * π) with hx3 | hx3
            · exact (cos_antitone_on_even_pi (-2) (by push_cast; linarith) hax (by push_cast; linarith)).trans (le_max_left _ _)
            · exact (cos_monotone_on_odd_pi (-2) (by push_cast; linarith) hxb (by push_cast; linarith)).trans (le_max_right _ _)
          · have ha2 : (-2 : ℝ) * π < a := by
              rcases hnot_in (-2) (Or.inr (Or.inl rfl)) with h | h <;> (push_cast at h; linarith)
            have hb0 : b < (0 : ℝ) * π := by
              rcases hnot_in 0 (Or.inr (Or.inr (Or.inl rfl))) with h | h <;> (push_cast at h; linarith)
            rcases le_total x (-π) with hx1 | hx1
            · exact (cos_antitone_on_even_pi (-1) (by push_cast; linarith) hax (by push_cast; linarith)).trans (le_max_left _ _)
            · exact (cos_monotone_on_odd_pi (-1) (by push_cast; linarith) hxb (by push_cast; linarith)).trans (le_max_right _ _)
          · have ha0 : (0 : ℝ) * π < a := by
              rcases hnot_in 0 (Or.inr (Or.inr (Or.inl rfl))) with h | h <;> (push_cast at h; linarith)
            have hb2 : b < (2 : ℝ) * π := by
              rcases hnot_in 2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) with h | h <;> (push_cast at h; linarith)
            rcases le_total x π with hx1 | hx1
            · exact (cos_antitone_on_even_pi 0 (by push_cast; linarith) hax (by push_cast; linarith)).trans (le_max_left _ _)
            · exact (cos_monotone_on_odd_pi 0 (by push_cast; linarith) hxb (by push_cast; linarith)).trans (le_max_right _ _)
          · have ha2 : (2 : ℝ) * π < a := by
              rcases hnot_in 2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) with h | h <;> (push_cast at h; linarith)
            have hb4 : b < (4 : ℝ) * π := by
              rcases hnot_in 4 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) with h | h <;> (push_cast at h; linarith)
            rcases le_total x (3 * π) with hx3 | hx3
            · exact (cos_antitone_on_even_pi 1 (by push_cast; linarith) hax (by push_cast; linarith)).trans (le_max_left _ _)
            · exact (cos_monotone_on_odd_pi 1 (by push_cast; linarith) hxb (by push_cast; linarith)).trans (le_max_right _ _)
        rw [Int.cast_min, Int.cast_max]
        refine le_min ?_ ?_
        · simp only [S_real]; nlinarith [Real.cos_le_one x]
        · have hmax' : max (cos a) (cos b) * S_real ≤ max (ca.2 : ℝ) (cb.2 : ℝ) := by
            rw [max_mul_of_nonneg _ _ hS.le]; exact max_le_max hca.2 hcb.2
          exact (mul_le_mul_of_nonneg_right hmax hS.le).trans hmax'

@[inline] def sinIvG (t : Iv) : Iv := cosIvG (isub t piHalfIv)

lemma sinIvG_mem {t : Iv} {x : ℝ} (ht : t.Mem x) : (sinIvG t).Mem (sin x) := by
  unfold sinIvG
  rw [← Real.cos_sub_pi_div_two]
  exact cosIvG_mem (isub_mem ht piHalfIv_mem)

@[inline] def scIvG (t : Iv) : Iv × Iv := (cosIvG t, sinIvG t)

lemma scIvG_mem {t : Iv} {x : ℝ} (ht : t.Mem x) :
    (scIvG t).1.Mem (cos x) ∧ (scIvG t).2.Mem (sin x) :=
  ⟨cosIvG_mem ht, sinIvG_mem ht⟩

@[inline] def mRzIv (t : Iv) : Iv33 :=
  let cs := scIvG t; let c := cs.1; let s := cs.2
  ((c, ineg s, iv0), (s, c, iv0), (iv0, iv0, iv1))

@[inline] def mRyIv (t : Iv) : Iv33 :=
  let cs := scIvG t; let c := cs.1; let s := cs.2
  ((c, iv0, s), (iv0, iv1, iv0), (ineg s, iv0, c))

lemma mRzIv_mem {t : Iv} {θ : ℝ} (ht : t.Mem θ) : (mRzIv t).Mem (mRz θ) := by
  have hsc := scIvG_mem ht
  exact ⟨hsc.1, ineg_mem hsc.2, iv0_mem, hsc.2, hsc.1, iv0_mem, iv0_mem, iv0_mem, iv1_mem⟩

lemma mRyIv_mem {t : Iv} {θ : ℝ} (ht : t.Mem θ) : (mRyIv t).Mem (mRy θ) := by
  have hsc := scIvG_mem ht
  exact ⟨hsc.1, iv0_mem, hsc.2, iv0_mem, iv1_mem, iv0_mem, ineg_mem hsc.2, iv0_mem, hsc.1⟩

@[inline] def mRzqIv (k : Fin 4) : Iv33 :=
  let c : Iv := (qcosI k * S_int, qcosI k * S_int)
  let s : Iv := (qsinI k * S_int, qsinI k * S_int)
  ((c, ineg s, iv0), (s, c, iv0), (iv0, iv0, iv1))

lemma mRzqIv_mem (k : Fin 4) : (mRzqIv k).Mem (mRzq k) := by
  have hc : Iv.Mem (qcosI k * S_int, qcosI k * S_int) (qcos k) := by simp [Iv.Mem, qcosI_cast, S_real]
  have hs : Iv.Mem (qsinI k * S_int, qsinI k * S_int) (qsin k) := by simp [Iv.Mem, qsinI_cast, S_real]
  exact ⟨hc, ineg_mem hs, iv0_mem, hs, hc, iv0_mem, iv0_mem, iv0_mem, iv1_mem⟩

def piQuarterIv : Iv := (13816870609430, 13816870609431)
lemma piQuarterIv_mem : piQuarterIv.Mem (π / 4) := by
  have h := pi_bounds_20; simp only [Iv.Mem, piQuarterIv, S_real_eq]; push_cast; constructor <;> linarith [h.1, h.2]

def atanSeriesAux (t t2 : Iv) (pow acc : Iv) (k : Nat) : Nat → Iv
  | 0 =>
    let last := idivNat pow (2 * k + 1 : ℤ)
    (acc.1, (iadd acc last).2)
  | rem + 1 =>
    let term := idivNat pow (2 * k + 1 : ℤ)
    let acc' := if k % 2 == 0 then iadd acc term else isub acc term
    let pow' := imul pow t2
    atanSeriesAux t t2 pow' acc' (k + 1) rem

def atanSmallIv (t : Iv) : Iv := atanSeriesAux t (isqr t) t iv0 0 12

private lemma atanSeriesAux_sound {t t2 : Iv} {c : ℝ} (hc0 : 0 ≤ c) (ht : t.Mem c) (ht2 : t2.Mem (c ^ 2)) :
    ∀ (rem k : Nat) (pow acc : Iv),
      pow.Mem (c ^ (2 * k + 1)) →
      acc.Mem (∑ i ∈ range k, (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) →
      ((atanSeriesAux t t2 pow acc k rem).1 : ℝ) ≤
        (∑ i ∈ range (k + rem), (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) * S_real ∧
      (∑ i ∈ range (k + rem + 1), (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) * S_real ≤
        ((atanSeriesAux t t2 pow acc k rem).2 : ℝ) +
        (if (k + rem) % 2 == 0 then 0 else
          2 * (c ^ (2 * (k + rem) + 1) / ((2 * (k + rem) + 1 : ℕ) : ℝ)) * S_real)
  | 0, k, pow, acc, hpow, hacc => by
    simp only [atanSeriesAux, add_zero]
    have hterm : (idivNat pow (2 * k + 1 : ℤ)).Mem (c ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) := by
      simpa using idivNat_mem hpow (d := (2 * k + 1 : ℤ)) (by omega)
    have hadd := iadd_mem hacc hterm
    refine ⟨hacc.1, ?_⟩
    rw [Finset.sum_range_succ]
    split_ifs with hev
    · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hev)
      have hsign : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
      rw [hsign, one_mul, add_zero]; exact hadd.2
    · have hodd : k = 2 * (k / 2) + 1 := by have : k % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h); omega
      have hsign : (-1 : ℝ) ^ k = -1 := by rw [hodd, pow_succ, pow_mul]; norm_num
      rw [hsign, neg_one_mul, neg_div, add_mul, neg_mul]; have h2 := hadd.2; rw [add_mul] at h2; have hS : 0 < S_real := S_real_pos; have htnn : 0 ≤ c ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) * S_real := by positivity
      linarith
  | rem + 1, k, pow, acc, hpow, hacc => by
    simp only [atanSeriesAux]
    have hterm : (idivNat pow (2 * k + 1 : ℤ)).Mem (c ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) := by
      simpa using idivNat_mem hpow (d := (2 * k + 1 : ℤ)) (by omega)
    have hacc' : (if k % 2 == 0 then iadd acc (idivNat pow (2 * k + 1 : ℤ))
        else isub acc (idivNat pow (2 * k + 1 : ℤ))).Mem
        (∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]; split_ifs with hev
      · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hev)
        have hsign : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
        rw [hsign, one_mul]; exact iadd_mem hacc hterm
      · have hodd : k = 2 * (k / 2) + 1 := by have : k % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h); omega
        have hsign : (-1 : ℝ) ^ k = -1 := by rw [hodd, pow_succ, pow_mul]; norm_num
        rw [hsign, neg_one_mul, neg_div, ← sub_eq_add_neg]; exact isub_mem hacc hterm
    have hpow' : (imul pow t2).Mem (c ^ (2 * (k + 1) + 1)) := by
      have h := imul_mem hpow ht2
      rwa [show c ^ (2 * k + 1) * c ^ 2 = c ^ (2 * (k + 1) + 1) by ring] at h
    have ih := atanSeriesAux_sound hc0 ht ht2 rem (k + 1) (imul pow t2) _ hpow' hacc'
    simpa [show k + 1 + rem = k + (rem + 1) by omega] using ih

lemma atanSmallIv_mem {t : Iv} {c : ℝ} (ht : t.Mem c) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (atanSmallIv t).Mem (arctan c) := by
  have hS := S_real_pos
  have h := atanSeriesAux_sound hc0 ht (isqr_mem ht) 12 0 t iv0 (by simpa using ht) (by simpa using iv0_mem)
  simp only [zero_add, show (12 : Nat) % 2 == 0 from rfl, ↓reduceIte, add_zero] at h
  have hser := arctan_series_bounds hc0 hc1 6
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hser.1 hS.le),
         (mul_le_mul_of_nonneg_right hser.2 hS.le).trans h.2⟩

def atanNonnegPt (a : ℤ) : Iv :=
  if a ≤ S_int / 2 then atanSmallIv (a, a)
  else if a ≤ 2 * S_int then
    let u := idivPos (a - S_int, a - S_int) (a + S_int, a + S_int)
    if 0 ≤ u.1 then iadd piQuarterIv (atanSmallIv u)
    else if u.2 ≤ 0 then isub piQuarterIv (atanSmallIv (ineg u))
    else iadd piQuarterIv (-(atanSmallIv (0, -u.1)).2, (atanSmallIv (0, u.2)).2)
  else isub piHalfIv (atanSmallIv (idivPos iv1 (a, a)))

private lemma atanNonnegPt_mem {a : ℤ} (ha : 0 ≤ a) :
    (atanNonnegPt a).Mem (arctan ((a : ℝ) / S_real)) := by
  have hS := S_real_pos
  set x : ℝ := (a : ℝ) / S_real
  have hx0 : 0 ≤ x := div_nonneg (by exact_mod_cast ha) hS.le
  have hpt : Iv.Mem (a, a) x := by
    simp only [Iv.Mem, x]; rw [div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩
  unfold atanNonnegPt
  by_cases h1 : a ≤ S_int / 2
  · simp only [h1, ↓reduceIte]
    have hx1 : x < 1 := by
      simp only [x, div_lt_one hS]; exact_mod_cast (show a < S_int by unfold S_int at h1 ⊢; omega)
    exact atanSmallIv_mem hpt hx0 hx1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a ≤ 2 * S_int
    · simp only [h2, ↓reduceIte]
      have hpos : (0 : ℤ) < a + S_int := by unfold S_int at *; omega
      have hnum : Iv.Mem (a - S_int, a - S_int) (x - 1) := by
        simp only [Iv.Mem, x, Int.cast_sub, S_real]; rw [sub_mul, div_mul_cancel₀ _ hS.ne', one_mul]; exact ⟨le_rfl, le_rfl⟩
      have hden : Iv.Mem (a + S_int, a + S_int) (x + 1) := by
        simp only [Iv.Mem, x, Int.cast_add, S_real]; rw [add_mul, div_mul_cancel₀ _ hS.ne', one_mul]; exact ⟨le_rfl, le_rfl⟩
      set u := idivPos (a - S_int, a - S_int) (a + S_int, a + S_int)
      have hu : u.Mem ((x - 1) / (x + 1)) := idivPos_mem hnum hden hpos
      set y := (x - 1) / (x + 1)
      have hlt1 : y < 1 := by simp only [y]; rw [div_lt_one (by linarith)]; linarith
      have hx_pos : 0 < x := div_pos (by exact_mod_cast (show (0 : ℤ) < a by unfold S_int at h1; omega)) hS
      have hgt1 : -1 < y := by simp only [y]; rw [lt_div_iff₀ (by linarith)]; linarith
      have hadd : arctan x = π / 4 + arctan y := by
        have := arctan_add (x := 1) (y := y) (by rw [one_mul]; exact hlt1)
        have heq : (1 + y) / (1 - 1 * y) = x := by
          simp only [y]; have hx1 : x + 1 ≠ 0 := by linarith
          field_simp; ring
        rw [heq, arctan_one] at this; exact this.symm
      by_cases h3 : 0 ≤ u.1
      · simp only [h3, ↓reduceIte]; rw [hadd]
        exact iadd_mem piQuarterIv_mem (atanSmallIv_mem hu (nonneg_of_mul_nonneg_left ((Int.cast_nonneg h3).trans hu.1) hS) hlt1)
      · simp only [h3, ↓reduceIte]
        by_cases h4 : u.2 ≤ 0
        · simp only [h4, ↓reduceIte]; rw [hadd, show π / 4 + arctan y = π / 4 - arctan (-y) by rw [arctan_neg]; ring]
          have hy0 : 0 ≤ -y := by linarith [nonpos_of_mul_nonpos_left (hu.2.trans (Int.cast_nonpos.2 h4)) hS]
          exact isub_mem piQuarterIv_mem (atanSmallIv_mem (ineg_mem hu) hy0 (by linarith))
        · simp only [h4, ↓reduceIte]; rw [hadd]
          have hu1_neg : u.1 < 0 := lt_of_not_ge h3
          have hu2_pos : 0 < u.2 := lt_of_not_ge h4
          have hmem : Iv.Mem (-(atanSmallIv (0, -u.1)).2, (atanSmallIv (0, u.2)).2) (arctan y) := by
            rcases le_total 0 y with hy0 | hy0
            · have hsm := atanSmallIv_mem (⟨by simpa using mul_nonneg hy0 hS.le, hu.2⟩ : Iv.Mem (0, u.2) y) hy0 hlt1
              have h0m : Iv.Mem (0, -u.1) 0 := ⟨by simp, by rw [zero_mul]; exact_mod_cast (by omega : (0 : ℤ) ≤ -u.1)⟩
              have h0s := atanSmallIv_mem h0m le_rfl (by norm_num)
              have h0hi : (0 : ℝ) ≤ ((atanSmallIv (0, -u.1)).2 : ℝ) := by simpa [arctan_zero] using h0s.2
              exact ⟨by simp only [Int.cast_neg]; linarith [mul_nonneg (arctan_nonneg.2 hy0) hS.le], hsm.2⟩
            · have hsm := atanSmallIv_mem (⟨by simpa using mul_nonneg (neg_nonneg.2 hy0) hS.le, by simp only [Int.cast_neg]; linarith [hu.1]⟩ : Iv.Mem (0, -u.1) (-y)) (neg_nonneg.2 hy0) (by linarith)
              rw [arctan_neg] at hsm
              have h0m : Iv.Mem (0, u.2) 0 := ⟨by simp, by rw [zero_mul]; exact_mod_cast hu2_pos.le⟩
              have h0s := atanSmallIv_mem h0m le_rfl (by norm_num)
              have h0hi : (0 : ℝ) ≤ ((atanSmallIv (0, u.2)).2 : ℝ) := by simpa [arctan_zero] using h0s.2
              have hanp : arctan y ≤ 0 := by have := arctan_strictMono.monotone hy0; rwa [arctan_zero] at this
              exact ⟨by simp only [Int.cast_neg]; linarith [hsm.2], (mul_nonpos_of_nonpos_of_nonneg hanp hS.le).trans h0hi⟩
          exact iadd_mem piQuarterIv_mem hmem
    · simp only [h2, ↓reduceIte]
      have ha_pos : 0 < a := by unfold S_int at *; omega
      have hx_gt1 : 1 < x := by simp only [x, one_lt_div hS]; exact_mod_cast (show S_int < a by unfold S_int at *; omega)
      have hx_pos : 0 < x := by linarith
      have hsm := atanSmallIv_mem (idivPos_mem iv1_mem hpt ha_pos) (by positivity) (by rw [div_lt_one hx_pos]; exact hx_gt1)
      have hid : arctan x = π / 2 - arctan (1 / x) := by have := arctan_inv_of_pos hx_pos; rw [one_div]; linarith
      rw [hid]; exact isub_mem piHalfIv_mem hsm

@[inline] def atanPt (a : ℤ) : Iv := if 0 ≤ a then atanNonnegPt a else ineg (atanNonnegPt (-a))

lemma atanPt_mem (a : ℤ) : (atanPt a).Mem (arctan ((a : ℝ) / S_real)) := by
  unfold atanPt; split_ifs with ha
  · exact atanNonnegPt_mem ha
  · simpa [neg_div, arctan_neg] using ineg_mem (atanNonnegPt_mem (a := -a) (by omega))

@[inline] def atanIv (t : Iv) : Iv := ((atanPt t.1).1, (atanPt t.2).2)

lemma atanIv_mem {t : Iv} {x : ℝ} (ht : t.Mem x) : (atanIv t).Mem (arctan x) := by
  have hS := S_real_pos
  exact ⟨(atanPt_mem t.1).1.trans (mul_le_mul_of_nonneg_right (arctan_strictMono.monotone ((div_le_iff₀ hS).2 ht.1)) hS.le),
         (mul_le_mul_of_nonneg_right (arctan_strictMono.monotone ((le_div_iff₀ hS).2 ht.2)) hS.le).trans (atanPt_mem t.2).2⟩

def atan2Iv (Y X : Iv) : Option Iv :=
  if 0 < X.1 then some (atanIv (idivPos Y X))
  else if 0 < Y.1 then some (isub piHalfIv (atanIv (idivPos X Y)))
  else if X.2 < 0 then some (iadd piIv (atanIv (idivPos (ineg Y) (ineg X))))
  else if Y.2 < 0 then some (isub (ineg piHalfIv) (atanIv (idivPos (ineg X) (ineg Y))))
  else none

private lemma cos_sin_arctan_div {u v r : ℝ} (hu : 0 < u) (hr : 0 < r) (huv : u ^ 2 + v ^ 2 = r ^ 2) :
    u = cos (arctan (v / u)) * r ∧ v = sin (arctan (v / u)) * r := by
  have hsq : √(1 + (v / u) ^ 2) = r / u := by
    rw [eq_comm, ← Real.sqrt_sq (by positivity : 0 ≤ r / u)]; congr 1; field_simp; linarith
  have hc : cos (arctan (v / u)) = u / r := by rw [cos_arctan, hsq]; field_simp
  have hs : sin (arctan (v / u)) = v / r := by rw [sin_arctan, hsq]; field_simp
  exact ⟨by rw [hc]; field_simp, by rw [hs]; field_simp⟩

lemma atan2Iv_sound {Y X out : Iv} {u v r : ℝ}
    (hX : X.Mem u) (hY : Y.Mem v) (hr : 0 < r) (huv : u ^ 2 + v ^ 2 = r ^ 2)
    (hok : atan2Iv Y X = some out) :
    ∃ θ : ℝ, out.Mem θ ∧ u = cos θ * r ∧ v = sin θ * r := by
  have hS := S_real_pos; unfold atan2Iv at hok
  by_cases h1 : 0 < X.1
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hok; subst hok
    have hu : 0 < u := pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast h1) hX.1) hS.le
    obtain ⟨hc, hs⟩ := cos_sin_arctan_div (u := u) (v := v) hu hr huv
    exact ⟨arctan (v / u), atanIv_mem (idivPos_mem hY hX h1), hc, hs⟩
  · simp only [h1, ↓reduceIte] at hok
    by_cases h2 : 0 < Y.1
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hok; subst hok
      have hv : 0 < v := pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast h2) hY.1) hS.le
      obtain ⟨hc, hs⟩ := cos_sin_arctan_div (u := v) (v := u) hv hr (by linarith)
      refine ⟨π / 2 - arctan (u / v), isub_mem piHalfIv_mem (atanIv_mem (idivPos_mem hX hY h2)), ?_, ?_⟩
      · rw [cos_pi_div_two_sub]; exact hs
      · rw [sin_pi_div_two_sub]; exact hc
    · simp only [h2, ↓reduceIte] at hok
      by_cases h3 : X.2 < 0
      · simp only [h3, ↓reduceIte, Option.some.injEq] at hok; subst hok
        have hu : 0 < -u := by
          have h1' : u * S_real < 0 := lt_of_le_of_lt hX.2 (by exact_mod_cast h3)
          have h2' : u < 0 := neg_of_mul_neg_left h1' hS.le
          linarith
        have hX' : (0 : ℤ) < (ineg X).1 := by simp [ineg]; omega
        obtain ⟨hc, hs⟩ := cos_sin_arctan_div (u := -u) (v := -v) hu hr (by ring_nf; linarith)
        refine ⟨π + arctan ((-v) / (-u)), iadd_mem piIv_mem (atanIv_mem (idivPos_mem (ineg_mem hY) (ineg_mem hX) hX')), ?_, ?_⟩
        · rw [add_comm, cos_add_pi, neg_mul]; linarith [hc]
        · rw [add_comm, sin_add_pi, neg_mul]; linarith [hs]
      · simp only [h3, ↓reduceIte] at hok
        by_cases h4 : Y.2 < 0
        · simp only [h4, ↓reduceIte, Option.some.injEq] at hok; subst hok
          have hv : 0 < -v := by
            have h1' : v * S_real < 0 := lt_of_le_of_lt hY.2 (by exact_mod_cast h4)
            have h2' : v < 0 := neg_of_mul_neg_left h1' hS.le
            linarith
          have hY' : (0 : ℤ) < (ineg Y).1 := by simp [ineg]; omega
          obtain ⟨hc, hs⟩ := cos_sin_arctan_div (u := -v) (v := -u) hv hr (by ring_nf; linarith)
          refine ⟨-(π / 2) - arctan ((-u) / (-v)), isub_mem (ineg_mem piHalfIv_mem) (atanIv_mem (idivPos_mem (ineg_mem hX) (ineg_mem hY) hY')), ?_, ?_⟩
          · have : -(π / 2) - arctan ((-u) / (-v)) = -(arctan ((-u) / (-v)) + π / 2) := by ring
            rw [this, cos_neg, cos_add_pi_div_two, neg_mul]; linarith [hs]
          · have : -(π / 2) - arctan ((-u) / (-v)) = -(arctan ((-u) / (-v)) + π / 2) := by ring
            rw [this, sin_neg, sin_add_pi_div_two, neg_mul]; linarith [hc]
        · simp [h4] at hok

/-! ### Section 4: Precomputed `2^44` enclosures of the collar reference frames `FST q` -/

private lemma sinRstar_eq_sqrt2_tau : sin Rstar = √2 * tau := by
  have hs0 : 0 ≤ sin Rstar := sinR_pos'.le
  have ht0 : 0 ≤ √2 * tau := mul_nonneg (sqrt_nonneg 2) tau_pos.le
  have hsq : sin Rstar ^ 2 = (√2 * tau) ^ 2 := by
    have h1 := sin_sq_add_cos_sq Rstar; have h2 := cos_Rstar_sq_tau; have h3 := tau_sq
    rw [mul_pow, sqrt2_sq]; linarith
  nlinarith

private def cosRstarIv : Iv := encl44 ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
private def sinRstarIv : Iv := encl44 ⟨0, 0, 0, 0, 0, 0, 1, 0⟩

private lemma cosRstarIv_mem : cosRstarIv.Mem (cos Rstar) := by
  have h := encl44_mem ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  have hev : (⟨0, 0, 0, 1, 0, 0, 0, 0⟩ : KInt).eval = cos Rstar := by
    rw [cosRstar_eq_tau]; simp [KInt.eval]; ring
  rwa [hev] at h

private lemma sinRstarIv_mem : sinRstarIv.Mem (sin Rstar) := by
  have h := encl44_mem ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
  have hev : (⟨0, 0, 0, 0, 0, 0, 1, 0⟩ : KInt).eval = sin Rstar := by
    rw [sinRstar_eq_sqrt2_tau]; simp [KInt.eval]
  rwa [hev] at h

private def candCIv (m : Fin 4) : Iv3 :=
  let v0 := candVertsKI m 0; let v2 := candVertsKI m 2; let den := iscaleZ 4 cosRstarIv
  (idivPos (encl44 (v0.1.add v2.1)) den, idivPos (encl44 (v0.2.1.add v2.2.1)) den, idivPos (encl44 (v0.2.2.add v2.2.2)) den)

private def candE1Iv (m : Fin 4) : Iv3 :=
  let v0 := candVertsKI m 0; let v2 := candVertsKI m 2; let den := iscaleZ 4 sinRstarIv
  (idivPos (encl44 (v0.1.sub v2.1)) den, idivPos (encl44 (v0.2.1.sub v2.2.1)) den, idivPos (encl44 (v0.2.2.sub v2.2.2)) den)

private def candGIv (m : Fin 4) : Iv33 :=
  let c := candCIv m; let e1 := candE1Iv m; let e2 := icross c e1
  ((e1.1, e2.1, c.1), (e1.2.1, e2.2.1, c.2.1), (e1.2.2, e2.2.2, c.2.2))

private lemma candCIv_mem (m : Fin 4) : (candCIv m).Mem (candC m) := by
  have hden : (iscaleZ 4 cosRstarIv).Mem (4 * cos Rstar) := by simpa using iscaleZ_mem 4 cosRstarIv_mem
  have hpos : (0 : ℤ) < (iscaleZ 4 cosRstarIv).1 := by decide
  have hv0 := candVertsKI_eval m 0; have hv2 := candVertsKI_eval m 2
  have hcomp : ∀ j : Fin 3, (idivPos (encl44 ((kVGet (candVertsKI m 0) j).add (kVGet (candVertsKI m 2) j))) (iscaleZ 4 cosRstarIv)).Mem (candC m j) := by
    intro j; have he := encl44_mem ((kVGet (candVertsKI m 0) j).add (kVGet (candVertsKI m 2) j))
    have h0j : (kVGet (candVertsKI m 0) j).eval = 2 * candVerts m 0 j := congrFun hv0 j
    have h2j : (kVGet (candVertsKI m 2) j).eval = 2 * candVerts m 2 j := congrFun hv2 j
    rw [KInt.eval_add, h0j, h2j] at he
    have hdiv := idivPos_mem he hden hpos
    have hrew : (2 * candVerts m 0 j + 2 * candVerts m 2 j) / (4 * cos Rstar) = candC m j := by
      unfold candC; have := cosR_pos'.ne'; field_simp; ring
    rwa [hrew] at hdiv
  exact ⟨hcomp 0, hcomp 1, hcomp 2⟩

private lemma candE1Iv_mem (m : Fin 4) : (candE1Iv m).Mem (candE1 m) := by
  have hden : (iscaleZ 4 sinRstarIv).Mem (4 * sin Rstar) := by simpa using iscaleZ_mem 4 sinRstarIv_mem
  have hpos : (0 : ℤ) < (iscaleZ 4 sinRstarIv).1 := by decide
  have hv0 := candVertsKI_eval m 0; have hv2 := candVertsKI_eval m 2
  have hcomp : ∀ j : Fin 3, (idivPos (encl44 ((kVGet (candVertsKI m 0) j).sub (kVGet (candVertsKI m 2) j))) (iscaleZ 4 sinRstarIv)).Mem (candE1 m j) := by
    intro j; have he := encl44_mem ((kVGet (candVertsKI m 0) j).sub (kVGet (candVertsKI m 2) j))
    have h0j : (kVGet (candVertsKI m 0) j).eval = 2 * candVerts m 0 j := congrFun hv0 j
    have h2j : (kVGet (candVertsKI m 2) j).eval = 2 * candVerts m 2 j := congrFun hv2 j
    rw [KInt.eval_sub, h0j, h2j] at he
    have hdiv := idivPos_mem he hden hpos
    have hrew : (2 * candVerts m 0 j - 2 * candVerts m 2 j) / (4 * sin Rstar) = candE1 m j := by
      rw [candE1_eq]; have := sinR_pos'.ne'; field_simp; ring
    rwa [hrew] at hdiv
  exact ⟨hcomp 0, hcomp 1, hcomp 2⟩

private lemma candGIv_mem (m : Fin 4) : (candGIv m).Mem (candG m) := by
  have hc := candCIv_mem m; have he1 := candE1Iv_mem m; have he2 := icross_mem hc he1
  exact ⟨he1.1, he2.1, hc.1, he1.2.1, he2.2.1, hc.2.1, he1.2.2, he2.2.2, hc.2.2⟩

private def aqCIv : Iv := (fdiv (-2290580237788923) 128, cdiv (-2290580237788923) 128)
private def bqCIv : Iv := (fdiv 2432206305123089 64, cdiv 2432206305123089 64)
private def cqCIv : Iv := (fdiv 7550583086269051 512, cdiv 7550583086269051 512)

private lemma aqCIv_mem : aqCIv.Mem aqC := by
  have h1 := fdiv_mul_le (-2290580237788923) (d := 128) (by omega)
  have h2 := le_cdiv_mul (-2290580237788923) (d := 128) (by omega)
  simp only [Iv.Mem, aqCIv, aqC, S_real_eq]; push_cast at h1 h2 ⊢; constructor <;> linarith

private lemma bqCIv_mem : bqCIv.Mem bqC := by
  have h1 := fdiv_mul_le 2432206305123089 (d := 64) (by omega)
  have h2 := le_cdiv_mul 2432206305123089 (d := 64) (by omega)
  simp only [Iv.Mem, bqCIv, bqC, S_real_eq]; push_cast at h1 h2 ⊢; constructor <;> linarith

private lemma cqCIv_mem : cqCIv.Mem cqC := by
  have h1 := fdiv_mul_le 7550583086269051 (d := 512) (by omega)
  have h2 := le_cdiv_mul 7550583086269051 (d := 512) (by omega)
  simp only [Iv.Mem, cqCIv, cqC, S_real_eq]; push_cast at h1 h2 ⊢; constructor <;> linarith

private def qiIv : Iv33 := imm (imm (mRzIv aqCIv) (mRyIv bqCIv)) (mRzIv cqCIv)
private lemma qiIv_mem : qiIv.Mem QI := imm_mem (imm_mem (mRzIv_mem aqCIv_mem) (mRyIv_mem bqCIv_mem)) (mRzIv_mem cqCIv_mem)

def FST44 (q : Fin 4) : Iv33 := imm qiIv (candGIv (gaugePerm q))
def FST44_0 : Iv33 := FST44 0
def FST44T_1 : Iv33 := imT (FST44 1)
def FST44T_2 : Iv33 := imT (FST44 2)
def FST44T_3 : Iv33 := imT (FST44 3)

lemma FST44_mem (q : Fin 4) : (FST44 q).Mem (FST q) := imm_mem qiIv_mem (candGIv_mem (gaugePerm q))

/-! ### Section 5: The 5 leaf checkers and their soundness proofs -/

def centerIv (b : Box64) (k : Fin 4) : Iv3 :=
  match k.val with
  | 0 => (iv0, iv0, iv1)
  | 1 => let cs := scIvG (f64ToIv b.lo0 b.hi0); (cs.2, iv0, cs.1)
  | 2 => let cs3 := scIvG (f64ToIv b.lo3 b.hi3); let cs4 := scIvG (f64ToIv b.lo4 b.hi4)
         (imul cs4.1 cs3.2, imul cs4.2 cs3.2, cs3.1)
  | _ => let cs6 := scIvG (f64ToIv b.lo6 b.hi6); let cs7 := scIvG (f64ToIv b.lo7 b.hi7)
         (imul cs7.1 cs6.2, imul cs7.2 cs6.2, cs6.1)

lemma centerIv_mem {b : Box64} {x : Fin 9 → ℝ} (hx : (boxOf64 b).Mem x) (k : Fin 4) :
    (centerIv b k).Mem (gaugeSquare x k).c := by
  have hc : (gaugeSquare x k).c = (searchMat x k).mulVec ez := by
    have h1 : (gaugeSquare x k).c = (searchFrame x k).app ez := by
      show (searchFrame x k).app ((rotZ (π / 4)).app ez) = _
      have hz : (rotZ (π / 4)).app ez = ez := by funext j; fin_cases j <;> simp [rotZ, ez]
      rw [hz]
    rw [h1, searchMat_mulVec]
  rw [hc]
  have hmem : ∀ v : Fin 9, (f64ToIv (b.lo v) (b.hi v)).Mem (x v) := fun v => f64ToIv_mem (hx v).1 (hx v).2
  fin_cases k
  · change (centerIv b 0).Mem ((searchMat x 0).mulVec ez)
    have heq : (searchMat x 0).mulVec ez = ![0, 0, 1] := by
      funext j; fin_cases j <;> simp [searchMat, mRz, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]; exact ⟨iv0_mem, iv0_mem, iv1_mem⟩
  · change (centerIv b 1).Mem ((searchMat x 1).mulVec ez)
    have hsc := scIvG_mem (hmem 0)
    have heq : (searchMat x 1).mulVec ez = ![sin (x 0), 0, cos (x 0)] := by
      funext j; fin_cases j <;> simp [searchMat, mRy, mRz, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]; exact ⟨hsc.2, iv0_mem, hsc.1⟩
  · change (centerIv b 2).Mem ((searchMat x 2).mulVec ez)
    have hsc3 := scIvG_mem (hmem 3); have hsc4 := scIvG_mem (hmem 4)
    have heq : (searchMat x 2).mulVec ez = ![cos (x 4) * sin (x 3), sin (x 4) * sin (x 3), cos (x 3)] := by
      funext j; fin_cases j <;> simp [searchMat, mRy, mRz, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]; exact ⟨imul_mem hsc4.1 hsc3.2, imul_mem hsc4.2 hsc3.2, hsc3.1⟩
  · change (centerIv b 3).Mem ((searchMat x 3).mulVec ez)
    have hsc6 := scIvG_mem (hmem 6); have hsc7 := scIvG_mem (hmem 7)
    have heq : (searchMat x 3).mulVec ez = ![cos (x 7) * sin (x 6), sin (x 7) * sin (x 6), cos (x 6)] := by
      funext j; fin_cases j <;> simp [searchMat, mRy, mRz, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]; exact ⟨imul_mem hsc7.1 hsc6.2, imul_mem hsc7.2 hsc6.2, hsc6.1⟩

def frameIv (b : Box64) (k : Fin 4) : Iv33 :=
  match k.val with
  | 0 => mRzIv (f64ToIv b.lo1 b.hi1)
  | 1 => imm (mRyIv (f64ToIv b.lo0 b.hi0)) (mRzIv (f64ToIv b.lo2 b.hi2))
  | 2 => imm (imm (mRzIv (f64ToIv b.lo4 b.hi4)) (mRyIv (f64ToIv b.lo3 b.hi3))) (mRzIv (f64ToIv b.lo5 b.hi5))
  | _ => imm (imm (mRzIv (f64ToIv b.lo7 b.hi7)) (mRyIv (f64ToIv b.lo6 b.hi6))) (mRzIv (f64ToIv b.lo8 b.hi8))

lemma frameIv_mem {b : Box64} {x : Fin 9 → ℝ} (hx : (boxOf64 b).Mem x) (k : Fin 4) :
    (frameIv b k).Mem (searchMat x k) := by
  have hmem : ∀ v : Fin 9, (f64ToIv (b.lo v) (b.hi v)).Mem (x v) := fun v => f64ToIv_mem (hx v).1 (hx v).2
  fin_cases k
  · exact mRzIv_mem (hmem 1)
  · exact imm_mem (mRyIv_mem (hmem 0)) (mRzIv_mem (hmem 2))
  · exact imm_mem (imm_mem (mRzIv_mem (hmem 4)) (mRyIv_mem (hmem 3))) (mRzIv_mem (hmem 5))
  · exact imm_mem (imm_mem (mRzIv_mem (hmem 7)) (mRyIv_mem (hmem 6))) (mRzIv_mem (hmem 8))

def checkMinpair (b : Box64) (p : Fin 6) : Bool :=
  let pr := PR p; let d := idot (centerIv b pr.1) (centerIv b pr.2)
  let c0 := (scIvG (f64ToIv b.lo0 b.hi0)).1; c0.2 < d.1

lemma checkMinpair_sound {b : Box64} {p : Fin 6} (T : TabData) (h : checkMinpair b p = true) :
    ∀ x, (boxOf64 b).Mem x → (GAtom.minpair p).Holds T x := by
  intro x hx; unfold checkMinpair at h; simp only [decide_eq_true_eq] at h
  have hd := idot_mem (centerIv_mem hx (PR p).1) (centerIv_mem hx (PR p).2)
  have hc0 := (scIvG_mem (f64ToIv_mem (hx 0).1 (hx 0).2)).1
  have hlt : ((scIvG (f64ToIv b.lo0 b.hi0)).1.2 : ℝ) < ((idot (centerIv b (PR p).1) (centerIv b (PR p).2)).1 : ℝ) := by exact_mod_cast h
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hc0.2 (lt_of_lt_of_le hlt hd.1)) S_real_pos.le

def checkCap (b : Box64) (p : Fin 6) : Bool :=
  let pr := PR p; let d := idot (centerIv b pr.1) (centerIv b pr.2); cos2rHiS < d.1

lemma checkCap_sound {b : Box64} {p : Fin 6} (T : TabData) (h : checkCap b p = true) :
    ∀ x, (boxOf64 b).Mem x → (GAtom.cap p).Holds T x := by
  intro x hx; unfold checkCap at h; simp only [decide_eq_true_eq] at h
  have hd := idot_mem (centerIv_mem hx (PR p).1) (centerIv_mem hx (PR p).2)
  have hlt : (cos2rHiS : ℝ) < ((idot (centerIv b (PR p).1) (centerIv b (PR p).2)).1 : ℝ) := by exact_mod_cast h
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt cos2rHiS_bound (lt_of_lt_of_le hlt hd.1)) S_real_pos.le

def bptIv (k : Fin 4) (h : Bool) : Iv3 :=
  if h then
    let ux := qcosI k + qcosI (k + 1); let uy := qsinI k + qsinI (k + 1)
    (idivNat (iscaleZ ux sinRdIv) 2, idivNat (iscaleZ uy sinRdIv) 2, cosRdIv)
  else (iscaleZ (qcosI k) sinRdIv, iscaleZ (qsinI k) sinRdIv, cosRdIv)

lemma bptIv_mem (k : Fin 4) (h : Bool) : (bptIv k h).Mem (bpt k h) := by
  unfold bptIv bpt; cases h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, cosRdIv_mem⟩
    · have := iscaleZ_mem (qcosI k) sinRdIv_mem; rw [qcosI_cast, mul_comm] at this; exact this
    · have := iscaleZ_mem (qsinI k) sinRdIv_mem; rw [qsinI_cast, mul_comm] at this; exact this
  · simp only [↓reduceIte]
    refine ⟨?_, ?_, cosRdIv_mem⟩
    · have := idivNat_mem (iscaleZ_mem (qcosI k + qcosI (k + 1)) sinRdIv_mem) (d := 2) (by omega)
      simp only [Int.cast_add, qcosI_cast, Int.cast_ofNat] at this; convert this using 1; simp; ring
    · have := idivNat_mem (iscaleZ_mem (qsinI k + qsinI (k + 1)) sinRdIv_mem) (d := 2) (by omega)
      simp only [Int.cast_add, qsinI_cast, Int.cast_ofNat] at this; convert this using 1; simp; ring

def checkVert (b : Box64) (p : Fin 6) (d : Bool) (k : Fin 4) (h : Bool) : Bool :=
  let pr := PR p
  let src := if d then pr.2 else pr.1
  let dst := if d then pr.1 else pr.2
  let M := imm (imT (frameIv b dst)) (frameIv b src)
  let q := imv M (bptIv k h)
  let ins := isub (imul sinRdIv q.2.2) (imul cosRdIv (iadd (iabs q.1) (iabs q.2.1)))
  0 < ins.1

lemma checkVert_sound {b : Box64} {p : Fin 6} {d : Bool} {k : Fin 4} {h : Bool} (T : TabData)
    (hok : checkVert b p d k h = true) :
    ∀ x, (boxOf64 b).Mem x → (GAtom.vert p d k h).Holds T x := by
  intro x hx; unfold checkVert at hok; simp only [decide_eq_true_eq] at hok
  set src := if d then (PR p).2 else (PR p).1
  set dst := if d then (PR p).1 else (PR p).2
  have hM := imm_mem (imT_mem (frameIv_mem hx dst)) (frameIv_mem hx src)
  have hq := imv_mem hM (bptIv_mem k h)
  have hins := isub_mem (imul_mem sinRdIv_mem hq.2.2)
    (imul_mem cosRdIv_mem (iadd_mem (iabs_mem hq.1) (iabs_mem hq.2.1)))
  set qv : Vec3 := ((searchMat x dst)ᵀ * searchMat x src).mulVec (bpt k h)
  have hqv : ∀ (e : Vec3) (j : Fin 3), (∀ i, e i = if i = j then 1 else 0) →
      dot ((searchFrame x src).app (bpt k h)) ((searchFrame x dst).app e) = qv j := by
    intro e j he; rw [searchMat_mulVec, searchMat_mulVec]
    have h1 : dot ((searchMat x src).mulVec (bpt k h)) ((searchMat x dst).mulVec e) = dot qv e := by
      simp only [qv, dot, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [h1]; unfold dot; fin_cases j <;> simp [he]
  have hq0 := hqv ex 0 (fun i => by fin_cases i <;> simp [ex])
  have hq1 := hqv ey 1 (fun i => by fin_cases i <;> simp [ey])
  have hq2 := hqv ez 2 (fun i => by fin_cases i <;> simp [ez])
  change 0 < insideAt (searchFrame x dst) ((searchFrame x src).app (bpt k h))
  unfold insideAt; rw [hq0, hq1, hq2]
  have hlt : (0 : ℝ) < ((isub (imul sinRdIv (imv (imm (imT (frameIv b dst)) (frameIv b src)) (bptIv k h)).2.2)
      (imul cosRdIv (iadd (iabs (imv (imm (imT (frameIv b dst)) (frameIv b src)) (bptIv k h)).1)
      (iabs (imv (imm (imT (frameIv b dst)) (frameIv b src)) (bptIv k h)).2.1)))).1 : ℝ) := by exact_mod_cast hok
  exact pos_of_mul_pos_left (lt_of_lt_of_le hlt hins.1) S_real_pos.le

def cellDLoS : ℤ := 307041569098
def cellDHiS : ℤ := 307041569099

private lemma cellD_bounds :
    (cellDLoS : ℝ) ≤ cellD_q * S_real ∧ cellD_q * S_real ≤ (cellDHiS : ℝ) := by
  simp only [cellDLoS, cellDHiS, cellD_q, S_real_eq]; norm_num

private lemma cell_cover_unit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ π / 2) :
    let u : ℕ := min 89 (Nat.floor (r / cellD_q))
    u < 90 ∧ (u : ℝ) * cellD_q - tpad_q ≤ r ∧ r ≤ ((u + 1 : ℕ) : ℝ) * cellD_q + tpad_q := by
  have hd : 0 < cellD_q := by unfold cellD_q; norm_num
  have ht : (0 : ℝ) ≤ tpad_q := by unfold tpad_q; norm_num
  set u : ℕ := min 89 (Nat.floor (r / cellD_q))
  refine ⟨by omega, ?_, ?_⟩
  · have hle : (u : ℝ) ≤ r / cellD_q :=
      (Nat.cast_le.2 (Nat.min_le_right _ _)).trans (Nat.floor_le (div_nonneg hr0 hd.le))
    linarith [(le_div_iff₀ hd).1 hle]
  · by_cases h89 : Nat.floor (r / cellD_q) < 89
    · have hu : u = Nat.floor (r / cellD_q) := min_eq_right (le_of_lt h89)
      rw [hu]
      have hmul : r ≤ ((Nat.floor (r / cellD_q) + 1 : ℕ) : ℝ) * cellD_q :=
        by have := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (r / cellD_q)); push_cast; linarith
      linarith
    · have hu : u = 89 := min_eq_left (by omega)
      rw [hu]
      have h90 : π / 2 ≤ ((89 + 1 : ℕ) : ℝ) * cellD_q + tpad_q := by
        have hpi := pi_bounds_20.2; unfold cellD_q tpad_q; norm_num at hpi ⊢; linarith
      exact hr1.trans h90

def cellRangeIv (tIv : Iv) : Option (ℤ × ℤ) :=
  if tIv.2 - tIv.1 < piHalfIv.1 then
    let n0 := fdiv tIv.1 piHalfIv.2
    let rem := isub tIv (iscaleZ n0 piHalfIv)
    if -2 * piHalfIv.1 ≤ rem.1 && rem.2 ≤ 3 * piHalfIv.1 then
      let a0 := if 0 ≤ rem.1 then fdiv rem.1 cellDHiS else fdiv rem.1 cellDLoS
      let a1 := if 0 ≤ rem.2 then fdiv rem.2 cellDLoS else fdiv rem.2 cellDHiS
      if a0 ≤ a1 && a1 - a0 ≤ 180 then some (a0, a1) else none
    else none
  else none

lemma cellRangeIv_sound {tIv : Iv} {a0 a1 : ℤ} {θ : ℝ}
    (hθ : tIv.Mem θ) (h : cellRangeIv tIv = some (a0, a1)) :
    ∃ (n : ℤ) (idx : ℤ), a0 ≤ idx ∧ idx ≤ a1 ∧
      let u := (idx.emod 90).toNat
      u < 90 ∧
      (u : ℝ) * cellD_q - tpad_q ≤ θ - (n : ℝ) * (π / 2) ∧
      θ - (n : ℝ) * (π / 2) ≤ ((u + 1 : ℕ) : ℝ) * cellD_q + tpad_q := by
  have hS := S_real_pos
  have hd_pos : 0 < cellD_q := by unfold cellD_q; norm_num
  have hpi2_pos : 0 < π / 2 := half_pos Real.pi_pos
  unfold cellRangeIv at h
  by_cases hw : tIv.2 - tIv.1 < piHalfIv.1
  · simp only [hw, ↓reduceIte] at h
    set n0 := fdiv tIv.1 piHalfIv.2
    set rem := isub tIv (iscaleZ n0 piHalfIv)
    by_cases hmid : (decide (-2 * piHalfIv.1 ≤ rem.1) && decide (rem.2 ≤ 3 * piHalfIv.1)) = true
    · simp only [hmid, ↓reduceIte] at h
      set a0' := if 0 ≤ rem.1 then fdiv rem.1 cellDHiS else fdiv rem.1 cellDLoS
      set a1' := if 0 ≤ rem.2 then fdiv rem.2 cellDLoS else fdiv rem.2 cellDHiS
      by_cases hle : (decide (a0' ≤ a1') && decide (a1' - a0' ≤ 180)) = true
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        have ha0 : a0 = a0' := (Prod.mk.inj h).1.symm
        have ha1 : a1 = a1' := (Prod.mk.inj h).2.symm
        set r := θ - (n0 : ℝ) * (π / 2)
        have hrem : rem.Mem r := isub_mem hθ (iscaleZ_mem n0 piHalfIv_mem)
        set idx : ℤ := ⌊r / cellD_q⌋
        have hidx_lo : (idx : ℝ) * cellD_q ≤ r := (le_div_iff₀ hd_pos).1 (Int.floor_le (r / cellD_q))
        have hidx_hi : r < ((idx : ℝ) + 1) * cellD_q := (div_lt_iff₀ hd_pos).1 (Int.lt_floor_add_one (r / cellD_q))
        have hcd := cellD_bounds
        have hcdLo_pos : (0 : ℝ) < (cellDLoS : ℝ) := by unfold cellDLoS; norm_num
        have hcdHi_pos : (0 : ℝ) < (cellDHiS : ℝ) := by unfold cellDHiS; norm_num
        have ha0_le : a0 ≤ idx := by
          rw [ha0]
          change (if 0 ≤ rem.1 then fdiv rem.1 cellDHiS else fdiv rem.1 cellDLoS) ≤ ⌊r / cellD_q⌋
          rw [Int.le_floor, le_div_iff₀ hd_pos]
          split_ifs with hr1
          · have hf : ((fdiv rem.1 cellDHiS : ℤ) : ℝ) * (cellDHiS : ℝ) ≤ (rem.1 : ℝ) := by
              exact_mod_cast (show (fdiv rem.1 cellDHiS) * cellDHiS ≤ rem.1 by
                change (rem.1 / cellDHiS) * cellDHiS ≤ rem.1
                have := Int.mul_ediv_add_emod rem.1 cellDHiS
                have := Int.emod_nonneg rem.1 (by decide : (cellDHiS : ℤ) ≠ 0)
                nlinarith)
            have hfnn : (0 : ℝ) ≤ ((fdiv rem.1 cellDHiS : ℤ) : ℝ) := by
              exact_mod_cast Int.ediv_nonneg hr1 (by decide : (0 : ℤ) ≤ cellDHiS)
            have h1 : ((fdiv rem.1 cellDHiS : ℤ) : ℝ) * (cellD_q * S_real) ≤ (rem.1 : ℝ) := by nlinarith
            nlinarith [hrem.1]
          · have hf : ((fdiv rem.1 cellDLoS : ℤ) : ℝ) * (cellDLoS : ℝ) ≤ (rem.1 : ℝ) := by
              exact_mod_cast (show (fdiv rem.1 cellDLoS) * cellDLoS ≤ rem.1 by
                change (rem.1 / cellDLoS) * cellDLoS ≤ rem.1
                have := Int.mul_ediv_add_emod rem.1 cellDLoS
                have := Int.emod_nonneg rem.1 (by decide : (cellDLoS : ℤ) ≠ 0)
                nlinarith)
            have hfnp : ((fdiv rem.1 cellDLoS : ℤ) : ℝ) ≤ 0 := by
              exact_mod_cast (show rem.1 / cellDLoS ≤ 0 by
                have hlt : rem.1 < 0 := lt_of_not_ge hr1
                have := Int.mul_ediv_add_emod rem.1 cellDLoS
                have := Int.emod_nonneg rem.1 (by decide : (cellDLoS : ℤ) ≠ 0)
                have hpos : (0 : ℤ) < cellDLoS := by decide
                nlinarith)
            have h1 : ((fdiv rem.1 cellDLoS : ℤ) : ℝ) * (cellD_q * S_real) ≤ (rem.1 : ℝ) := by nlinarith
            nlinarith [hrem.1]
        have hidx_le_a1 : idx ≤ a1 := by
          rw [ha1]
          change ⌊r / cellD_q⌋ ≤ (if 0 ≤ rem.2 then fdiv rem.2 cellDLoS else fdiv rem.2 cellDHiS)
          have hlt_one : r / cellD_q < ((if 0 ≤ rem.2 then fdiv rem.2 cellDLoS else fdiv rem.2 cellDHiS : ℤ) : ℝ) + 1 := by
            rw [div_lt_iff₀ hd_pos]
            split_ifs with hr2
            · have hf : (rem.2 : ℝ) < (((fdiv rem.2 cellDLoS : ℤ) : ℝ) + 1) * (cellDLoS : ℝ) := by
                exact_mod_cast (show rem.2 < (fdiv rem.2 cellDLoS + 1) * cellDLoS by
                  change rem.2 < (rem.2 / cellDLoS + 1) * cellDLoS
                  have := Int.mul_ediv_add_emod rem.2 cellDLoS
                  have := Int.emod_lt_of_pos rem.2 (by decide : (0 : ℤ) < cellDLoS)
                  nlinarith)
              have hfnn : (0 : ℝ) ≤ ((fdiv rem.2 cellDLoS : ℤ) : ℝ) + 1 := by
                have : (0 : ℤ) ≤ rem.2 / cellDLoS := Int.ediv_nonneg hr2 (by decide : (0 : ℤ) ≤ cellDLoS)
                have : (0 : ℝ) ≤ ((fdiv rem.2 cellDLoS : ℤ) : ℝ) := by exact_mod_cast this
                linarith
              nlinarith [hrem.2]
            · have hf : (rem.2 : ℝ) < (((fdiv rem.2 cellDHiS : ℤ) : ℝ) + 1) * (cellDHiS : ℝ) := by
                exact_mod_cast (show rem.2 < (fdiv rem.2 cellDHiS + 1) * cellDHiS by
                  change rem.2 < (rem.2 / cellDHiS + 1) * cellDHiS
                  have := Int.mul_ediv_add_emod rem.2 cellDHiS
                  have := Int.emod_lt_of_pos rem.2 (by decide : (0 : ℤ) < cellDHiS)
                  nlinarith)
              have hfnp : ((fdiv rem.2 cellDHiS : ℤ) : ℝ) + 1 ≤ 0 := by
                have hlt : rem.2 < 0 := lt_of_not_ge hr2
                have : rem.2 / cellDHiS + 1 ≤ 0 := by
                  have := Int.mul_ediv_add_emod rem.2 cellDHiS
                  have := Int.emod_nonneg rem.2 (by decide : (cellDHiS : ℤ) ≠ 0)
                  have hpos : (0 : ℤ) < cellDHiS := by decide
                  nlinarith
                exact_mod_cast this
              nlinarith [hrem.2]
          have hfloor_lt : ⌊r / cellD_q⌋ < (if 0 ≤ rem.2 then fdiv rem.2 cellDLoS else fdiv rem.2 cellDHiS) + 1 := by
            exact_mod_cast (Int.floor_le (r / cellD_q)).trans_lt hlt_one
          omega
        -- Decompose idx = 90 * q + u
        set q : ℤ := idx / 90
        set u : ℕ := (idx.emod 90).toNat
        have hu_lt : u < 90 := by
          have h1 : 0 ≤ idx.emod 90 := Int.emod_nonneg idx (by decide)
          have h2 : idx.emod 90 < 90 := Int.emod_lt_of_pos idx (by decide)
          omega
        have hidx_eq : (idx : ℝ) = 90 * (q : ℝ) + (u : ℝ) := by
          have h1 : 90 * (idx / 90) + idx % 90 = idx := Int.mul_ediv_add_emod idx 90
          have h2 : (u : ℤ) = idx % 90 := Int.toNat_of_nonneg (Int.emod_nonneg idx (by decide))
          have h3 : idx = 90 * q + (u : ℤ) := by linarith
          exact_mod_cast h3
        -- Bound |q| ≤ 4 from -2 * piHalfIv.1 ≤ rem.1 and rem.2 ≤ 3 * piHalfIv.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
        have hq_bd : -4 ≤ q ∧ q ≤ 4 := by
          have hpi := pi_bounds_20
          have hr1 : (-2 * piHalfIv.1 : ℝ) ≤ r * S_real := by
            have : ((-2 * piHalfIv.1 : ℤ) : ℝ) ≤ (rem.1 : ℝ) := by exact_mod_cast hmid.1
            push_cast at this; linarith [hrem.1]
          have hr2 : r * S_real ≤ (3 * piHalfIv.1 : ℝ) := by
            have : (rem.2 : ℝ) ≤ ((3 * piHalfIv.1 : ℤ) : ℝ) := by exact_mod_cast hmid.2
            push_cast at this; linarith [hrem.2]
          have hlo : -3 * (π / 2) ≤ r := by
            have : (-3 * (π / 2)) * S_real ≤ (-2 * piHalfIv.1 : ℝ) := by
              simp only [piHalfIv, S_real_eq]; linarith [hpi.1]
            nlinarith
          have hhi : r ≤ 4 * (π / 2) := by
            have : (3 * piHalfIv.1 : ℝ) ≤ (4 * (π / 2)) * S_real := by
              simp only [piHalfIv, S_real_eq]; linarith [hpi.1]
            nlinarith
          have hq1 : (-4 : ℝ) < (q : ℝ) + 1 := by
            have huR : (u : ℝ) < 90 := by exact_mod_cast hu_lt
            have h90' : 1.5 ≤ (90 : ℝ) * cellD_q := by unfold cellD_q; norm_num
            nlinarith [hidx_hi, hidx_eq, hlo, hpi.2]
          have hq2 : (q : ℝ) < 5 := by
            have huR : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
            have h90' : 1.5 ≤ (90 : ℝ) * cellD_q := by unfold cellD_q; norm_num
            nlinarith [hidx_lo, hidx_eq, hhi, hpi.2]
          have hq1' : -4 < q + 1 := by exact_mod_cast hq1
          have hq2' : q < 5 := by exact_mod_cast hq2
          omega
        have hdiff : |π / 2 - 90 * cellD_q| ≤ tpad_q / 8 := by
          have hpi := pi_bounds_20
          rw [abs_le]; unfold cellD_q tpad_q; constructor <;> linarith [hpi.1, hpi.2]
        have hq_err : |(q : ℝ) * (π / 2 - 90 * cellD_q)| ≤ tpad_q := by
          rw [abs_mul]
          have hqa : |(q : ℝ)| ≤ 4 := by
            rw [abs_le]; exact ⟨by exact_mod_cast hq_bd.1, by exact_mod_cast hq_bd.2⟩
          have ht_pos : (0 : ℝ) ≤ tpad_q := by unfold tpad_q; norm_num
          nlinarith [abs_nonneg (π / 2 - 90 * cellD_q)]
        have hqe := abs_le.1 hq_err
        refine ⟨n0 + q, idx, ha0_le, hidx_le_a1, hu_lt, ?_, ?_⟩
        · have hrew : θ - ((n0 + q : ℤ) : ℝ) * (π / 2) = r - (q : ℝ) * (π / 2) := by push_cast; ring
          rw [hrew]; nlinarith [hidx_lo, hidx_eq, hqe.2]
        · have hrew : θ - ((n0 + q : ℤ) : ℝ) * (π / 2) = r - (q : ℝ) * (π / 2) := by push_cast; ring
          rw [hrew]; push_cast; nlinarith [hidx_hi, hidx_eq, hqe.1]
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hmid, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp [hw] at h

def minTLRow (tls : Array Nat) (u : Nat) (b0 : ℤ) (rem : Nat) (acc : Nat) : Nat :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let v := ((b0 + (rem' : ℤ)).emod 90).toNat
    let val := tls.getD (u * 90 + v) 0
    minTLRow tls u b0 rem' (min acc val)

def minTLGrid (tls : Array Nat) (a0 b0 : ℤ) (nb : Nat) (rem : Nat) (acc : Nat) : Nat :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let u := ((a0 + (rem' : ℤ)).emod 90).toNat
    let acc' := minTLRow tls u b0 nb acc
    minTLGrid tls a0 b0 nb rem' acc'

private lemma minTLRow_le (tls : Array Nat) (u : Nat) (b0 : ℤ) :
    ∀ (rem : Nat) (acc : Nat) (j : ℤ),
      b0 ≤ j → j < b0 + (rem : ℤ) →
      minTLRow tls u b0 rem acc ≤ tls.getD (u * 90 + (j.emod 90).toNat) 0
  | 0, _, _, h1, h2 => by omega
  | rem' + 1, acc, j, h1, h2 => by
    simp only [minTLRow]
    by_cases hj : j = b0 + (rem' : ℤ)
    · subst hj
      have hacc : ∀ (r a : Nat), minTLRow tls u b0 r a ≤ a := by
        intro r; induction r with
        | zero => intro a; exact le_rfl
        | succ r' ih => intro a; exact (ih _).trans (Nat.min_le_left _ _)
      exact (hacc rem' _).trans (Nat.min_le_right _ _)
    · exact minTLRow_le tls u b0 rem' _ j h1 (by omega)

private lemma minTLGrid_le (tls : Array Nat) (a0 b0 : ℤ) (nb : Nat) :
    ∀ (rem : Nat) (acc : Nat) (i j : ℤ),
      a0 ≤ i → i < a0 + (rem : ℤ) → b0 ≤ j → j < b0 + (nb : ℤ) →
      minTLGrid tls a0 b0 nb rem acc ≤ tls.getD (((i.emod 90).toNat) * 90 + (j.emod 90).toNat) 0
  | 0, _, _, _, h1, h2, _, _ => by omega
  | rem' + 1, acc, i, j, h1, h2, h3, h4 => by
    simp only [minTLGrid]
    by_cases hi : i = a0 + (rem' : ℤ)
    · subst hi
      have hacc : ∀ (r a : Nat), minTLGrid tls a0 b0 nb r a ≤ a := by
        intro r; induction r with
        | zero => intro a; exact le_rfl
        | succ r' ih =>
          intro a
          have hrow : ∀ (rb ab : Nat), minTLRow tls ((a0 + (r' : ℤ)).emod 90).toNat b0 rb ab ≤ ab := by
            intro rb; induction rb with
            | zero => intro ab; exact le_rfl
            | succ rb' ihr => intro ab; exact (ihr _).trans (Nat.min_le_left _ _)
          exact (ih _).trans (hrow nb a)
      exact (hacc rem' _).trans (minTLRow_le tls _ b0 nb acc j h3 h4)
    · exact minTLGrid_le tls a0 b0 nb rem' _ i j h1 (by omega) h3 h4

def checkTab (tls : Array Nat) (b : Box64) (p : Fin 6) : Bool :=
  let pr := PR p
  let Fi := frameIv b pr.1; let Fj := frameIv b pr.2
  let G := imm (imT Fi) Fj
  let dd := idot (centerIv b pr.1) (centerIv b pr.2)
  let cz : Iv := (max G.2.2.2.2.1 dd.1, min G.2.2.2.2.2 dd.2)
  if -S_int < cz.1 && cz.2 < S_int then
    match atan2Iv G.2.1.2.2 G.1.2.2, atan2Iv G.2.2.2.1 G.2.2.1 with
    | some beIv, some bpIv =>
      match cellRangeIv (ineg beIv), cellRangeIv (ineg bpIv) with
      | some (a0, a1), some (b0, b1) =>
        let na := (a1 - a0 + 1).toNat
        let nb := (b1 - b0 + 1).toNat
        let mTL := minTLGrid tls a0 b0 nb na 100000000
        let L44 : ℤ := (mTL : ℤ) * 2097152
        L44 ≤ piIv.1 && (scIvG (L44, L44)).1.2 ≤ cz.1
      | _, _ => false
    | _, _ => false
  else false

lemma checkTab_sound {tls : Array Nat} {T : TabData} {b : Box64} {p : Fin 6}
    (hTN : T.TN = 90)
    (hcell : ∀ i, i < 90 → T.cell i = ((i : ℝ) * cellD_q - tpad_q, ((i + 1 : ℕ) : ℝ) * cellD_q + tpad_q))
    (hTL : ∀ i j, i < 90 → j < 90 → T.TL i j = ((tls.getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608)
    (hok : checkTab tls b p = true) :
    ∀ x, (boxOf64 b).Mem x → (GAtom.tab p).Holds T x := by
  intro x hx
  dsimp only [checkTab] at hok
  set pr := PR p
  set Fi := frameIv b pr.1; set Fj := frameIv b pr.2
  set G := imm (imT Fi) Fj
  set dd := idot (centerIv b pr.1) (centerIv b pr.2)
  set cz : Iv := (max G.2.2.2.2.1 dd.1, min G.2.2.2.2.2 dd.2)
  split_ifs at hok with hcz
  cases hbe : atan2Iv G.2.1.2.2 G.1.2.2 with
  | none => rw [hbe] at hok; simp at hok
  | some beIv =>
    rw [hbe] at hok
    cases hbp : atan2Iv G.2.2.2.1 G.2.2.1 with
    | none => rw [hbp] at hok; simp at hok
    | some bpIv =>
      rw [hbp] at hok; dsimp only at hok
      cases hra : cellRangeIv (ineg beIv) with
      | none => rw [hra] at hok; simp at hok
      | some ab =>
        rcases ab with ⟨a0, a1⟩
        rw [hra] at hok
        cases hrb : cellRangeIv (ineg bpIv) with
        | none => rw [hrb] at hok; simp at hok
        | some cd =>
          rcases cd with ⟨b0, b1⟩
          rw [hrb] at hok; dsimp only at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨hLpi, hcosL⟩
          have hcz1 : -S_int < cz.1 := of_decide_eq_true (Bool.and_eq_true_iff.1 hcz).1
          have hcz2 : cz.2 < S_int := of_decide_eq_true (Bool.and_eq_true_iff.1 hcz).2
          set Gm : M3 := (searchMat x pr.1)ᵀ * searchMat x pr.2
          have hGm_mem : G.Mem Gm := imm_mem (imT_mem (frameIv_mem hx pr.1)) (frameIv_mem hx pr.2)
          have hdd_eq : dot (gaugeSquare x pr.1).c (gaugeSquare x pr.2).c = Gm 2 2 := by
            have hc : ∀ k, (gaugeSquare x k).c = (searchMat x k).mulVec ez := by
              intro k
              have h1 : (gaugeSquare x k).c = (searchFrame x k).app ez := by
                show (searchFrame x k).app ((rotZ (π / 4)).app ez) = _
                have hz : (rotZ (π / 4)).app ez = ez := by funext j; fin_cases j <;> simp [rotZ, ez]
                rw [hz]
              rw [h1, searchMat_mulVec]
            rw [hc, hc]; simp [Gm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, dot, ez, Fin.sum_univ_three]
          have hdd_mem : dd.Mem (Gm 2 2) := by rw [← hdd_eq]; exact idot_mem (centerIv_mem hx pr.1) (centerIv_mem hx pr.2)
          have hcz_mem : cz.Mem (Gm 2 2) := by
            refine ⟨?_, ?_⟩
            · simp only [cz, Int.cast_max]; exact max_le hGm_mem.2.2.2.2.2.2.2.2.1 hdd_mem.1
            · simp only [cz, Int.cast_min]; exact le_min hGm_mem.2.2.2.2.2.2.2.2.2 hdd_mem.2
          have hS := S_real_pos
          have hGm22_gt : -1 < Gm 2 2 := by
            have h1 : (-S_int : ℝ) < (cz.1 : ℝ) := by exact_mod_cast hcz1
            have : -1 * S_real < Gm 2 2 * S_real := by simp only [S_real]; linarith [hcz_mem.1]
            exact lt_of_mul_lt_mul_right this hS.le
          have hGm22_lt : Gm 2 2 < 1 := by
            have h1 : (cz.2 : ℝ) < (S_int : ℝ) := by exact_mod_cast hcz2
            have : Gm 2 2 * S_real < 1 * S_real := by simp only [S_real]; linarith [hcz_mem.2]
            exact lt_of_mul_lt_mul_right this hS.le
          set w : ℝ := arccos (Gm 2 2)
          have hw0 : 0 ≤ w := arccos_nonneg _
          have hw1 : w ≤ π := arccos_le_pi _
          have hcosw : cos w = Gm 2 2 := cos_arccos hGm22_gt.le hGm22_lt.le
          have hsinw_pos : 0 < sin w := by
            have h0 : 0 < w := by
              rw [← arccos_one]; exact arccos_lt_arccos hGm22_gt.le hGm22_lt le_rfl
            have h1 : w < π := by
              rw [← arccos_neg_one]; exact arccos_lt_arccos le_rfl hGm22_gt hGm22_lt.le
            exact sin_pos_of_pos_of_lt_pi h0 h1
          have hOrth : Orth Gm := (orth_searchMat x pr.1).tr.mul (orth_searchMat x pr.2)
          have hcol2 : Gm 0 2 ^ 2 + Gm 1 2 ^ 2 = sin w ^ 2 := by
            have h22 : (Gmᵀ * Gm) 2 2 = 1 := by rw [hOrth]; rfl
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h22
            have hsc := sin_sq_add_cos_sq w; rw [hcosw] at hsc; nlinarith
          have hrow2 : Gm 2 0 ^ 2 + Gm 2 1 ^ 2 = sin w ^ 2 := by
            have h22 : (Gm * Gmᵀ) 2 2 = 1 := by rw [hOrth.mul_tr]; rfl
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h22
            have hsc := sin_sq_add_cos_sq w; rw [hcosw] at hsc; nlinarith
          obtain ⟨be, hbe_mem, h02, h12⟩ := atan2Iv_sound hGm_mem.2.2.1 hGm_mem.2.2.2.2.2.1 hsinw_pos hcol2 hbe
          obtain ⟨bp, hbp_mem, h20, h21⟩ := atan2Iv_sound hGm_mem.2.2.2.2.2.2.1 hGm_mem.2.2.2.2.2.2.2.1 hsinw_pos hrow2 hbp
          obtain ⟨na, ia, hia0, hia1, hu90, ha1, ha2⟩ := cellRangeIv_sound (ineg_mem hbe_mem) hra
          obtain ⟨nb', ib, hib0, hib1, hv90, hb1, hb2⟩ := cellRangeIv_sound (ineg_mem hbp_mem) hrb
          set u := (ia.emod 90).toNat; set v := (ib.emod 90).toNat
          set na' := (a1 - a0 + 1).toNat; set nb_n := (b1 - b0 + 1).toNat
          set mTL := minTLGrid tls a0 b0 nb_n na' 100000000
          have hmTL_le : mTL ≤ tls.getD (u * 90 + v) 0 :=
            minTLGrid_le tls a0 b0 nb_n na' 100000000 ia ib hia0 (by omega) hib0 (by omega)
          set L : ℝ := (mTL : ℝ) / 8388608
          have hL_nn : 0 ≤ L := by positivity
          have hL44_eq : (((mTL : ℤ) * 2097152 : ℤ) : ℝ) = L * S_real := by
            simp only [L, S_real_eq, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]; ring
          have hL_le_pi : L ≤ π := by
            have h1 : (((mTL : ℤ) * 2097152 : ℤ) : ℝ) ≤ (piIv.1 : ℝ) := by exact_mod_cast hLpi
            rw [hL44_eq] at h1; nlinarith [piIv_mem.1]
          have hL_mem : Iv.Mem ((mTL : ℤ) * 2097152, (mTL : ℤ) * 2097152) L := by
            simp only [Iv.Mem, hL44_eq]; exact ⟨le_rfl, le_rfl⟩
          have hcosL_mem := (scIvG_mem hL_mem).1
          have hcosL_le : cos L ≤ cos w := by
            have h1 : ((scIvG ((mTL : ℤ) * 2097152, (mTL : ℤ) * 2097152)).1.2 : ℝ) ≤ (cz.1 : ℝ) := by exact_mod_cast hcosL
            have h2 : cos L * S_real ≤ Gm 2 2 * S_real := hcosL_mem.2.trans (h1.trans hcz_mem.1)
            rw [hcosw]; exact le_of_mul_le_mul_right h2 hS
          have hw_le_L : w ≤ L := by
            by_contra hlt; have := cos_lt_cos_of_nonneg_of_le_pi hL_nn hw1 (lt_of_not_ge hlt); linarith
          have hw_le_TL : w ≤ T.TL u v := by
            rw [hTL u v hu90 hv90]
            have : L ≤ ((tls.getD (u * 90 + v) 0 : Nat) : ℝ) / 8388608 := by
              apply div_le_div_of_nonneg_right (by exact_mod_cast hmTL_le) (by norm_num)
            exact hw_le_L.trans this
          have hcell_u := hcell u hu90; have hcell_v := hcell v hv90
          exact tabHolds_of_zyz hw0 hw1 hsinw_pos hcosw.symm h02 h12 h20 h21 na nb' u v
            (by omega) (by omega) (by rw [hcell_u]; exact ha1) (by rw [hcell_u]; exact ha2)
            (by rw [hcell_v]; exact hb1) (by rw [hcell_v]; exact hb2) hw_le_TL

def collarTermHi (A : Iv33) (Fq : Iv33) (Kq : Fin 4) (FSTqT : Iv33) : Option ℤ :=
  let Rq := imm (imm (imm A Fq) (mRzqIv Kq)) FSTqT
  let c := idivNat (isub (iadd (iadd Rq.1.1 Rq.2.1.2.1) Rq.2.2.2.2) iv1) 2
  if 0 < c.1 then
    let s0 := idivNat (isub Rq.2.2.2.1 Rq.2.1.2.2) 2
    let s1 := idivNat (isub Rq.1.2.2 Rq.2.2.1) 2
    let s2 := idivNat (isub Rq.2.1.1 Rq.1.2.1) 2
    let ssq := iadd (iadd (isqr s0) (isqr s1)) (isqr s2)
    let sHi := isqrtHi ssq.2
    let tHi := cdiv (sHi * S_int) c.1
    let thHi := (atanPt tHi).2
    some (cdiv (thHi * thHi) S_int)
  else none

private lemma collarTermHi_sound {A Fq FSTqT : Iv33} {Am Fqm FSTqTm : M3} {Kq : Fin 4} {sqHi : ℤ}
    (hA : A.Mem Am) (hF : Fq.Mem Fqm) (hFST : FSTqT.Mem FSTqTm)
    (hok : collarTermHi A Fq Kq FSTqT = some sqHi) :
    let Rq := Am * Fqm * mRzq Kq * FSTqTm
    0 < cosAng Rq ∧ angleOf Rq ^ 2 * S_real ≤ (sqHi : ℝ) := by
  have hS := S_real_pos
  unfold collarTermHi at hok
  set RqI := imm (imm (imm A Fq) (mRzqIv Kq)) FSTqT
  set cI := idivNat (isub (iadd (iadd RqI.1.1 RqI.2.1.2.1) RqI.2.2.2.2) iv1) 2
  dsimp only at hok
  split_ifs at hok with hcpos
  injection hok with hsq; subst hsq
  set Rq := Am * Fqm * mRzq Kq * FSTqTm
  have hRq : RqI.Mem Rq := imm_mem (imm_mem (imm_mem hA hF) (mRzqIv_mem Kq)) hFST
  have hcI : cI.Mem (cosAng Rq) := by
    have h := idivNat_mem (isub_mem (iadd_mem (iadd_mem hRq.1 hRq.2.2.2.2.1) hRq.2.2.2.2.2.2.2.2) iv1_mem) (d := 2) (by omega)
    convert h using 1; unfold cosAng; ring
  have hcos_pos : 0 < cosAng Rq :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast hcpos) hcI.1) hS.le
  refine ⟨hcos_pos, ?_⟩
  set s0I := idivNat (isub RqI.2.2.2.1 RqI.2.1.2.2) 2
  set s1I := idivNat (isub RqI.1.2.2 RqI.2.2.1) 2
  set s2I := idivNat (isub RqI.2.1.1 RqI.1.2.1) 2
  have hs0 : s0I.Mem ((Rq 2 1 - Rq 1 2) * (1 / 2)) := by
    convert idivNat_mem (isub_mem hRq.2.2.2.2.2.2.2.1 hRq.2.2.2.2.2.1) (d := 2) (by omega) using 1; ring
  have hs1 : s1I.Mem ((Rq 0 2 - Rq 2 0) * (1 / 2)) := by
    convert idivNat_mem (isub_mem hRq.2.2.1 hRq.2.2.2.2.2.2.1) (d := 2) (by omega) using 1; ring
  have hs2 : s2I.Mem ((Rq 1 0 - Rq 0 1) * (1 / 2)) := by
    convert idivNat_mem (isub_mem hRq.2.2.2.1 hRq.2.1) (d := 2) (by omega) using 1; ring
  set ssqI := iadd (iadd (isqr s0I) (isqr s1I)) (isqr s2I)
  have hssq := iadd_mem (iadd_mem (isqr_mem hs0) (isqr_mem hs1)) (isqr_mem hs2)
  have hssq_nn : 0 ≤ ((Rq 2 1 - Rq 1 2) * (1 / 2)) ^ 2 + ((Rq 0 2 - Rq 2 0) * (1 / 2)) ^ 2 + ((Rq 1 0 - Rq 0 1) * (1 / 2)) ^ 2 := by positivity
  have hsHi := isqrtHi_sound hssq_nn hssq.2
  set sHi := isqrtHi ssqI.2
  set tHi := cdiv (sHi * S_int) cI.1
  have ht_le : sinAng Rq / cosAng Rq ≤ (tHi : ℝ) / S_real := by
    have hc1 := le_cdiv_mul (sHi * S_int) hcpos
    have hcn : (0 : ℝ) ≤ (tHi : ℝ) := by
      have hsn : (0 : ℝ) ≤ (sHi : ℝ) := by exact_mod_cast isqrtHi_nonneg ssqI.2
      have hc1' : (sHi : ℝ) * S_real ≤ (tHi : ℝ) * (cI.1 : ℝ) := by simpa [Int.cast_mul, S_real] using hc1
      have hcposR : (0 : ℝ) < (cI.1 : ℝ) := by exact_mod_cast hcpos
      nlinarith
    rw [div_le_div_iff₀ hcos_pos hS]
    have h1 : sinAng Rq * S_real * S_real ≤ (sHi : ℝ) * S_real := by unfold sinAng; exact mul_le_mul_of_nonneg_right hsHi hS.le
    have h2 : (sHi : ℝ) * S_real ≤ (tHi : ℝ) * (cI.1 : ℝ) := by simpa [Int.cast_mul, S_real] using hc1
    have h3 : (tHi : ℝ) * (cI.1 : ℝ) ≤ (tHi : ℝ) * (cosAng Rq * S_real) := mul_le_mul_of_nonneg_left hcI.1 hcn
    have h13 : (sinAng Rq * S_real) * S_real ≤ (tHi : ℝ) * cosAng Rq * S_real := by linarith
    exact le_of_mul_le_mul_right h13 hS
  have hang_nn : 0 ≤ angleOf Rq := arctan_nonneg.2 (div_nonneg (sqrt_nonneg _) hcos_pos.le)
  have hang_le : angleOf Rq * S_real ≤ ((atanPt tHi).2 : ℝ) :=
    (mul_le_mul_of_nonneg_right (arctan_strictMono.monotone ht_le) hS.le).trans (atanPt_mem tHi).2
  have hth_nn : (0 : ℝ) ≤ ((atanPt tHi).2 : ℝ) := (mul_nonneg hang_nn hS.le).trans hang_le
  have hsq_le := le_cdiv_mul ((atanPt tHi).2 * (atanPt tHi).2) S_int_pos
  have hsq_le' : ((atanPt tHi).2 : ℝ) ^ 2 ≤ ((cdiv ((atanPt tHi).2 * (atanPt tHi).2) S_int : ℤ) : ℝ) * S_real := by
    simpa [sq, Int.cast_mul, S_real] using hsq_le
  have hmul : (angleOf Rq * S_real) ^ 2 ≤ ((atanPt tHi).2 : ℝ) ^ 2 := by nlinarith [mul_nonneg hang_nn hS.le]
  have : angleOf Rq ^ 2 * S_real * S_real ≤ ((cdiv ((atanPt tHi).2 * (atanPt tHi).2) S_int : ℤ) : ℝ) * S_real := by nlinarith
  exact le_of_mul_le_mul_right this hS

def checkCollar (b : Box64) (K0 K1 K2 K3 : Fin 4) : Bool :=
  let A := imm (imm FST44_0 (mRzqIv K0)) (imT (frameIv b 0))
  match collarTermHi A (frameIv b 1) K1 FST44T_1,
        collarTermHi A (frameIv b 2) K2 FST44T_2,
        collarTermHi A (frameIv b 3) K3 FST44T_3 with
  | some s1, some s2, some s3 => s1 + s2 + s3 ≤ rhoCSqLo
  | _, _, _ => false

lemma checkCollar_sound {b : Box64} {K0 K1 K2 K3 : Fin 4} (T : TabData)
    (hok : checkCollar b K0 K1 K2 K3 = true) :
    ∀ x, (boxOf64 b).Mem x → (GAtom.collar ![K0, K1, K2, K3]).Holds T x := by
  intro x hx; unfold checkCollar at hok
  set A := imm (imm FST44_0 (mRzqIv K0)) (imT (frameIv b 0))
  cases h1 : collarTermHi A (frameIv b 1) K1 FST44T_1 with
  | none => simp [h1] at hok
  | some s1 =>
    cases h2 : collarTermHi A (frameIv b 2) K2 FST44T_2 with
    | none => simp [h1, h2] at hok
    | some s2 =>
      cases h3 : collarTermHi A (frameIv b 3) K3 FST44T_3 with
      | none => simp [h1, h2, h3] at hok
      | some s3 =>
        simp only [h1, h2, h3, decide_eq_true_eq] at hok
        set K : Fin 4 → Fin 4 := ![K0, K1, K2, K3]
        have hA : A.Mem (collarA x K) :=
          imm_mem (imm_mem (FST44_mem 0) (mRzqIv_mem K0)) (imT_mem (frameIv_mem hx 0))
        obtain ⟨hc1, hs1⟩ := collarTermHi_sound hA (frameIv_mem hx 1) (imT_mem (FST44_mem 1)) h1
        obtain ⟨hc2, hs2⟩ := collarTermHi_sound hA (frameIv_mem hx 2) (imT_mem (FST44_mem 2)) h2
        obtain ⟨hc3, hs3⟩ := collarTermHi_sound hA (frameIv_mem hx 3) (imT_mem (FST44_mem 3)) h3
        refine ⟨fun q hq => ?_, ?_⟩
        · fin_cases q
          · exact absurd rfl hq
          · exact hc1
          · exact hc2
          · exact hc3
        · have hsum : ((s1 + s2 + s3 : ℤ) : ℝ) ≤ (rhoCSqLo : ℝ) := by exact_mod_cast hok
          push_cast at hsum
          have hle : (angleOf (relRot x K 1) ^ 2 + angleOf (relRot x K 2) ^ 2 + angleOf (relRot x K 3) ^ 2) * S_real ≤ rhoC ^ 2 * S_real := by
            change (angleOf (collarA x K * searchMat x 1 * mRzq K1 * (FST 1)ᵀ) ^ 2 + angleOf (collarA x K * searchMat x 2 * mRzq K2 * (FST 2)ᵀ) ^ 2 + angleOf (collarA x K * searchMat x 3 * mRzq K3 * (FST 3)ᵀ) ^ 2) * S_real ≤ rhoC ^ 2 * S_real
            linarith [hs1, hs2, hs3, rhoCSqLo_bound]
          exact le_of_mul_le_mul_right hle S_real_pos

/-! ### Section 6: Streaming ASCII `ByteArray` global certificate verifier -/

@[inline] def parseDigit (bs : ByteArray) (pos : Nat) (lim : Nat) : Option (Fin lim) :=
  if h : pos < bs.size then
    let b := bs[pos].toNat
    if hge : 48 ≤ b then
      let d := b - 48
      if hlt : d < lim then some ⟨d, hlt⟩ else none
    else none
  else none

def walkGlobal (tls : Array Nat) (bs : ByteArray) (pos : Nat) (b : Box64) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if h : pos < bs.size then
      let ch := bs[pos]
      if ch == 83 then -- 'S'
        let p1 := skipNL bs (pos + 1) 16
        let v := splitVar64 b
        let m := f64Mid (b.lo v) (b.hi v)
        match walkGlobal tls bs p1 (b.setHi v m) fuel with
        | none => none
        | some p2 => walkGlobal tls bs p2 (b.setLo v m) fuel
      else if ch == 109 then -- 'm'
        match parseDigit bs (pos + 2) 6 with
        | some p => if checkMinpair b p then some (skipNL bs (pos + 3) 16) else none
        | none => none
      else if ch == 99 then -- 'c'
        match parseDigit bs (pos + 2) 6 with
        | some p => if checkCap b p then some (skipNL bs (pos + 3) 16) else none
        | none => none
      else if ch == 116 then -- 't'
        match parseDigit bs (pos + 2) 6 with
        | some p => if checkTab tls b p then some (skipNL bs (pos + 3) 16) else none
        | none => none
      else if ch == 118 then -- 'v'
        match parseDigit bs (pos + 2) 6, parseDigit bs (pos + 4) 2,
              parseDigit bs (pos + 6) 4, parseDigit bs (pos + 8) 2 with
        | some p, some d, some k, some hh =>
          if checkVert b p (d.val == 1) k (hh.val == 1) then some (skipNL bs (pos + 9) 16) else none
        | _, _, _, _ => none
      else if ch == 107 then -- 'k'
        match parseDigit bs (pos + 2) 4, parseDigit bs (pos + 4) 4,
              parseDigit bs (pos + 6) 4, parseDigit bs (pos + 8) 4 with
        | some k0, some k1, some k2, some k3 =>
          if checkCollar b k0 k1 k2 k3 then some (skipNL bs (pos + 9) 16) else none
        | _, _, _, _ => none
      else none
    else none

lemma walkGlobal_sound (tls : Array Nat) (T : TabData) (bs : ByteArray)
    (hTN : T.TN = 90)
    (hcell : ∀ i, i < 90 → T.cell i = ((i : ℝ) * cellD_q - tpad_q, ((i + 1 : ℕ) : ℝ) * cellD_q + tpad_q))
    (hTL : ∀ i j, i < 90 → j < 90 → T.TL i j = ((tls.getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608) :
    ∀ (fuel pos pos' : Nat) (b : Box64),
      walkGlobal tls bs pos b fuel = some pos' →
      ∃ gt : GTree, gt.Valid T (boxOf64 b)
  | 0, _, _, _, h => by simp [walkGlobal] at h
  | fuel + 1, pos, pos', b, h => by
    unfold walkGlobal at h
    dsimp only at h
    split_ifs at h with hpos hS hm hc ht hv hk
    · set p1 := skipNL bs (pos + 1) 16
      set v := splitVar64 b
      set m := f64Mid (b.lo v) (b.hi v)
      cases hL : walkGlobal tls bs p1 (b.setHi v m) fuel with
      | none => simp [hL] at h
      | some p2 =>
        simp only [hL] at h
        obtain ⟨gtL, hgtL⟩ := walkGlobal_sound tls T bs hTN hcell hTL fuel p1 p2 (b.setHi v m) hL
        obtain ⟨gtR, hgtR⟩ := walkGlobal_sound tls T bs hTN hcell hTL fuel p2 pos' (b.setLo v m) h
        refine ⟨GTree.node v (f64Val m) gtL gtR, ?_, ?_⟩
        · rwa [← boxOf64_setHi]
        · rwa [← boxOf64_setLo]
    · cases hp : parseDigit bs (pos + 2) 6 with
      | none => simp [hp] at h
      | some p =>
        simp only [hp] at h; split_ifs at h with hchk
        exact ⟨GTree.leaf (.minpair p), checkMinpair_sound T hchk⟩
    · cases hp : parseDigit bs (pos + 2) 6 with
      | none => simp [hp] at h
      | some p =>
        simp only [hp] at h; split_ifs at h with hchk
        exact ⟨GTree.leaf (.cap p), checkCap_sound T hchk⟩
    · cases hp : parseDigit bs (pos + 2) 6 with
      | none => simp [hp] at h
      | some p =>
        simp only [hp] at h; split_ifs at h with hchk
        exact ⟨GTree.leaf (.tab p), checkTab_sound hTN hcell hTL hchk⟩
    · cases hp : parseDigit bs (pos + 2) 6 with
      | none => simp [hp] at h
      | some p =>
        cases hd : parseDigit bs (pos + 4) 2 with
        | none => simp [hp, hd] at h
        | some d =>
          cases hk' : parseDigit bs (pos + 6) 4 with
          | none => simp [hp, hd, hk'] at h
          | some k =>
            cases hh : parseDigit bs (pos + 8) 2 with
            | none => simp [hp, hd, hk', hh] at h
            | some hh' =>
              simp only [hp, hd, hk', hh] at h; split_ifs at h with hchk
              exact ⟨GTree.leaf (.vert p (d.val == 1) k (hh'.val == 1)), checkVert_sound T hchk⟩
    · cases hk0 : parseDigit bs (pos + 2) 4 with
      | none => simp [hk0] at h
      | some k0 =>
        cases hk1 : parseDigit bs (pos + 4) 4 with
        | none => simp [hk0, hk1] at h
        | some k1 =>
          cases hk2 : parseDigit bs (pos + 6) 4 with
          | none => simp [hk0, hk1, hk2] at h
          | some k2 =>
            cases hk3 : parseDigit bs (pos + 8) 4 with
            | none => simp [hk0, hk1, hk2, hk3] at h
            | some k3 =>
              simp only [hk0, hk1, hk2, hk3] at h; split_ifs at h with hchk
              exact ⟨GTree.leaf (.collar ![k0, k1, k2, k3]), checkCollar_sound T hchk⟩

/-- Verify a single ASCII chunk certificate string `s` for `(D0, k)` (skipping its header line). -/
def checkChunk (tls : Array Nat) (D0 k : Nat) (s : String) : Bool :=
  let bs := s.toUTF8
  let p0 := skipNL bs 0 (min bs.size 4096)
  (walkGlobal tls bs p0 (chunkBox64 D0 k) 450).isSome

/-- **Soundness of `checkChunk` (standard axioms only).** -/
theorem checkChunk_sound (tls : Array Nat) (T : TabData)
    (hTN : T.TN = 90)
    (hcell : ∀ i, i < 90 → T.cell i = ((i : ℝ) * cellD_q - tpad_q, ((i + 1 : ℕ) : ℝ) * cellD_q + tpad_q))
    (hTL : ∀ i j, i < 90 → j < 90 → T.TL i j = ((tls.getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608)
    (D0 k : Nat) (s : String) (hok : checkChunk tls D0 k s = true) :
    ∃ gt : GTree, gt.Valid T (boxOf64 (chunkBox64 D0 k)) := by
  dsimp only [checkChunk] at hok
  cases hw : walkGlobal tls s.toUTF8 (skipNL s.toUTF8 0 (min s.toUTF8.size 4096)) (chunkBox64 D0 k) 450 with
  | none => rw [hw] at hok; simp at hok
  | some p' => exact walkGlobal_sound tls T s.toUTF8 hTN hcell hTL 450 _ p' _ hw

/-- Verify a batch of consecutive chunk certificates starting at chunk index `start`. -/
def checkChunkRangeGo (tls : Array Nat) (D0 start : Nat) (certs : Array String) : Nat → Bool
  | 0 => true
  | n + 1 => checkChunk tls D0 (start + n) (certs.getD n "") && checkChunkRangeGo tls D0 start certs n

def checkChunkRange (tls : Array Nat) (D0 start : Nat) (certs : Array String) : Bool :=
  checkChunkRangeGo tls D0 start certs certs.size

private lemma checkChunkRangeGo_sound (tls : Array Nat) (T : TabData)
    (hTN : T.TN = 90)
    (hcell : ∀ i, i < 90 → T.cell i = ((i : ℝ) * cellD_q - tpad_q, ((i + 1 : ℕ) : ℝ) * cellD_q + tpad_q))
    (hTL : ∀ i j, i < 90 → j < 90 → T.TL i j = ((tls.getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608)
    (D0 start : Nat) (certs : Array String) :
    ∀ (n : Nat), checkChunkRangeGo tls D0 start certs n = true →
      ∀ i < n, ∃ gt : GTree, gt.Valid T (boxOf64 (chunkBox64 D0 (start + i)))
  | 0, _, _, hi => by omega
  | n + 1, h, i, hi => by
    simp only [checkChunkRangeGo, Bool.and_eq_true] at h
    by_cases heq : i = n
    · subst heq; exact checkChunk_sound tls T hTN hcell hTL D0 (start + i) _ h.1
    · exact checkChunkRangeGo_sound tls T hTN hcell hTL D0 start certs n h.2 i (by omega)

/-- **Soundness of `checkChunkRange` (standard axioms only).** -/
theorem checkChunkRange_sound (tls : Array Nat) (T : TabData)
    (hTN : T.TN = 90)
    (hcell : ∀ i, i < 90 → T.cell i = ((i : ℝ) * cellD_q - tpad_q, ((i + 1 : ℕ) : ℝ) * cellD_q + tpad_q))
    (hTL : ∀ i j, i < 90 → j < 90 → T.TL i j = ((tls.getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608)
    (D0 start : Nat) (certs : Array String) (hok : checkChunkRange tls D0 start certs = true) :
    ∀ k, start ≤ k → k < start + certs.size → ∃ gt : GTree, gt.Valid T (boxOf64 (chunkBox64 D0 k)) := by
  intro k h1 h2
  have h := checkChunkRangeGo_sound tls T hTN hcell hTL D0 start certs certs.size hok (k - start) (by omega)
  rwa [show start + (k - start) = k by omega] at h


/-- One-step binary split assembly for splitting any huge chunk (e.g. `c03024.cert`, `c02832.cert`)
    adaptively at `S` nodes down to a target byte size. -/
theorem valid_of_split (T : TabData) (b : Box64)
    (hL : ∃ gt : GTree, gt.Valid T (boxOf64 (b.setHi (splitVar64 b) (f64Mid (b.lo (splitVar64 b)) (b.hi (splitVar64 b))))))
    (hR : ∃ gt : GTree, gt.Valid T (boxOf64 (b.setLo (splitVar64 b) (f64Mid (b.lo (splitVar64 b)) (b.hi (splitVar64 b)))))) :
    ∃ gt : GTree, gt.Valid T (boxOf64 b) := by
  let v := splitVar64 b
  let m := f64Mid (b.lo v) (b.hi v)
  obtain ⟨gtL, hgtL⟩ := hL
  obtain ⟨gtR, hgtR⟩ := hR
  refine ⟨GTree.node v (f64Val m) gtL gtR, ?_, ?_⟩
  · rwa [← boxOf64_setHi]
  · rwa [← boxOf64_setLo]

/-- Box for sub-chunk `sub < 2^ds` inside chunk `(D0, k)`. -/
def subchunkBox64 (D0 k ds sub : Nat) : Box64 :=
  chunkBox64Go (chunkBox64 D0 k) ds sub

/-- Assemble `2^ds` sub-chunks of chunk `(D0, k)` into a valid `GTree` for chunk `(D0, k)`. -/
theorem valid_of_subchunks (T : TabData) (D0 k ds : Nat)
    (h : ∀ sub < 2 ^ ds, ∃ gt : GTree, gt.Valid T (boxOf64 (subchunkBox64 D0 k ds sub))) :
    ∃ gt : GTree, gt.Valid T (boxOf64 (chunkBox64 D0 k)) :=
  valid_of_chunksGo T ds (chunkBox64 D0 k) h

/-- Verify a preorder subtree certificate `s` (with no header line, or with header line skipped when
    `skipHeader = true`) on an arbitrary box `b : Box64`. -/
def checkBoxChunk (tls : Array Nat) (b : Box64) (s : String) (skipHeader : Bool := false) : Bool :=
  let bs := s.toUTF8
  let p0 := if skipHeader then skipNL bs 0 (min bs.size 4096) else 0
  (walkGlobal tls bs p0 b 450).isSome

/-- **Soundness of `checkBoxChunk` (standard axioms only).** -/
theorem checkBoxChunk_sound (tls : Array Nat) (T : TabData)
    (hTN : T.TN = 90)
    (hcell : ∀ i, i < 90 → T.cell i = ((i : ℝ) * cellD_q - tpad_q, ((i + 1 : ℕ) : ℝ) * cellD_q + tpad_q))
    (hTL : ∀ i j, i < 90 → j < 90 → T.TL i j = ((tls.getD (i * 90 + j) 0 : Nat) : ℝ) / 8388608)
    (b : Box64) (s : String) (skipHeader : Bool) (hok : checkBoxChunk tls b s skipHeader = true) :
    ∃ gt : GTree, gt.Valid T (boxOf64 b) := by
  dsimp only [checkBoxChunk] at hok
  cases hw : walkGlobal tls s.toUTF8 (if skipHeader then skipNL s.toUTF8 0 (min s.toUTF8.size 4096) else 0) b 450 with
  | none => rw [hw] at hok; simp at hok
  | some p' => exact walkGlobal_sound tls T s.toUTF8 hTN hcell hTL 450 _ p' _ hw

end FourSqExact.GlobalCheck
