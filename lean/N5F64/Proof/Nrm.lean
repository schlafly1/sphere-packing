/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.FMul
import N5F64.Proof.Basic
/-!
# The 128-bit squared-norm test `nrmOK`

`nrmOK w n = true` implies `0 ≤ n < 2^62`, `|w_i| < 2^62` and `w_x² + w_y² + w_z² ≤ n²` (exactly, in `Int`).
The driver computes `n` (an integer square root); the checker only validates it, so a wrong `n` rejects.
-/
set_option autoImplicit false

namespace N5F64

/-- the high word of the 128-bit product, for factors `< 2^62` -/
theorem umulHi_spec (a b : UInt64) (ha : a.toNat < 2 ^ 62) (hb : b.toNat < 2 ^ 62) :
    (umulHi a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  set A := a.toNat with hA
  set Bn := b.toNat with hBn
  have ha0 : (a &&& 0xFFFFFFFF).toNat = A % 2 ^ 32 := and_m32 a
  have hb0 : (b &&& 0xFFFFFFFF).toNat = Bn % 2 ^ 32 := and_m32 b
  have ha1 : (a >>> 32).toNat = A / 2 ^ 32 := shr32 a
  have hb1 : (b >>> 32).toNat = Bn / 2 ^ 32 := shr32 b
  set a0 := A % 2 ^ 32 with h_a0
  set b0 := Bn % 2 ^ 32 with h_b0
  set a1 := A / 2 ^ 32 with h_a1
  set b1 := Bn / 2 ^ 32 with h_b1
  have ea : A = a1 * 2 ^ 32 + a0 := by omega
  have eb : Bn = b1 * 2 ^ 32 + b0 := by omega
  have la0 : a0 < 2 ^ 32 := by omega
  have lb0 : b0 < 2 ^ 32 := by omega
  have la1 : a1 < 2 ^ 30 := by omega
  have lb1 : b1 < 2 ^ 30 := by omega
  have l00 : a0 * b0 < 2 ^ 64 := by
    calc a0 * b0 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' la0 lb0
      _ = 2 ^ 64 := by norm_num
  have l01 : a0 * b1 < 2 ^ 62 := by
    calc a0 * b1 < 2 ^ 32 * 2 ^ 30 := Nat.mul_lt_mul'' la0 lb1
      _ = 2 ^ 62 := by norm_num
  have l10 : a1 * b0 < 2 ^ 62 := by
    calc a1 * b0 < 2 ^ 30 * 2 ^ 32 := Nat.mul_lt_mul'' la1 lb0
      _ = 2 ^ 62 := by norm_num
  have l11 : a1 * b1 < 2 ^ 60 := by
    calc a1 * b1 < 2 ^ 30 * 2 ^ 30 := Nat.mul_lt_mul'' la1 lb1
      _ = 2 ^ 60 := by norm_num
  have eP : A * Bn = a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := by rw [ea, eb]; ring
  have hp00 : ((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))).toNat = a0 * b0 := by
    rw [mul_nat] <;> rw [ha0, hb0]; exact l00
  have hm01 : ((a &&& (0xFFFFFFFF : UInt64)) * (b >>> (32 : UInt64))).toNat = a0 * b1 := by
    rw [mul_nat] <;> rw [ha0, hb1]; omega
  have hm10 : ((a >>> (32 : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))).toNat = a1 * b0 := by
    rw [mul_nat] <;> rw [ha1, hb0]; omega
  have hm11 : ((a >>> (32 : UInt64)) * (b >>> (32 : UInt64))).toNat = a1 * b1 := by
    rw [mul_nat] <;> rw [ha1, hb1]; omega
  unfold umulHi
  simp only []
  generalize hP00 : (a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64)) = p00 at hp00 ⊢
  generalize hM01 : (a &&& (0xFFFFFFFF : UInt64)) * (b >>> (32 : UInt64)) = m01 at hm01 ⊢
  generalize hM10 : (a >>> (32 : UInt64)) * (b &&& (0xFFFFFFFF : UInt64)) = m10 at hm10 ⊢
  generalize hM11 : (a >>> (32 : UInt64)) * (b >>> (32 : UInt64)) = m11 at hm11 ⊢
  have hmid1 : (m01 + p00 >>> 32).toNat = a0 * b1 + a0 * b0 / 2 ^ 32 := by
    rw [add_nat] <;> rw [hm01, shr32, hp00]; omega
  generalize hMid1 : m01 + p00 >>> 32 = mid1 at hmid1 ⊢
  have hmid : (mid1 + m10).toNat = a0 * b1 + a0 * b0 / 2 ^ 32 + a1 * b0 := by
    rw [add_nat] <;> rw [hmid1, hm10]; omega
  generalize hMid : mid1 + m10 = mid at hmid ⊢
  have nc : ¬ mid < mid1 := by rw [UInt64.lt_iff_toNat_lt, hmid, hmid1]; omega
  rw [if_neg nc]
  have e0 : (0 : UInt64).toNat = 0 := rfl
  rw [add_nat] <;> rw [add_nat] <;> simp only [hm11, shr32, hmid, e0] <;> try omega

lemma sq128 (u : UInt64) (hu : u.toNat < 2 ^ 62) :
    (umulHi u u).toNat * 2 ^ 64 + (u * u).toNat = u.toNat * u.toNat := by
  rw [umulHi_spec u u hu hu, UInt64.toNat_mul]
  omega

lemma hi_lt (u : UInt64) (hu : u.toNat < 2 ^ 62) : (umulHi u u).toNat < 2 ^ 60 := by
  rw [umulHi_spec u u hu hu]
  have : u.toNat * u.toNat < 2 ^ 62 * 2 ^ 62 := Nat.mul_lt_mul'' hu hu
  omega

/-- the three-term 128-bit sum (low words with carries) -/
theorem sum3sq (x y z : UInt64) (hx : x.toNat < 2 ^ 62) (hy : y.toNat < 2 ^ 62) (hz : z.toNat < 2 ^ 62) :
    (umulHi x x + umulHi y y + umulHi z z + (if x * x + y * y < x * x then 1 else 0) +
      (if x * x + y * y + z * z < x * x + y * y then 1 else 0)).toNat * 2 ^ 64 + (x * x + y * y + z * z).toNat =
      x.toNat * x.toNat + y.toNat * y.toNat + z.toNat * z.toNat := by
  have kx := sq128 x hx; have ky := sq128 y hy; have kz := sq128 z hz
  have bx := hi_lt x hx; have by' := hi_lt y hy; have bz := hi_lt z hz
  generalize umulHi x x = hx' at kx bx ⊢
  generalize umulHi y y = hy' at ky by' ⊢
  generalize umulHi z z = hz' at kz bz ⊢
  generalize x * x = l1 at kx ⊢
  generalize y * y = l2 at ky ⊢
  generalize z * z = l3 at kz ⊢
  generalize x.toNat * x.toNat = X at kx ⊢
  generalize y.toNat * y.toNat = Y at ky ⊢
  generalize z.toNat * z.toNat = Z at kz ⊢
  have t1 := l1.toNat_lt; have t2 := l2.toNat_lt; have t3 := l3.toNat_lt
  have es1 : (l1 + l2).toNat = (l1.toNat + l2.toNat) % 2 ^ 64 := UInt64.toNat_add l1 l2
  have es2 : (l1 + l2 + l3).toNat = ((l1 + l2).toNat + l3.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have c1 : (if l1 + l2 < l1 then (1 : UInt64) else 0).toNat = if 2 ^ 64 ≤ l1.toNat + l2.toNat then 1 else 0 := by
    by_cases h : 2 ^ 64 ≤ l1.toNat + l2.toNat
    · rw [if_pos h, if_pos (by rw [UInt64.lt_iff_toNat_lt, es1]; omega)]; rfl
    · rw [if_neg h, if_neg (by rw [UInt64.lt_iff_toNat_lt, es1]; omega)]; rfl
  have c2 : (if l1 + l2 + l3 < l1 + l2 then (1 : UInt64) else 0).toNat =
      if 2 ^ 64 ≤ (l1 + l2).toNat + l3.toNat then 1 else 0 := by
    have t12 := (l1 + l2).toNat_lt
    by_cases h : 2 ^ 64 ≤ (l1 + l2).toNat + l3.toNat
    · rw [if_pos h, if_pos (by rw [UInt64.lt_iff_toNat_lt, es2]; omega)]; rfl
    · rw [if_neg h, if_neg (by rw [UInt64.lt_iff_toNat_lt, es2]; omega)]; rfl
  have c1b : (if l1 + l2 < l1 then (1 : UInt64) else 0).toNat ≤ 1 := by rw [c1]; split_ifs <;> omega
  have c2b : (if l1 + l2 + l3 < l1 + l2 then (1 : UInt64) else 0).toNat ≤ 1 := by rw [c2]; split_ifs <;> omega
  have a1 : (hx' + hy').toNat = hx'.toNat + hy'.toNat := add_nat (by omega)
  have a2 : (hx' + hy' + hz').toNat = hx'.toNat + hy'.toNat + hz'.toNat := by
    rw [add_nat (by rw [a1]; omega), a1]
  have a3 : (hx' + hy' + hz' + (if l1 + l2 < l1 then (1 : UInt64) else 0)).toNat =
      hx'.toNat + hy'.toNat + hz'.toNat + (if l1 + l2 < l1 then (1 : UInt64) else 0).toNat := by
    rw [add_nat (by rw [a2]; omega), a2]
  have a4 : (hx' + hy' + hz' + (if l1 + l2 < l1 then (1 : UInt64) else 0) +
      (if l1 + l2 + l3 < l1 + l2 then (1 : UInt64) else 0)).toNat =
      hx'.toNat + hy'.toNat + hz'.toNat + (if l1 + l2 < l1 then (1 : UInt64) else 0).toNat +
        (if l1 + l2 + l3 < l1 + l2 then (1 : UInt64) else 0).toNat := by
    rw [add_nat (by rw [a3]; omega), a3]
  rw [a4, c1, c2, es2, es1]
  generalize l1.toNat = L1 at *
  generalize l2.toNat = L2 at *
  generalize l3.toNat = L3 at *
  generalize hx'.toNat = H1 at *
  generalize hy'.toNat = H2 at *
  generalize hz'.toNat = H3 at *
  clear c1b c2b c1 c2 a1 a2 a3 a4 es1 es2
  have eT : X + Y + Z = (H1 + H2 + H3) * 2 ^ 64 + L1 + L2 + L3 := by rw [← kx, ← ky, ← kz]; ring
  rw [eT]; clear eT kx ky kz bx by' bz
  generalize H1 + H2 + H3 = H
  by_cases q1 : 2 ^ 64 ≤ L1 + L2
  · rw [if_pos q1]
    by_cases q2 : 2 ^ 64 ≤ (L1 + L2) % 2 ^ 64 + L3
    · rw [if_pos q2]; omega
    · rw [if_neg q2]; omega
  · rw [if_neg q1]
    by_cases q2 : 2 ^ 64 ≤ (L1 + L2) % 2 ^ 64 + L3
    · rw [if_pos q2]; omega
    · rw [if_neg q2]; omega

/-- `uabs` of any `Int64` that passes the `< 2^62` check is its exact magnitude -/
lemma uabs_small {a : Int64} (h : uabs a < 0x4000000000000000) :
    (uabs a).toNat = a.toInt.natAbs ∧ a.toInt.natAbs < 2 ^ 62 := by
  have e62 : (0x4000000000000000 : UInt64).toNat = 2 ^ 62 := rfl
  rw [UInt64.lt_iff_toNat_lt, e62] at h
  by_cases hm : a.toInt = -2 ^ 63
  · have : a = Int64.minValue := Int64.toInt_inj.mp (by rw [hm, Int64.toInt_minValue])
    subst this; exact absurd h (by decide)
  · have hl := Int64.le_toInt a
    have hu := Int64.toInt_le a; rw [Int64.toInt_maxValue] at hu
    have key : (uabs a).toNat = a.toInt.natAbs := by
      unfold uabs
      split_ifs with hn
      · rw [lt_iff, zero_toInt] at hn
        have e : (0 - a).toInt = -a.toInt := by
          rw [Int64.toInt_sub, zero_toInt, zero_sub]; apply bmod64 <;> omega
        have h0 : (0 : Int64) ≤ 0 - a := by rw [le_iff, zero_toInt, e]; omega
        rw [Int64.toNat_toUInt64_of_le h0, ← Int64.toNat_toInt, e]; omega
      · rw [lt_iff, zero_toInt] at hn
        have h0 : (0 : Int64) ≤ a := by rw [le_iff, zero_toInt]; omega
        rw [Int64.toNat_toUInt64_of_le h0, ← Int64.toNat_toInt]; omega
    exact ⟨key, by rw [← key]; exact h⟩

lemma n62_toInt : (0x4000000000000000 : Int64).toInt = 2 ^ 62 := by decide

/-- **soundness of `nrmOK`**: an exact integer inequality `w_x² + w_y² + w_z² ≤ n²` -/
theorem nrmOK_sound {w : W} {n : Int64} (h : nrmOK w n = true) :
    0 ≤ n.toInt ∧ n.toInt < 2 ^ 62 ∧ w.x.toInt.natAbs < 2 ^ 62 ∧ w.y.toInt.natAbs < 2 ^ 62 ∧
      w.z.toInt.natAbs < 2 ^ 62 ∧
      w.x.toInt ^ 2 + w.y.toInt ^ 2 + w.z.toInt ^ 2 ≤ n.toInt ^ 2 := by
  unfold nrmOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn0, hn1⟩, hx⟩, hy⟩, hz⟩, hc⟩ := h
  rw [le_iff, zero_toInt] at hn0; rw [lt_iff, n62_toInt] at hn1
  obtain ⟨ex, bx⟩ := uabs_small hx
  obtain ⟨ey, by'⟩ := uabs_small hy
  obtain ⟨ez, bz⟩ := uabs_small hz
  have bn : Bd n := by unfold Bd; omega
  have en : (uabs n).toNat = n.toInt.natAbs := uabs_toNat bn
  have key := sum3sq (uabs w.x) (uabs w.y) (uabs w.z) (by omega) (by omega) (by omega)
  have kn := sq128 (uabs n) (by omega)
  generalize umulHi (uabs w.x) (uabs w.x) + umulHi (uabs w.y) (uabs w.y) + umulHi (uabs w.z) (uabs w.z) +
      (if uabs w.x * uabs w.x + uabs w.y * uabs w.y < uabs w.x * uabs w.x then 1 else 0) +
      (if uabs w.x * uabs w.x + uabs w.y * uabs w.y + uabs w.z * uabs w.z < uabs w.x * uabs w.x +
        uabs w.y * uabs w.y then 1 else 0) = HI at hc key
  generalize uabs w.x * uabs w.x + uabs w.y * uabs w.y + uabs w.z * uabs w.z = LO at hc key
  generalize umulHi (uabs n) (uabs n) = NH at hc kn
  generalize uabs n * uabs n = NL at hc kn
  have tl := LO.toNat_lt; have tn := NL.toNat_lt
  have hle : HI.toNat * 2 ^ 64 + LO.toNat ≤ NH.toNat * 2 ^ 64 + NL.toNat := by
    rcases hc with c | ⟨c1, c2⟩
    · rw [UInt64.lt_iff_toNat_lt] at c
      have : (HI.toNat + 1) * 2 ^ 64 ≤ NH.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ c
      omega
    · rw [c1]; rw [UInt64.le_iff_toNat_le] at c2; omega
  rw [key, kn, ex, ey, ez, en] at hle
  refine ⟨hn0, hn1, bx, by', bz, ?_⟩
  have hz' : ((w.x.toInt.natAbs * w.x.toInt.natAbs + w.y.toInt.natAbs * w.y.toInt.natAbs +
      w.z.toInt.natAbs * w.z.toInt.natAbs : Nat) : Int) ≤ ((n.toInt.natAbs * n.toInt.natAbs : Nat) : Int) := by
    exact_mod_cast hle
  push_cast at hz'
  simp only [abs_mul_abs_self] at hz'
  nlinarith

/-- the real reading: `‖(R w_x, R w_y, R w_z)‖² ≤ (R n)²`, `0 ≤ R n` -/
theorem nrmOK_real {w : W} {n : Int64} (h : nrmOK w n = true) :
    0 ≤ R n ∧ R w.x ^ 2 + R w.y ^ 2 + R w.z ^ 2 ≤ R n ^ 2 := by
  obtain ⟨h0, -, -, -, -, h⟩ := nrmOK_sound h
  refine ⟨by unfold R; positivity, ?_⟩
  have h' : ((w.x.toInt : ℝ)) ^ 2 + (w.y.toInt : ℝ) ^ 2 + (w.z.toInt : ℝ) ^ 2 ≤ (n.toInt : ℝ) ^ 2 := by
    exact_mod_cast h
  unfold R; rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h' (by positivity)

end N5F64
