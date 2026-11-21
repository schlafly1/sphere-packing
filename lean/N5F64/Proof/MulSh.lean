/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Int64Facts
/-!
# The 128-bit multiply-and-shift `mulsh`

For `ua, ub < 2^62` (as naturals `A`, `B'`), `mulsh ua ub up` is `⌊A·B'/2^56⌋` (`up = false`) or `⌈A·B'/2^56⌉`
(`up = true`), unless it saturates, in which case the result is `≥ 2^62` and so is the true quotient.
-/
set_option autoImplicit false

namespace N5F64

lemma and_m32 (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32

lemma and_m24 (x : UInt64) : (x &&& 0xFFFFFF).toNat = x.toNat % 2 ^ 24 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 24

lemma shr32 (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

lemma shr24 (x : UInt64) : (x >>> 24).toNat = x.toNat / 2 ^ 24 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

lemma shl8 (x : UInt64) : (x <<< 8).toNat = x.toNat * 2 ^ 8 % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl

lemma mul_nat {x y : UInt64} (h : x.toNat * y.toNat < 2 ^ 64) : (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

lemma add_nat {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

lemma bne_zero (x : UInt64) : (x != 0) = decide (x.toNat ≠ 0) := by
  rcases Decidable.em (x = 0) with h | h
  · subst h; rfl
  · have : x.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp (by rw [h']; rfl))
    simp [h, this]

/-- the exact value of `mulsh`, or saturation -/
theorem mulsh_spec (ua ub : UInt64) (up : Bool) (ha : ua.toNat < 2 ^ 62) (hb : ub.toNat < 2 ^ 62) :
    let P := ua.toNat * ub.toNat
    ((mulsh ua ub up).toNat = if up then (P + (2 ^ 56 - 1)) / 2 ^ 56 else P / 2 ^ 56) ∨
      (2 ^ 62 ≤ (mulsh ua ub up).toNat ∧ 2 ^ 62 ≤ P / 2 ^ 56) := by
  intro P
  -- digits
  set A := ua.toNat with hA
  set Bn := ub.toNat with hBn
  have ha0 : (ua &&& 0xFFFFFFFF).toNat = A % 2 ^ 32 := and_m32 ua
  have hb0 : (ub &&& 0xFFFFFFFF).toNat = Bn % 2 ^ 32 := and_m32 ub
  have ha1 : (ua >>> 32).toNat = A / 2 ^ 32 := shr32 ua
  have hb1 : (ub >>> 32).toNat = Bn / 2 ^ 32 := shr32 ub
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
  have eP : P = a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := by
    show A * Bn = _; rw [ea, eb]; ring
  -- the machine words
  have hp00 : ((ua &&& (0xFFFFFFFF : UInt64)) * (ub &&& (0xFFFFFFFF : UInt64))).toNat = a0 * b0 := by
    rw [mul_nat] <;> rw [ha0, hb0]; exact l00
  have hm01 : ((ua &&& (0xFFFFFFFF : UInt64)) * (ub >>> (32 : UInt64))).toNat = a0 * b1 := by
    rw [mul_nat] <;> rw [ha0, hb1]; omega
  have hm10 : ((ua >>> (32 : UInt64)) * (ub &&& (0xFFFFFFFF : UInt64))).toNat = a1 * b0 := by
    rw [mul_nat] <;> rw [ha1, hb0]; omega
  have hm11 : ((ua >>> (32 : UInt64)) * (ub >>> (32 : UInt64))).toNat = a1 * b1 := by
    rw [mul_nat] <;> rw [ha1, hb1]; omega
  have hmid : ((ua &&& (0xFFFFFFFF : UInt64)) * (ub >>> (32 : UInt64)) + (ua >>> (32 : UInt64)) * (ub &&& (0xFFFFFFFF : UInt64)) +
      ((ua &&& (0xFFFFFFFF : UInt64)) * (ub &&& (0xFFFFFFFF : UInt64))) >>> (32 : UInt64)).toNat = a0 * b1 + a1 * b0 + a0 * b0 / 2 ^ 32 := by
    rw [add_nat, add_nat, hm01, hm10, shr32, hp00]
    · rw [hm01, hm10]; omega
    · rw [add_nat, hm01, hm10, shr32, hp00]
      · omega
      · rw [hm01, hm10]; omega
  unfold mulsh
  simp only []
  generalize hMid : ((ua &&& (0xFFFFFFFF : UInt64)) * (ub >>> (32 : UInt64)) + (ua >>> (32 : UInt64)) * (ub &&& (0xFFFFFFFF : UInt64)) +
      ((ua &&& (0xFFFFFFFF : UInt64)) * (ub &&& (0xFFFFFFFF : UInt64))) >>> (32 : UInt64)) = mid at hmid ⊢
  generalize hP00 : (ua &&& (0xFFFFFFFF : UInt64)) * (ub &&& (0xFFFFFFFF : UInt64)) = p00 at hp00 ⊢
  generalize hH : (ua >>> (32 : UInt64)) * (ub >>> (32 : UInt64)) = h at hm11 ⊢
  have e54 : (0x40000000000000 : UInt64).toNat = 2 ^ 54 := rfl
  have e62 : (0x4000000000000000 : UInt64).toNat = 2 ^ 62 := rfl
  by_cases hs : h ≥ 0x40000000000000
  · rw [if_pos hs]; right; rw [ge_iff_le, UInt64.le_iff_toNat_le, e54] at hs
    rw [e62]; exact ⟨le_rfl, by rw [eP]; omega⟩
  · rw [if_neg hs]; rw [ge_iff_le, UInt64.le_iff_toNat_le, e54] at hs
    have hq : ((h <<< 8) + mid >>> 24).toNat = a1 * b1 * 2 ^ 8 + mid.toNat / 2 ^ 24 := by
      rw [add_nat] <;> simp only [shl8, shr24, hm11] <;> omega
    have hq' : ((h <<< 8) + mid >>> 24).toNat = P / 2 ^ 56 := by rw [hq, eP, hmid]; omega
    have hrem : P % 2 ^ 56 = (mid.toNat % 2 ^ 24) * 2 ^ 32 + p00.toNat % 2 ^ 32 := by
      rw [eP, hmid, hp00]; omega
    have hr : (((mid &&& 0xFFFFFF) != 0 || (p00 &&& 0xFFFFFFFF) != 0) = true) ↔ P % 2 ^ 56 ≠ 0 := by
      rw [Bool.or_eq_true, bne_zero, bne_zero, decide_eq_true_eq, decide_eq_true_eq, and_m24, and_m32, hrem]
      omega
    left
    cases up with
    | false => simp only [Bool.false_and, Bool.false_eq_true, if_false]; exact hq'
    | true =>
      simp only [Bool.true_and, if_true]
      by_cases h0 : P % 2 ^ 56 ≠ 0
      · rw [if_pos (hr.mpr h0)]
        have e1 : (1 : UInt64).toNat = 1 := rfl
        have hmid64 : mid.toNat < 2 ^ 64 := mid.toNat_lt
        rw [add_nat (by rw [hq, e1]; omega), hq', e1]; omega
      · rw [if_neg (fun h' => h0 (hr.mp h')), hq']; omega

end N5F64
