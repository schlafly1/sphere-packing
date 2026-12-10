/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Four squares, part 4: the conditional upper bound `R_opt(4) < R_T ≤ R₀ + 1/100`.

  Everything that the certified computation supplies is an explicit field of the structure
  `CertificateFacts`, or an explicit hypothesis of a theorem.  There is no `axiom`, `sorry`, or
  `native_decide` in this library.  The fields are of three kinds.

  * Paper lemma (not machine-checked): `gauge`.
  * Checked by computer outside Lean (Python interval search and replay; this is **not**
    `native_decide`): `root`, `root_contains`, `certified`, and the hypothesis `hRT`.
  * Proved in Lean here: coverage of the certificate trees, multi-pass composition, shrinking,
    and the reduction from these facts to the bound on the circumradius.
-/
module

public import FourSquares.Gauge
public meta import FourSquares.Gauge


@[expose] public section

namespace FourSquares

open SphereTriangles SquaresN3

/-- The facts that the four-squares certificate supplies, at the test radius `R_T`.

    * `gauge` (**paper**): every packing at `(s_T, t_T)` can be rotated, reflected, relabeled,
      and re-framed into gauge coordinates in the true domain, with `(0, 1)` a closest pair.  The
      bounds use the inscribed cap (`θ ≥ 2 r_T`) and Tammes' theorem for four points
      (`θ₁ ≤ arccos(−1/3)`).
    * `root`, `root_contains` (**computer, outside Lean**): the binary64 box recorded as the
      union of the 4096 pass-0 chunk roots contains the true domain; `n4_const.py` and
      `n4_chain_check.py` check this with outward-rounded enclosures of `2 r_T`, `arccos(−1/3)`,
      and `π`.
    * `certified` (**computer, outside Lean**): the three-pass certificate.  Each non-survivor
      leaf box contains no admissible configuration.  This is the content of the 5040
      `N4CERT01` files, checked leaf by leaf by `n4_replay.py` / `n4_replay_stream.py`; the
      per-leaf claim also rests on the paper motion lemma and on the soundness of the interval
      arithmetic (IEEE 754 binary64 widened by one ulp, `mpmath.iv` for `sin`, `cos`, `tan`). -/
structure CertificateFacts where
  gauge : ∀ Q : Fin 4 → RegSquare, IsPacking4 sT tT Q →
    ∃ x, trueDomain.Mem x ∧ Admissible sT tT x
  root : Box
  root_contains : ∀ x, trueDomain.Mem x → root.Mem x
  certified : PassCertified (Admissible sT tT) 2 root

/-- No packing of four regular spherical squares at the test radius. -/
theorem no_packing_at_RT (H : CertificateFacts) (Q : Fin 4 → RegSquare) :
    ¬ IsPacking4 sT tT Q := by
  intro hQ
  obtain ⟨x, hx, hadm⟩ := H.gauge Q hQ
  exact PassCertified.excluded 2 H.root H.certified x (H.root_contains x hx) hadm

/-- No packing whose squares are at least as large as the test squares
    (`tan R ≥ tan R_T`, written without division so that `t = 0` is allowed). -/
theorem no_packing_of_tan_le_of (h0 : ∀ Q : Fin 4 → RegSquare, ¬ IsPacking4 sT tT Q) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hR : Real.tan RT * t ≤ Real.sqrt 2 * s) (Q : Fin 4 → RegSquare) :
    ¬ IsPacking4 s t Q := by
  intro hQ
  apply h0 Q
  refine hQ.shrink hs sT_pos ht tT_pos.le ?_
  -- s_T t = t_T (tan R_T / √2) t ≤ t_T s
  rw [sT_eq]
  have h2 : Real.tan RT * t / Real.sqrt 2 ≤ s := by
    rw [div_le_iff₀ sqrt_two_pos]; linarith
  have : tT * (Real.tan RT / Real.sqrt 2) * t = tT * (Real.tan RT * t / Real.sqrt 2) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h2 tT_pos.le
  linarith [mul_comm s tT]

/-- No packing whose squares are at least as large as the test squares
    (`tan R ≥ tan R_T`, written without division so that `t = 0` is allowed). -/
theorem no_packing_of_tan_le (H : CertificateFacts) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hR : Real.tan RT * t ≤ Real.sqrt 2 * s) (Q : Fin 4 → RegSquare) :
    ¬ IsPacking4 s t Q :=
  no_packing_of_tan_le_of (no_packing_at_RT H) hs ht hR Q

/-- From `cos R ≥ … ` to `tan R ≥ tan R_T`: if `R_T ≤ circumradius s t`, then
    `tan R_T · t ≤ √2 · s`. -/
lemma tan_le_of_RT_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (h : RT ≤ circumradius s t) : Real.tan RT * t ≤ Real.sqrt 2 * s := by
  unfold circumradius at h
  set q := Real.sqrt (1 + s ^ 2)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hqq : q ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  set c := t / q with hc
  have hc0 : 0 ≤ c := div_nonneg ht hq0.le
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hq0]
    nlinarith [hqq, hst, hq0, sq_nonneg s, sq_nonneg (t - q)]
  -- cos R_T ≥ c
  have hC : c ≤ Real.cos RT := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi RT_pos.le (Real.arccos_le_pi c) h
    rwa [Real.cos_arccos (by linarith) hc1] at this
  have hcos : 0 < Real.cos RT := Real.cos_pos_of_mem_Ioo ⟨by linarith [RT_pos,
    Real.pi_pos], RT_lt_pi_div_two⟩
  have hsin : 0 ≤ Real.sin RT :=
    Real.sin_nonneg_of_nonneg_of_le_pi RT_pos.le (by linarith [RT_lt_pi_div_two, Real.pi_pos])
  rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_le_iff₀ hcos]
  -- compare squares of the two nonnegative sides
  set C := Real.cos RT
  set S := Real.sin RT
  have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq RT
  have ht2 : t ^ 2 = c ^ 2 * (1 + s ^ 2) := by
    rw [hc, div_pow, hqq, div_mul_cancel₀ _ (by positivity : (1 : ℝ) + s ^ 2 ≠ 0)]
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (S * t) ^ 2 ≤ (Real.sqrt 2 * s * C) ^ 2 := by
    have hcC : c ^ 2 ≤ C ^ 2 := by nlinarith
    have e1 : (S * t) ^ 2 = (1 - C ^ 2) * c ^ 2 * (1 + s ^ 2) := by
      have hS2 : S ^ 2 = 1 - C ^ 2 := by linarith
      rw [mul_pow, ht2, hS2]; ring
    have e2 : (Real.sqrt 2 * s * C) ^ 2 = (1 - c ^ 2) * (1 + s ^ 2) * C ^ 2 := by
      have : (1 - c ^ 2) * (1 + s ^ 2) = 2 * s ^ 2 := by nlinarith [ht2, hst]
      rw [mul_pow, mul_pow, h22]
      linear_combination (-C ^ 2) * this
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hcC (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)
    nlinarith [this]
  have hA : 0 ≤ S * t := mul_nonneg hsin ht
  have hB : 0 ≤ Real.sqrt 2 * s * C := by positivity
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hA, Real.sqrt_sq hB] at this

/-- **Conditional upper bound at the test radius.** Every packing of four congruent regular
    spherical squares has circumradius `< R_T`. -/
theorem circumradius_lt_RT_of (h0 : ∀ Q : Fin 4 → RegSquare, ¬ IsPacking4 sT tT Q) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare)
    (hQ : IsPacking4 s t Q) : circumradius s t < RT := by
  by_contra h
  rw [not_lt] at h
  exact no_packing_of_tan_le_of h0 hs ht (tan_le_of_RT_le hs ht hst h) Q hQ

/-- **Conditional upper bound at the test radius.** Every packing of four congruent regular
    spherical squares has circumradius `< R_T`. -/
theorem circumradius_lt_RT (H : CertificateFacts) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare) (hQ : IsPacking4 s t Q) :
    circumradius s t < RT :=
  circumradius_lt_RT_of (no_packing_at_RT H) hs ht hst Q hQ

/-- **Conditional near-maximal bound.** With the interval fact `R_T ≤ R₀ + 1/100`
    (checked outside Lean: `R₀ + 1/100 − R_T ≈ 3.55 × 10⁻¹⁶`), every packing of four congruent
    regular spherical squares has circumradius `< R₀ + 1/100`.  The matching lower bound
    `R₀ ≤ R_opt(4)` (the exact `D₂` packing) is checked in `ℚ(√2, √τ)` by
    `programs/squares/n4_upper_exact.py` and is not formalized here. -/
theorem circumradius_lt_R0_add (H : CertificateFacts) (hRT : RT ≤ R0 + 1 / 100) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare)
    (hQ : IsPacking4 s t Q) : circumradius s t < R0 + 1 / 100 :=
  lt_of_lt_of_le (circumradius_lt_RT H hs ht hst Q hQ) hRT

end FourSquares
