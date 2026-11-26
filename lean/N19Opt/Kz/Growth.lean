/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Growth at an exact KKT point. If `Fk L zb = 0` (so `e_u + Σ λₙ ∇gₙ(zb) = 0`, `gₙ(zb) = 0` with
  `λₙ = zb (55 + n) / D`) and `P` satisfies `gₙ(P) ≤ 0`, then for any weights `η` with
  `σₙ = λₙ + ηₙ ℓₙ / D² ≥ 0` (`ℓₙ = ∇gₙ(zb)·(P - zb)`):
    `P 0 - zb 0 ≥ Σ_{c,d<55} Qr c d (P c - zb c) (P d - zb d)`,
  `Qr c d = Σₙ Σₜ Σₜ' [gl t = c][gl t' = d] (ηₙ grₜ grₜ' / D² + σₙ Uₜₜ'(P, zb, zb))`.
-/
module

public import N19Opt.Kz.Kkt
public meta import N19Opt.Kz.Kkt

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Finset

noncomputable section

/-- Local displacement. -/
def dl (q : Cn) (P zb : ℕ → ℝ) (t : ℕ) : ℝ := loc q P t - loc q zb t

def ell (q : Cn) (P zb : ℕ → ℝ) : ℝ := ∑ t ∈ range 7, gr q.e (loc q zb) t * dl q P zb t

def qd (q : Cn) (P zb : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range 7, ∑ t' ∈ range 7, U q.e (loc q P) (loc q zb) (loc q zb) t t' * dl q P zb t' * dl q P zb t

lemma ev_expand (q : Cn) (hq : wf 7 q.e) (P zb : ℕ → ℝ) :
    ev q.e (loc q P) = ev q.e (loc q zb) + ell q P zb + qd q P zb := by
  have h := expand 7 q.e hq (loc q zb) (dl q P zb)
  have e : (fun j => loc q zb j + dl q P zb j) = loc q P := by funext j; unfold dl; ring
  rw [e] at h; rw [h]; rfl

/-- `u(P) - u(zb) = -Σ λₙ ℓₙ` from the stationarity rows. -/
lemma du_eq (L : List Cn) (zb P : ℕ → ℝ) (hz : ∀ j < 55, Fk L zb j = 0) :
    P 0 - zb 0 = -∑ n ∈ range L.length, zb (55 + n) / Dsc * ell (L.getD n dC) P zb := by
  have hrow : ∀ j ∈ range 55, ind j 0 * (P j - zb j) =
      -∑ n ∈ range L.length, zb (55 + n) / Dsc * (∑ t ∈ range 7,
        ind (gli (L.getD n dC) t) j * gr (L.getD n dC).e (loc (L.getD n dC) zb) t) * (P j - zb j) := by
    intro j hj
    have := hz j (mem_range.1 hj)
    simp only [Fk, if_pos (mem_range.1 hj)] at this
    have e : ind j 0 = -∑ n ∈ range L.length, zb (55 + n) * gG (L.getD n dC) zb j / Dsc := by linarith
    rw [e, neg_mul, sum_mul]; congr 1
    refine sum_congr rfl fun n _ => ?_; unfold gG; ring
  have h0 : ∑ j ∈ range 55, ind j 0 * (P j - zb j) = P 0 - zb 0 := by
    unfold ind; simp [sum_ite_eq']
  rw [← h0, sum_congr rfl hrow, sum_neg_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold ell dl
  simp only [loc_sub, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_; ring

/-- The growth inequality. -/
theorem growth_ineq (L : List Cn) (hL : ∀ n < L.length, wf 7 (L.getD n dC).e) (zb P : ℕ → ℝ)
    (hz : ∀ i < 55 + L.length, Fk L zb i = 0) (η : ℕ → ℝ)
    (hP : ∀ n < L.length, ev (L.getD n dC).e (loc (L.getD n dC) P) ≤ 0)
    (hσ : ∀ n < L.length, 0 ≤ zb (55 + n) / Dsc + η n / Dsc ^ 2 * ell (L.getD n dC) P zb) :
    ∑ n ∈ range L.length, (η n / Dsc ^ 2 * ell (L.getD n dC) P zb ^ 2 +
      (zb (55 + n) / Dsc + η n / Dsc ^ 2 * ell (L.getD n dC) P zb) * qd (L.getD n dC) P zb) ≤ P 0 - zb 0 := by
  rw [du_eq L zb P (fun j hj => hz j (by omega)), ← sum_neg_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn' := mem_range.1 hn
  have hg0 : ev (L.getD n dC).e (loc (L.getD n dC) zb) = 0 := by
    have := hz (55 + n) (by omega)
    simp only [Fk, show ¬ (55 + n < 55) by omega, if_false, show 55 + n - 55 = n by omega] at this
    have hD : Dsc ≠ 0 := by unfold Dsc; positivity
    exact (div_eq_zero_iff.1 this).resolve_right hD
  have hexp := ev_expand (L.getD n dC) (hL n hn') P zb
  rw [hg0, zero_add] at hexp
  have hPn := hP n hn'
  have hs := hσ n hn'
  rw [hexp] at hPn
  nlinarith [mul_nonneg hs (neg_nonneg.2 hPn)]

/-- Rewriting the right side as a quadratic form in `P - zb`. -/
def Qr (L : List Cn) (zb P : ℕ → ℝ) (η : ℕ → ℝ) (c d : ℕ) : ℝ :=
  ∑ n ∈ range L.length, ∑ t ∈ range 7, ∑ t' ∈ range 7,
    ind (gli (L.getD n dC) t) c * ind (gli (L.getD n dC) t') d *
      (η n / Dsc ^ 2 * gr (L.getD n dC).e (loc (L.getD n dC) zb) t *
          gr (L.getD n dC).e (loc (L.getD n dC) zb) t' +
        (zb (55 + n) / Dsc + η n / Dsc ^ 2 * ell (L.getD n dC) P zb) *
          U (L.getD n dC).e (loc (L.getD n dC) P) (loc (L.getD n dC) zb) (loc (L.getD n dC) zb) t' t)

lemma quad4 (W a : ℕ → ℕ → ℝ) (y : ℕ → ℝ) :
    ∑ t ∈ range 7, ∑ t' ∈ range 7, W t t' * (∑ c ∈ range 55, a t c * y c) * (∑ d ∈ range 55, a t' d * y d) =
      ∑ c ∈ range 55, ∑ d ∈ range 55, (∑ t ∈ range 7, ∑ t' ∈ range 7, a t c * a t' d * W t t') * y c * y d := by
  have h1 : ∀ t t', W t t' * (∑ c ∈ range 55, a t c * y c) * (∑ d ∈ range 55, a t' d * y d) =
      ∑ c ∈ range 55, ∑ d ∈ range 55, a t c * a t' d * W t t' * y c * y d := by
    intro t t'; rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_; rw [mul_sum]; refine sum_congr rfl fun d _ => ?_; ring
  simp only [h1, sum_mul]
  calc ∑ t ∈ range 7, ∑ t' ∈ range 7, ∑ c ∈ range 55, ∑ d ∈ range 55, a t c * a t' d * W t t' * y c * y d
      = ∑ t ∈ range 7, ∑ c ∈ range 55, ∑ d ∈ range 55, ∑ t' ∈ range 7, a t c * a t' d * W t t' * y c * y d :=
        sum_congr rfl fun t _ => (sum_comm).trans (sum_congr rfl fun c _ => sum_comm)
    _ = ∑ c ∈ range 55, ∑ t ∈ range 7, ∑ d ∈ range 55, ∑ t' ∈ range 7, a t c * a t' d * W t t' * y c * y d :=
        sum_comm
    _ = ∑ c ∈ range 55, ∑ d ∈ range 55, ∑ t ∈ range 7, ∑ t' ∈ range 7, a t c * a t' d * W t t' * y c * y d :=
        sum_congr rfl fun c _ => sum_comm

lemma quad_one (q : Cn) (zb P : ℕ → ℝ) (η σ : ℝ) :
    η / Dsc ^ 2 * ell q P zb ^ 2 + σ * qd q P zb =
      ∑ c ∈ range 55, ∑ d ∈ range 55, (∑ t ∈ range 7, ∑ t' ∈ range 7,
        ind (gli q t) c * ind (gli q t') d * (η / Dsc ^ 2 * gr q.e (loc q zb) t * gr q.e (loc q zb) t' +
          σ * U q.e (loc q P) (loc q zb) (loc q zb) t' t)) * (P c - zb c) * (P d - zb d) := by
  rw [← quad4 _ (fun t c => ind (gli q t) c) (fun c => P c - zb c)]
  simp only [← loc_sub]
  change _ = ∑ t ∈ range 7, ∑ t' ∈ range 7, _ * dl q P zb t * dl q P zb t'
  unfold ell qd
  have hq : ∑ t ∈ range 7, ∑ t' ∈ range 7, U q.e (loc q P) (loc q zb) (loc q zb) t t' * dl q P zb t' * dl q P zb t =
      ∑ t ∈ range 7, ∑ t' ∈ range 7, U q.e (loc q P) (loc q zb) (loc q zb) t' t * dl q P zb t * dl q P zb t' :=
    sum_comm
  rw [hq, pow_two (∑ t ∈ range 7, gr q.e (loc q zb) t * dl q P zb t), sum_mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t' _ => ?_; ring

lemma quad_eq (L : List Cn) (zb P : ℕ → ℝ) (η : ℕ → ℝ) :
    ∑ n ∈ range L.length, (η n / Dsc ^ 2 * ell (L.getD n dC) P zb ^ 2 +
      (zb (55 + n) / Dsc + η n / Dsc ^ 2 * ell (L.getD n dC) P zb) * qd (L.getD n dC) P zb) =
    ∑ c ∈ range 55, ∑ d ∈ range 55, Qr L zb P η c d * (P c - zb c) * (P d - zb d) := by
  simp only [quad_one]
  unfold Qr
  simp only [sum_mul]
  calc _ = ∑ c ∈ range 55, ∑ n ∈ range L.length, ∑ d ∈ range 55, _ := sum_comm
    _ = _ := sum_congr rfl fun c _ => sum_comm

end

end Kz
end N19Opt
end SphereTriangles
