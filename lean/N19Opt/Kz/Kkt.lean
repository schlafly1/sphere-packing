/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The KKT map of one branch and its slope matrix.

  A branch is a list `L` of constraints `q = ⟨e, gl⟩`: an expression `e` in 7 local variables and the
  global index `gl t` of local variable `t` (an index `≥ 55` means the variable is fixed at `0`).
  Unknowns: `z c` for `c < 55` (`u` and the 54 free rotation coordinates) and the scaled multipliers
  `z (55 + n)`. The KKT map (with `D = 10⁹⁰`) is
    `F j = [j = 0] + Σₙ z (55 + n) · ∇gₙ j / D`   (`j < 55`),   `F (55 + n) = gₙ / D`.
  `kkt_slope` gives the slope identity `F z - F z' = Jk z z' · (z - z')` needed by `krawczyk'`.
-/
module

public import N19Opt.Kz.Slope
public meta import N19Opt.Kz.Slope

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Finset

structure Cn where
  e : Ex
  gl : List ℕ

def dC : Cn := ⟨.cst 0, []⟩

def gli (q : Cn) (t : ℕ) : ℕ := q.gl.getD t 1000

noncomputable section

def Dsc : ℝ := 10 ^ 90

def loc (q : Cn) (z : ℕ → ℝ) (t : ℕ) : ℝ := if gli q t < 55 then z (gli q t) else 0

def ind (a b : ℕ) : ℝ := if a = b then 1 else 0

def gG (q : Cn) (z : ℕ → ℝ) (j : ℕ) : ℝ := ∑ t ∈ range 7, ind (gli q t) j * gr q.e (loc q z) t

def Fk (L : List Cn) (z : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < 55 then ind j 0 + ∑ n ∈ range L.length, z (55 + n) * gG (L.getD n dC) z j / Dsc
  else ev (L.getD (j - 55) dC).e (loc (L.getD (j - 55) dC) z) / Dsc

def Wq (q : Cn) (z z' : ℕ → ℝ) (t t' : ℕ) : ℝ :=
  U q.e (loc q z) (loc q z') (loc q z) t t' + U q.e (loc q z) (loc q z') (loc q z') t t'

def Tq (q : Cn) (z z' : ℕ → ℝ) (k c : ℕ) : ℝ :=
  ∑ t ∈ range 7, ∑ t' ∈ range 7, ind (gli q t) k * ind (gli q t') c * Wq q z z' t t'

def Sq (q : Cn) (z z' : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ t' ∈ range 7, ind (gli q t') c * sl q.e (loc q z) (loc q z') t'

def Jk (L : List Cn) (z z' : ℕ → ℝ) (k c : ℕ) : ℝ :=
  if k < 55 then
    (if c < 55 then ∑ n ∈ range L.length, z (55 + n) * Tq (L.getD n dC) z z' k c / Dsc
     else gG (L.getD (c - 55) dC) z' k / Dsc)
  else (if c < 55 then Sq (L.getD (k - 55) dC) z z' c / Dsc else 0)

lemma loc_sub (q : Cn) (z z' : ℕ → ℝ) (t : ℕ) :
    loc q z t - loc q z' t = ∑ c ∈ range 55, ind (gli q t) c * (z c - z' c) := by
  unfold loc ind
  by_cases h : gli q t < 55
  · simp only [if_pos h, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq (range 55) (gli q t) (fun c => z c - z' c)]; simp [h]
  · simp only [if_neg h, sub_self, ite_mul, one_mul, zero_mul]
    refine (Finset.sum_eq_zero fun c hc => ?_).symm
    have : gli q t ≠ c := fun e => h (e ▸ mem_range.1 hc)
    simp [this]

lemma gG_sub (q : Cn) (hq : wf 7 q.e) (z z' : ℕ → ℝ) (j : ℕ) :
    gG q z j - gG q z' j = ∑ c ∈ range 55, Tq q z z' j c * (z c - z' c) := by
  unfold gG Tq
  rw [← sum_sub_distrib]
  have h1 : ∀ t, ind (gli q t) j * gr q.e (loc q z) t - ind (gli q t) j * gr q.e (loc q z') t =
      ∑ t' ∈ range 7, ∑ c ∈ range 55,
        ind (gli q t) j * ind (gli q t') c * Wq q z z' t t' * (z c - z' c) := by
    intro t
    rw [← mul_sub, gr_sub 7 q.e hq, mul_sum]
    refine sum_congr rfl fun t' _ => ?_
    rw [loc_sub, mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    unfold Wq; ring
  rw [sum_congr rfl fun t _ => h1 t]
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => rw [sum_comm]

lemma ev_sub_loc (q : Cn) (hq : wf 7 q.e) (z z' : ℕ → ℝ) :
    ev q.e (loc q z) - ev q.e (loc q z') = ∑ c ∈ range 55, Sq q z z' c * (z c - z' c) := by
  rw [ev_sub 7 _ _ q.e hq]
  unfold Sq
  simp only [loc_sub, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun c _ => ?_
  ring

theorem kkt_slope (L : List Cn) (hL : ∀ n < L.length, wf 7 (L.getD n dC).e) (z z' : ℕ → ℝ)
    (i : ℕ) (hi : i < 55 + L.length) :
    Fk L z i - Fk L z' i = ∑ c ∈ range (55 + L.length), Jk L z z' i c * (z c - z' c) := by
  rw [sum_range_add]
  have hc2 : ∀ x : ℕ, ¬ (55 + x < 55) := fun x => by omega
  have hc3 : ∀ x : ℕ, 55 + x - 55 = x := fun x => by omega
  by_cases h : i < 55
  · have e1 : ∀ c ∈ range 55, Jk L z z' i c * (z c - z' c) =
        ∑ n ∈ range L.length, z (55 + n) * Tq (L.getD n dC) z z' i c * (z c - z' c) / Dsc := by
      intro c hc
      simp only [Jk, if_pos h, if_pos (mem_range.1 hc), sum_div, sum_mul]
      refine sum_congr rfl fun n _ => ?_; ring
    rw [sum_congr rfl e1, sum_comm]
    simp only [Jk, if_pos h, hc2, if_false, hc3, Fk]
    rw [← sum_add_distrib]
    simp only [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hg := gG_sub (L.getD n dC) (hL n (mem_range.1 hn)) z z' i
    have e2 : z (55 + n) * gG (L.getD n dC) z i / Dsc - z' (55 + n) * gG (L.getD n dC) z' i / Dsc =
        z (55 + n) * (gG (L.getD n dC) z i - gG (L.getD n dC) z' i) / Dsc +
          gG (L.getD n dC) z' i / Dsc * (z (55 + n) - z' (55 + n)) := by ring
    rw [e2, hg, mul_sum, sum_div]
    congr 1
    refine sum_congr rfl fun c _ => ?_; ring
  · simp only [Fk, Jk, if_neg h, hc2, if_false, mul_zero, zero_mul, sum_const_zero, add_zero]
    have hn : i - 55 < L.length := by omega
    rw [← sub_div, ev_sub_loc _ (hL _ hn), sum_div]
    refine sum_congr rfl fun c hc => ?_
    rw [if_pos (mem_range.1 hc)]; ring

end

end Kz
end N19Opt
end SphereTriangles
