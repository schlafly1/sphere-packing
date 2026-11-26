/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Assembly: from the 64 branch certificates (exact KKT point plus quadratic growth on the region box),
  every packing of the collar has `u ≥ u*`, and only `w*` can reach `u*` (up to gauge).
-/
module

public import N19Opt.Kz.Tight
public meta import N19Opt.Kz.Tight
public import N19Opt.Kz.BrCert
public meta import N19Opt.Kz.BrCert
public import N19Opt.BranchCert
public meta import N19Opt.BranchCert

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv Finset Sh

noncomputable section

/-- Branch certificate in assembly form. -/
def BrOK (b0 b1 b2 b3 b4 b5 : Bool) : Prop :=
  ∃ zb : ℕ → ℝ, ∃ μ' : ℝ, 0 < μ' ∧ (∀ c < 55, mem (zb c) (gV RG c)) ∧
    (∀ k ∈ bids b0 b1 b2 b3 b4 b5, zero zb k) ∧
    ∀ P : ℕ → ℝ, (∀ c < 55, mem (P c) (gV RG c)) → (∀ k ∈ bids b0 b1 b2 b3 b4 b5, holds P k) →
      μ' * ∑ c ∈ range 55, (P c - zb c) ^ 2 ≤ P 0 - zb 0

lemma brL_getD (ids : List ℕ) (n : ℕ) (hn : n < ids.length) :
    (brL ids).getD n dC = cnTab.getD ids[n] dC := by
  unfold brL; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn]; rfl

theorem of_cert (ids : List ℕ) (b0 b1 b2 b3 b4 b5 : Bool) (hids : ids = bids b0 b1 b2 b3 b4 b5)
    (Mμ : List ℤ) (r : ℝ) (μ'z : ℤ) (hμ : 0 < μ'z)
    (h : ∃ zb : ℕ → ℝ, boxR (55 + (brL ids).length) (mvec MG Mμ) r zb ∧
      (∀ c < 55, mem (zb c) (gV RG c)) ∧
      (∀ i < 55 + (brL ids).length, Fk (brL ids) zb i = 0) ∧
      ∀ P : ℕ → ℝ, (∀ c < 55, mem (P c) (gV RG c)) →
        (∀ n < (brL ids).length, ev ((brL ids).getD n dC).e (loc ((brL ids).getD n dC) P) ≤ 0) →
        (μ'z : ℝ) / S * ∑ c ∈ range 55, (P c - zb c) ^ 2 ≤ P 0 - zb 0) :
    BrOK b0 b1 b2 b3 b4 b5 := by
  obtain ⟨zb, _, hR, hF, hg⟩ := h
  have hlen : (brL ids).length = ids.length := by simp [brL]
  have hS : (0 : ℝ) < S := S_pos
  refine ⟨zb, (μ'z : ℝ) / S, div_pos (by exact_mod_cast hμ) hS, hR, ?_, ?_⟩
  · intro k hk
    rw [← hids] at hk
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hk
    have h1 := hF (55 + n) (by omega)
    unfold Fk at h1
    rw [if_neg (by omega), Nat.add_sub_cancel_left, brL_getD ids n hn] at h1
    have hD : (Dsc : ℝ) ≠ 0 := by unfold Dsc; positivity
    unfold zero
    exact (div_eq_zero_iff.1 h1).resolve_right hD
  · intro P hP hh
    refine hg P hP fun n hn => ?_
    rw [hlen] at hn
    rw [brL_getD ids n hn]
    exact hh _ (hids ▸ List.getElem_mem hn)

lemma holds_of_zero (P : ℕ → ℝ) (k : ℕ) (h : zero P k) : holds P k := le_of_eq h

lemma bids_lt (b0 b1 b2 b3 b4 b5 : Bool) : ∀ k ∈ bids b0 b1 b2 b3 b4 b5, k < 63 := by
  intro k hk
  simp only [bids, List.mem_append, List.mem_range] at hk
  rcases hk with (((((hk | hk) | hk) | hk) | hk) | hk) | hk
  · omega
  all_goals (split_ifs at hk <;> simp at hk <;> omega)

/-- Tight on all constraints ⇒ all constraints of every branch hold. -/
lemma holds_all (z : ℕ → ℝ) (h : ∀ k < 63, zero z k) (b0 b1 b2 b3 b4 b5 : Bool) :
    ∀ k ∈ bids b0 b1 b2 b3 b4 b5, holds z k :=
  fun k hk => holds_of_zero z k (h k (bids_lt _ _ _ _ _ _ k hk))

lemma sum_sq_zero (f : ℕ → ℝ) (h : ∑ c ∈ range 55, f c ^ 2 ≤ 0) : ∀ c < 55, f c = 0 := by
  intro c hc
  have h0 : ∑ c ∈ range 55, f c ^ 2 = 0 := le_antisymm h (sum_nonneg fun _ _ => sq_nonneg _)
  have := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 c (mem_range.2 hc)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- **Uniqueness modulo the 64 branch certificates.** -/
theorem unique_of_certs (hc : ∀ b0 b1 b2 b3 b4 b5 : Bool, BrOK b0 b1 b2 b3 b4 b5) :
    ∃ z : ℕ → ℝ, (∀ c < 55, mem (z c) (gV RG c)) ∧ (∀ k < 63, zero z k) ∧
      ∀ (u : ℝ) (w : Fin 19 → Vec3), uLow ≤ u → u ≤ uStar → w 0 = 0 → distSq w < rhoSq →
        Constraints u w → z 0 ≤ u ∧ (u = z 0 → ∀ c < 55, Pv u w c = z c) := by
  obtain ⟨z, μ0, hμ0, hzR, hz0, hg0⟩ := hc false false false false false false
  have hzall := tight_all z hzR false false false false false false hz0
  refine ⟨z, hzR, hzall, fun u w h1 h2 hw0 hd hcons => ?_⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, hb⟩ := cons_branch u w hw0 hcons
  obtain ⟨y, μ, hμ, hyR, hy0, hg⟩ := hc b0 b1 b2 b3 b4 b5
  have hyall := tight_all y hyR b0 b1 b2 b3 b4 b5 hy0
  -- y = z on the first 55 coordinates
  have e1 := hg z hzR (holds_all z hzall b0 b1 b2 b3 b4 b5)
  have e2 := hg0 y hyR (holds_all y hyall false false false false false false)
  have s1 : 0 ≤ ∑ c ∈ range 55, (z c - y c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ ∑ c ∈ range 55, (y c - z c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hyz0 : y 0 = z 0 := by nlinarith [mul_nonneg hμ.le s1, mul_nonneg hμ0.le s2]
  have hsum : ∑ c ∈ range 55, (z c - y c) ^ 2 ≤ 0 := by
    have : μ * ∑ c ∈ range 55, (z c - y c) ^ 2 ≤ 0 := by linarith
    by_contra hpos; push Not at hpos; nlinarith
  have hyz : ∀ c < 55, y c = z c := fun c hc => by
    have := sum_sq_zero (fun c => z c - y c) hsum c hc; linarith
  -- growth at the packing
  have hP := hg (Pv u w) (Pv_mem_RG u w h1 h2 hd) hb
  have hsumeq : ∑ c ∈ range 55, (Pv u w c - y c) ^ 2 = ∑ c ∈ range 55, (Pv u w c - z c) ^ 2 :=
    sum_congr rfl fun c hc => by rw [hyz c (mem_range.1 hc)]
  rw [hsumeq, hyz0] at hP
  have hPu : Pv u w 0 = u := by simp [Pv]
  rw [hPu] at hP
  have hnn : 0 ≤ ∑ c ∈ range 55, (Pv u w c - z c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by nlinarith [mul_nonneg hμ.le hnn], fun hu c hc => ?_⟩
  have h0 : ∑ c ∈ range 55, (Pv u w c - z c) ^ 2 ≤ 0 := by
    have : μ * ∑ c ∈ range 55, (Pv u w c - z c) ^ 2 ≤ 0 := by linarith
    by_contra hpos; push Not at hpos; nlinarith
  have := sum_sq_zero (fun c => Pv u w c - z c) h0 c hc
  linarith

/-- Coordinates determine the rotations (gauge `w 0 = 0`). -/
lemma w_eq_of_Pv (u : ℝ) (w : Fin 19 → Vec3) (hw0 : w 0 = 0) (z : ℕ → ℝ) (h : ∀ c < 55, Pv u w c = z c) :
    w = wOf z := by
  funext i m
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    subst this; simp [hw0, wOf]
  · have hlt : gI i m.val < 55 := by unfold gI; rw [if_neg hi]; have := i.isLt; have := m.isLt; omega
    rw [← Pv_gI u w i hi m, h _ hlt]
    unfold wOf gI; rw [if_neg hi, if_neg hi]

/-- Constraints at a fully tight point. -/
theorem cons_of_tight (z : ℕ → ℝ) (hz : ∀ c < 55, mem (z c) (gV RG c)) (h : ∀ k < 63, zero z k) :
    Constraints (z 0) (wOf z) := by
  have H : ∀ k < 63, ∀ (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3), cnTab.getD k dC = cnOf J E I A →
      dot (nrmD (vert (z 0) (wOf z) J) E) (vert (z 0) (wOf z) I A) ≤ 0 :=
    fun k hk J E I A heq => le_of_eq ((zero_iff z hz k hk J E I A heq).1 (h k hk))
  exact {
    ve0 := H 0 (by norm_num) 3 2 0 2 rfl,
    ve1 := H 1 (by norm_num) 17 2 0 1 rfl,
    ve2 := H 2 (by norm_num) 0 0 17 0 rfl,
    ve3 := H 3 (by norm_num) 4 1 1 0 rfl,
    ve4 := H 4 (by norm_num) 14 0 1 2 rfl,
    ve5 := H 5 (by norm_num) 1 1 14 1 rfl,
    ve6 := H 6 (by norm_num) 9 2 2 0 rfl,
    ve7 := H 7 (by norm_num) 2 2 9 0 rfl,
    ve8 := H 8 (by norm_num) 13 2 2 2 rfl,
    ve9 := H 9 (by norm_num) 2 1 13 0 rfl,
    ve10 := H 10 (by norm_num) 18 2 2 1 rfl,
    ve11 := H 11 (by norm_num) 2 0 18 0 rfl,
    ve12 := H 12 (by norm_num) 9 0 3 2 rfl,
    ve13 := H 13 (by norm_num) 3 1 9 1 rfl,
    ve14 := H 14 (by norm_num) 16 1 3 1 rfl,
    ve15 := H 15 (by norm_num) 3 0 16 2 rfl,
    ve16 := H 16 (by norm_num) 12 0 4 0 rfl,
    ve17 := H 17 (by norm_num) 4 2 12 1 rfl,
    ve18 := H 18 (by norm_num) 18 0 4 1 rfl,
    ve19 := H 19 (by norm_num) 4 0 18 1 rfl,
    ve20 := H 20 (by norm_num) 6 0 5 1 rfl,
    ve21 := H 21 (by norm_num) 8 2 5 0 rfl,
    ve22 := H 22 (by norm_num) 5 2 8 0 rfl,
    ve23 := H 23 (by norm_num) 7 1 6 2 rfl,
    ve24 := H 24 (by norm_num) 6 1 7 2 rfl,
    ve25 := H 25 (by norm_num) 13 0 6 0 rfl,
    ve26 := H 26 (by norm_num) 6 2 13 1 rfl,
    ve27 := H 27 (by norm_num) 0 2 7 1 rfl,
    ve28 := H 28 (by norm_num) 0 2 8 2 rfl,
    ve29 := H 29 (by norm_num) 14 1 8 1 rfl,
    ve30 := H 30 (by norm_num) 10 2 9 2 rfl,
    ve31 := H 31 (by norm_num) 9 1 10 0 rfl,
    ve32 := H 32 (by norm_num) 4 1 10 2 rfl,
    ve33 := H 33 (by norm_num) 3 2 11 2 rfl,
    ve34 := H 34 (by norm_num) 13 1 11 0 rfl,
    ve35 := H 35 (by norm_num) 11 2 13 2 rfl,
    ve36 := H 36 (by norm_num) 5 1 12 0 rfl,
    ve37 := H 37 (by norm_num) 5 1 14 0 rfl,
    ve38 := H 38 (by norm_num) 17 0 14 2 rfl,
    ve39 := H 39 (by norm_num) 6 0 15 2 rfl,
    ve40 := H 40 (by norm_num) 18 1 15 0 rfl,
    ve41 := H 41 (by norm_num) 15 2 18 2 rfl,
    ve42 := H 42 (by norm_num) 1 0 16 1 rfl,
    ve43 := H 43 (by norm_num) 1 0 17 2 rfl,
    ve44 := H 44 (by norm_num) 8 0 17 1 rfl,
    sh0 := Or.inl ⟨H 45 (by norm_num) 11 0 0 2 rfl, H 46 (by norm_num) 11 0 0 0 rfl⟩,
    sh1 := Or.inl ⟨H 49 (by norm_num) 10 0 1 0 rfl, H 50 (by norm_num) 10 0 1 1 rfl⟩,
    sh2 := Or.inl ⟨H 53 (by norm_num) 15 0 5 1 rfl, H 54 (by norm_num) 15 0 5 2 rfl⟩,
    vv0 := Or.inl (H 57 (by norm_num) 7 2 8 2 rfl),
    vv1 := Or.inl (H 59 (by norm_num) 12 1 14 0 rfl),
    vv2 := Or.inl (H 61 (by norm_num) 16 2 17 2 rfl) }

end

end Kz
end N19Opt
end SphereTriangles
