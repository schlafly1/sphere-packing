/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Per-branch certificate: an exact KKT point `zb` (Krawczyk) with quadratic growth of `u` on the
  branch's feasible set inside the region `RG`.
-/
module

public import N19Opt.Kz.Jets
public meta import N19Opt.Kz.Jets
public import N19Opt.Kz.GChk
public meta import N19Opt.Kz.GChk

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv Finset

noncomputable section

lemma kchk_region (L : List Cn) (JL JP : List Jt) (Mμ : List ℤ) (rz κz : ℤ) (Cc : List (List ℤ))
    (h : kchk RG MG L JL JP Mμ rz κz Cc = true) (z : ℕ → ℝ)
    (hz : boxR (55 + L.length) (mvec MG Mμ) ((rz : ℝ) / S) z) :
    (∀ c < 55, mem (z c) (gV RG c)) ∧ ∀ n < L.length, mem (z (55 + n)) (muI Mμ rz n) := by
  simp only [kchk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, h4⟩, _⟩, _⟩ := h
  have hS := S_pos
  have hzS : ∀ c < 55 + L.length, (mvec MG Mμ c * S - rz ≤ z c * S ∧ z c * S ≤ mvec MG Mμ c * S + rz) := by
    intro c hc
    have := abs_le.1 (hz c hc)
    have e : (rz : ℝ) / S * S = rz := by field_simp
    constructor <;> nlinarith
  constructor
  · intro c hc
    obtain ⟨a, b⟩ := hzS c (by omega)
    have hmv : mvec MG Mμ c * S = gZ MG c := by unfold mvec; rw [if_pos hc]; field_simp
    rw [List.all_eq_true] at h4
    obtain ⟨c1, c2⟩ := of_decide_eq_true (h4 c (List.mem_range.2 hc))
    have c1' : ((gV RG c).lo : ℝ) ≤ gZ MG c - rz := by exact_mod_cast c1
    have c2' : (gZ MG c : ℝ) + rz ≤ (gV RG c).hi := by exact_mod_cast c2
    constructor <;> linarith
  · intro n hn
    obtain ⟨a, b⟩ := hzS (55 + n) (by omega)
    have hmv : mvec MG Mμ (55 + n) * S = gZ Mμ n := by
      unfold mvec; rw [if_neg (by omega), show 55 + n - 55 = n by omega]; field_simp
    unfold muI; constructor <;> push_cast <;> linarith

theorem br_cert (ids : List ℕ) (hids : ids.all (fun k => decide (k < 63)) = true) (Mμ : List ℤ)
    (rz κz : ℤ) (Cc : List (List ℤ)) (ηz : List ℤ) (Lr : List (List ℤ)) (dz : List ℤ) (μz μ'z : ℤ)
    (hk : kchk RG MG (brL ids) (brJL ids) (brJP ids) Mμ rz κz Cc = true)
    (hg : gchk RG (brL ids) (brJL ids) Mμ rz ηz Lr dz μz μ'z = true) :
    ∃ zb : ℕ → ℝ, boxR (55 + (brL ids).length) (mvec MG Mμ) ((rz : ℝ) / S) zb ∧
      (∀ c < 55, mem (zb c) (gV RG c)) ∧
      (∀ i < 55 + (brL ids).length, Fk (brL ids) zb i = 0) ∧
      ∀ P : ℕ → ℝ, (∀ c < 55, mem (P c) (gV RG c)) →
        (∀ n < (brL ids).length, ev ((brL ids).getD n dC).e (loc ((brL ids).getD n dC) P) ≤ 0) →
        (μ'z : ℝ) / S * ∑ c ∈ range 55, (P c - zb c) ^ 2 ≤ P 0 - zb 0 := by
  obtain ⟨zb, hbox, hF⟩ := br_sound ids hids Mμ rz κz Cc hk
  obtain ⟨hzR, hzμ⟩ := kchk_region _ _ _ Mμ rz κz Cc hk zb hbox
  have hlen : (brL ids).length = ids.length := by simp [brL]
  have hk' : ∀ n < ids.length, ids.getD n 0 < 63 := by
    intro n hn; rw [List.all_eq_true] at hids
    have := hids (ids.getD n 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]; exact List.getElem_mem hn); simpa using this
  have hwf : ∀ n < (brL ids).length, wf 7 ((brL ids).getD n dC).e := by
    intro n hn; rw [hlen] at hn; unfold brL; rw [getD_map' ids _ 0 dC hn]; exact cnTab_wf _ (hk' n hn)
  have hJL : ∀ n < (brL ids).length, JtOk 7 (regB RG ((brL ids).getD n dC)) ((brL ids).getD n dC).e
      ((brJL ids).getD n dJt) := by
    intro n hn; rw [hlen] at hn; unfold brL brJL; rw [getD_map' ids _ 0 dC hn, getD_map' ids _ 0 dJt hn]
    exact jr_all _ (hk' n hn)
  exact ⟨zb, hbox, hzR, hF, fun P hPR hfeas =>
    gchk_sound RG (brL ids) (brJL ids) Mμ rz ηz Lr dz μz μ'z hwf hJL hg zb hF hzR hzμ P hPR hfeas⟩

end

end Kz
end N19Opt
end SphereTriangles
