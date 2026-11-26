/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Splitting the branch checks `kchk` and `gchk` into row chunks, so that each kernel `decide`
  stays small (the kernel evaluates lazily, so one row of a vector costs only that row).
-/
module

public import N19Opt.Kz.BrCert
public meta import N19Opt.Kz.BrCert

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv

def rowP (Cc : List (List ℤ)) (L : List Cn) (JL : List Jt) (μI : ℕ → I) (κz : ℤ) (i : ℕ) : Bool :=
  decide ((rowS Cc L JL μI).getD i 0 ≤ κz)

def fvP (Cc : List (List ℤ)) (L : List Cn) (JP : List Jt) (Mμ : List ℤ) (rz κz : ℤ) (i : ℕ) : Bool :=
  decide (mabs ((Fv Cc L JP Mμ).getD i zI) * S + κz * rz ≤ rz * SCD * S)

lemma all_of_getD {α : Type} (l : List α) (d : α) (p : α → Bool) (M : ℕ) (hlen : l.length ≤ M)
    (h : (List.range' 0 M).all (fun i => p (l.getD i d)) = true) : l.all p = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

lemma all_range'_split (f : ℕ → Bool) (s B : ℕ) : ∀ k, (∀ j < k, (List.range' (s + B * j) B).all f = true) →
    (List.range' s (B * k)).all f = true
  | 0, _ => by simp
  | k + 1, h => by
    rw [show B * (k + 1) = B * k + B by ring, ← List.range'_append_1, List.all_append, Bool.and_eq_true]
    exact ⟨all_range'_split f s B k (fun j hj => h j (by omega)), h k (by omega)⟩

theorem kchk_of_parts (RG : List I) (MG : List ℤ) (L : List Cn) (JL JP : List Jt) (Mμ : List ℤ) (rz κz : ℤ)
    (Cc : List (List ℤ)) (M : ℕ)
    (h0 : (decide (0 ≤ rz) && decide (0 ≤ κz) && decide (κz < SCD * S) &&
      (List.range 55).all (fun c => decide ((gV RG c).lo ≤ gZ MG c - rz ∧ gZ MG c + rz ≤ (gV RG c).hi))) = true)
    (hl : decide ((rowS Cc L JL (muI Mμ rz)).length ≤ M ∧ (Fv Cc L JP Mμ).length ≤ M) = true)
    (hr : (List.range' 0 M).all (rowP Cc L JL (muI Mμ rz) κz) = true)
    (hf : (List.range' 0 M).all (fvP Cc L JP Mμ rz κz) = true) :
    kchk RG MG L JL JP Mμ rz κz Cc = true := by
  have hl' := of_decide_eq_true hl
  unfold kchk
  rw [h0, Bool.true_and, Bool.and_eq_true]
  exact ⟨all_of_getD _ 0 _ M hl'.1 hr, all_of_getD _ zI _ M hl'.2 hf⟩


/-! ### Length bounds (so that no kernel check has to force whole vectors) -/

lemma vadd_len : ∀ (a b : List I) (M : ℕ), a.length ≤ M → b.length ≤ M → (vadd a b).length ≤ M
  | [], b, _, _, hb => by simpa [vadd] using hb
  | x :: a, [], _, ha, _ => by simpa [vadd] using ha
  | x :: a, y :: b, M, ha, hb => by
    simp only [vadd, List.length_cons] at *
    have := vadd_len a b (M - 1) (by omega) (by omega); omega

lemma zadd_len : ∀ (a b : List ℤ) (M : ℕ), a.length ≤ M → b.length ≤ M → (zadd a b).length ≤ M
  | [], b, _, _, hb => by simpa [zadd] using hb
  | x :: a, [], _, ha, _ => by simpa [zadd] using ha
  | x :: a, y :: b, M, ha, hb => by
    simp only [zadd, List.length_cons] at *
    have := zadd_len a b (M - 1) (by omega) (by omega); omega

lemma vsum_len (f : ℕ → List I) (M : ℕ) : ∀ n, (∀ i < n, (f i).length ≤ M) → (vsum n f).length ≤ M
  | 0, _ => by simp [vsum]
  | n + 1, h => vadd_len _ _ M (vsum_len f M n fun i hi => h i (by omega)) (h n (by omega))

lemma zsum_len (f : ℕ → List ℤ) (M : ℕ) : ∀ n, (∀ i < n, (f i).length ≤ M) → (zsum n f).length ≤ M
  | 0, _ => by simp [zsum]
  | n + 1, h => zadd_len _ _ M (zsum_len f M n fun i hi => h i (by omega)) (h n (by omega))

lemma gCol_len (Cc : List (List ℤ)) (M : ℕ) (h : Cc.all (fun c => decide (c.length ≤ M)) = true) (k : ℕ) :
    (gCol Cc k).length ≤ M := by
  unfold gCol
  by_cases hk : k < Cc.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [List.all_eq_true] at h; simpa using h _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; simp

lemma vsc_len (col : List ℤ) (x : I) : (vsc col x).length = col.length := by simp [vsc]

lemma gath_len (Cc : List (List ℤ)) (M : ℕ) (hC : ∀ k, (gCol Cc k).length ≤ M) (q : Cn) (x : ℕ → I) :
    (gath Cc q x).length ≤ M := by
  unfold gath
  refine vsum_len _ M 7 fun t _ => ?_
  split_ifs
  · rw [vsc_len]; exact hC _
  · simp

lemma colK_len (Cc : List (List ℤ)) (M : ℕ) (hC : ∀ k, (gCol Cc k).length ≤ M) (L : List Cn) (JL : List Jt)
    (μI : ℕ → I) (c : ℕ) : (colK Cc L JL μI c).length ≤ M := by
  unfold colK
  split_ifs
  · unfold colV
    refine vsum_len _ M _ fun n _ => vsum_len _ M 7 fun t' _ => ?_
    split_ifs
    · exact vadd_len _ _ M (gath_len Cc M hC _ _) (by rw [vsc_len]; exact hC _)
    · simp
  · exact gath_len Cc M hC _ _

lemma rowS_len (Cc : List (List ℤ)) (M : ℕ) (hC : ∀ k, (gCol Cc k).length ≤ M) (L : List Cn) (JL : List Jt)
    (μI : ℕ → I) (hM : 55 + L.length ≤ M) : (rowS Cc L JL μI).length ≤ M := by
  unfold rowS
  refine zsum_len _ M _ fun c hc => ?_
  rw [List.length_map]
  refine vadd_len _ _ M ?_ ?_
  · simp [unitV]; omega
  · rw [List.length_map]; exact colK_len Cc M hC L JL μI c

lemma Fv_len (Cc : List (List ℤ)) (M : ℕ) (hC : ∀ k, (gCol Cc k).length ≤ M) (L : List Cn) (JP : List Jt)
    (Mμ : List ℤ) : (Fv Cc L JP Mμ).length ≤ M := by
  unfold Fv
  refine vadd_len _ _ M (by rw [vsc_len]; exact hC _) (vsum_len _ M _ fun n _ => ?_)
  exact vadd_len _ _ M (gath_len Cc M hC _ _) (by rw [vsc_len]; exact hC _)

theorem kchk_of_parts' (RG : List I) (MG : List ℤ) (L : List Cn) (JL JP : List Jt) (Mμ : List ℤ) (rz κz : ℤ)
    (Cc : List (List ℤ)) (M : ℕ)
    (h0 : (decide (0 ≤ rz) && decide (0 ≤ κz) && decide (κz < SCD * S) &&
      (List.range 55).all (fun c => decide ((gV RG c).lo ≤ gZ MG c - rz ∧ gZ MG c + rz ≤ (gV RG c).hi))) = true)
    (hC : Cc.all (fun c => decide (c.length ≤ M)) = true) (hM : decide (55 + L.length ≤ M) = true)
    (hr : (List.range' 0 M).all (rowP Cc L JL (muI Mμ rz) κz) = true)
    (hf : (List.range' 0 M).all (fvP Cc L JP Mμ rz κz) = true) :
    kchk RG MG L JL JP Mμ rz κz Cc = true := by
  have hC' := gCol_len Cc M hC
  refine kchk_of_parts RG MG L JL JP Mμ rz κz Cc M h0 (decide_eq_true ⟨?_, ?_⟩) hr hf
  · exact rowS_len Cc M hC' L JL _ (of_decide_eq_true hM)
  · exact Fv_len Cc M hC' L JP Mμ

def gP (RG : List I) (L : List Cn) (JL : List Jt) (Mμ : List ℤ) (rz : ℤ) (ηz : List ℤ)
    (Lr : List (List ℤ)) (dz : List ℤ) (μz μ'z : ℤ) (c : ℕ) : Bool :=
  decide (gZ (zsum 55 fun d => (Ecol RG L JL Mμ rz ηz Lr dz μz d).map mabs) c +
    isumZ 55 (fun c' => gZ ((Ecol RG L JL Mμ rz ηz Lr dz μz c).map mabs) c') ≤ 2 * (μz - μ'z))

theorem gchk_of_parts (RG : List I) (L : List Cn) (JL : List Jt) (Mμ : List ℤ) (rz : ℤ) (ηz : List ℤ)
    (Lr : List (List ℤ)) (dz : List ℤ) (μz μ'z : ℤ)
    (h0 : (decide (0 < μ'z) && dz.all (fun x => decide (0 ≤ x)) && Lr.all (fun r => decide (r.length ≤ 55)) &&
      (List.range L.length).all (fun n => decide (0 ≤ (sgI RG L JL Mμ rz ηz n).lo))) = true)
    (hc : (List.range' 0 55).all (gP RG L JL Mμ rz ηz Lr dz μz μ'z) = true) :
    gchk RG L JL Mμ rz ηz Lr dz μz μ'z = true := by
  unfold gchk
  simp only []
  rw [h0, Bool.true_and]
  rw [List.range_eq_range']
  exact hc

end Kz
end N19Opt
end SphereTriangles
