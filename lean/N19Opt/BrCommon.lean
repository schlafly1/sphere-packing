/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Glue between the ball `InNbhd w` and the generic branch check `bchk_false`.
-/
module

public import N19Opt.SOS
public meta import N19Opt.SOS
public import N19Opt.Glue
public meta import N19Opt.Glue

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Pl

open Real

noncomputable section

/-- Entries from Taylor models and `(λ, h)` pairs. -/
def mkEs : List TM → List (ℤ × ℤ) → List Ent
  | T :: ts, p :: ps => ⟨T, p.1, p.2⟩ :: mkEs ts ps
  | _, _ => []

lemma mem_mkEs : ∀ (ts : List TM) (ps : List (ℤ × ℤ)) (e : Ent), e ∈ mkEs ts ps → e.T ∈ ts
  | T :: ts, p :: ps, e, h => by
      simp only [mkEs, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_mkEs ts ps e h)
  | [], _, e, h => by simp [mkEs] at h
  | _ :: _, [], e, h => by simp [mkEs] at h

lemma sum_reindex (g : ℕ → ℝ) :
    ((List.range 54).map g).sum =
      ∑ i : Fin 19, ∑ m : Fin 3, (if i = 0 then 0 else g (var i m)) := by
  simp [List.range_succ, Fin.sum_univ_succ, var]
  ring

/-- The radius of `w` in shifted coordinates. -/
def rad (w : Fin 19 → Vec3) : ℝ := √(((List.range 54).map fun j => xOf w j ^ 2).sum)

lemma Rsq_le : Rsq ≤ 1 / (RD : ℝ) ^ 2 := by
  unfold Rsq RD; norm_num

lemma ctx_of (w : Fin 19 → Vec3) (hw : InNbhd w) :
    Ctx (xOf w) (rad w) ∧
      rad w ^ 2 = ((List.range 54).map fun j => xOf w j ^ 2).sum := by
  obtain ⟨hw0, hs⟩ := hw
  set s := ((List.range 54).map fun j => xOf w j ^ 2).sum with hsdef
  have hnn : ∀ y ∈ (List.range 54).map (fun j => xOf w j ^ 2), 0 ≤ y := by
    intro y hy; simp only [List.mem_map] at hy; obtain ⟨j, -, rfl⟩ := hy; positivity
  have hs0 : 0 ≤ s := List.sum_nonneg hnn
  have heq : s = ∑ i : Fin 19, ((w i 0 - what i 0) ^ 2 + (w i 1 - what i 1) ^ 2 +
      (w i 2 - what i 2) ^ 2) := by
    rw [hsdef, sum_reindex]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_three]
    by_cases hi : i = 0
    · subst hi; simp [hw0, what_zero]
    · simp only [if_neg hi, xOf_var w i _ hi]
  have hsR : s ≤ 1 / (RD : ℝ) ^ 2 := heq ▸ hs.trans Rsq_le
  have hRD := RD_pos
  refine ⟨⟨Real.sqrt_nonneg _, ?_, ?_⟩, Real.sq_sqrt hs0⟩
  · have h1 : √s ≤ √(1 / (RD : ℝ) ^ 2) := Real.sqrt_le_sqrt hsR
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hRD.le, ← one_div] at h1
    unfold rad; rw [← hsdef]
    calc √s * RD ≤ 1 / RD * RD := mul_le_mul_of_nonneg_right h1 hRD.le
      _ = 1 := by field_simp
  · intro j
    unfold rad; rw [← hsdef]
    by_cases hj : j < 54
    · apply Real.abs_le_sqrt
      exact List.single_le_sum hnn _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    · have : xOf w j = 0 := by unfold xOf; rw [dif_neg hj]
      rw [this, abs_zero]; exact Real.sqrt_nonneg _

/-- The fact needed for one entry. -/
def EntFact (w : Fin 19 → Vec3) (T : TM) : Prop := ∃ F : ℝ, F ≤ 0 ∧ Rep (xOf w) (rad w) F T

lemma entFact (w : Fin 19 → Vec3) (hw : InNbhd w) {J : Fin 19} {E : Fin 3} {I : Fin 19} {A : Fin 3}
    {T : TM} (hd : dot (nrmD (vert uLow w J) E) (vert uLow w I A) ≤ 0)
    (hT : chkC (consTM J E I A) T = true) : EntFact w T :=
  ⟨_, mul_nonpos_iff.2 (Or.inl ⟨by positivity, hd⟩),
    rep_of_chkC (ctx_of w hw).1 (consRep w hw.1 _ (ctx_of w hw).1 J E I A) hT⟩

lemma branch_false (w : Fin 19 → Vec3) (hw : InNbhd w) (ts : List TM) (ps : List (ℤ × ℤ))
    (Lr : List (List ℤ)) (D : List ℤ) (hb : bchk (mkEs ts ps) Lr D = true)
    (hF : ∀ T ∈ ts, EntFact w T) : False :=
  bchk_false (mkEs ts ps) Lr D hb (xOf w) (rad w) (ctx_of w hw).1 (ctx_of w hw).2
    fun e he => hF e.T (mem_mkEs ts ps e he)

end

end Pl
end N19Opt
end SphereTriangles
