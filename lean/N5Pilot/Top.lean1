/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Geom.Links
import N5Pilot.Geom.EulerLink
import N5Pilot.Slab_p1.Final
import N5Pilot.Slab_m1.Final
import N5Pilot.Slab_p2.Final
import N5Pilot.Slab_m2.Final
import N5Pilot.Slab_p3.Final
import N5Pilot.Slab_m3.Final
import N5Pilot.Slab_p4.Final
import N5Pilot.Slab_m4.Final
import N5Pilot.Slab_p6.Final
import N5Pilot.Slab_m6.Final
import N5Pilot.Slab_p7.Final
import N5Pilot.Slab_m7.Final
import N5Pilot.Slab_p9.Final
import N5Pilot.Slab_m9.Final
import N5Pilot.Slab_p10.Final
import N5Pilot.Slab_m10.Final
import Mathlib.Tactic.IntervalCases
/-!
# Top level: no point of the Cayley shell satisfies all twelve contact inequalities

Coordinates: Cayley coordinates `z_0 … z_11` (`Geom.rvec`), box `|z_i| ≤ RHO_i`, inner region
`|z_k| < CORE_k` for all eight centre coordinates `k`. The 16 slabs `s · z_k ≥ CORE_k` cover the shell
(box minus inner region): `cover`. Each slab is infeasible (`Slab_*.infeasible`, kernel-checked certificates),
transported to Cayley coordinates by `y_i = z_i / RHO_i` and the geometry link `Geom.gC_nonneg_iff`.
-/
namespace N5Pilot.Top
open N5Pilot N5Pilot.Geom

/-- the eight centre coordinates (S: z_1, z_2; E_m: z_{3m+3}, z_{3m+4}) -/
def CENTER : List ℕ := [1, 2, 3, 4, 6, 7, 9, 10]
def SIGNS : List ℝ := [1, -1]
noncomputable section
/-- inner-region radii (v2 step 1: CORE_S = 203/10000, CORE_E = 209/10000) -/
def CORE (k : ℕ) : ℝ := if k = 1 ∨ k = 2 then 203 / 10000 else 209 / 10000
/-- the Cayley box -/
def inBox (z : ℕ → ℝ) : Prop := ∀ i < 12, |z i| ≤ RHO i
/-- the inner region (handled by the existing 2.65° chain, not here) -/
def inner (z : ℕ → ℝ) : Prop := ∀ k ∈ CENTER, |z k| < CORE k
/-- slab (k, s): `s · z_k ≥ CORE_k` -/
def inSlab (k : ℕ) (s : ℝ) (z : ℕ → ℝ) : Prop := CORE k ≤ s * z k

/-- **Slab cover.** A point of the box lies outside the inner region iff it lies in one of the 16 slabs. -/
theorem cover (z : ℕ → ℝ) : (inBox z ∧ ¬ inner z) ↔ ∃ k ∈ CENTER, ∃ s ∈ SIGNS, inBox z ∧ inSlab k s z := by
  constructor
  · rintro ⟨hb, hn⟩
    unfold inner at hn; simp only [not_forall, not_lt] at hn
    obtain ⟨k, hk, hc⟩ := hn
    refine ⟨k, hk, ?_⟩
    rcases le_or_gt 0 (z k) with h | h
    · exact ⟨1, by simp [SIGNS], hb, by unfold inSlab; rw [abs_of_nonneg h] at hc; linarith⟩
    · exact ⟨-1, by simp [SIGNS], hb, by unfold inSlab; rw [abs_of_neg h] at hc; linarith⟩
  · rintro ⟨k, hk, s, hs, hb, hsl⟩
    refine ⟨hb, fun hin => ?_⟩
    have h1 := hin k hk
    unfold inSlab at hsl
    simp only [SIGNS, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · have := le_abs_self (z k); linarith
    · have := neg_abs_le (z k); linarith

lemma RHO_pos (i : ℕ) : 0 < RHO i := by
  unfold RHO
  by_cases h : i < 12
  · interval_cases i <;> norm_num [rhoNum]
  · have e : rhoNum.getD i 10000 = 10000 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rhoNum]; omega)]; rfl
    rw [e]; norm_num

lemma mem_gsC {p : Poly} (hp : p ∈ Common.gsC) : ∃ j < 12, Common.gsC.getD j [] = p := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  exact ⟨j, by simpa [Common.gsC] using hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩

/-- transport one slab theorem (in scaled coordinates y = z / RHO) to Cayley coordinates -/
lemma glue (k : ℕ) (s A : ℝ) (hA : A * RHO k = CORE k)
    (H : ¬ ∃ y : ℕ → ℝ, (∀ i < 12, |y i| ≤ 1) ∧ A ≤ s * y k ∧ ∀ p ∈ Common.gsC, 0 ≤ evp p y) :
    ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab k s z ∧ ∀ j < 12, 0 ≤ contact j z := by
  rintro ⟨z, hb, hsl, hc⟩
  apply H
  have hz : (fun i => RHO i * (z i / RHO i)) = z := by
    funext i; field_simp [(RHO_pos i).ne']
  refine ⟨fun i => z i / RHO i, fun i hi => ?_, ?_, fun p hp => ?_⟩
  · rw [abs_div, abs_of_pos (RHO_pos i), div_le_one (RHO_pos i)]; exact hb i hi
  · have hr := RHO_pos k
    unfold inSlab at hsl
    rw [← hA] at hsl
    rw [mul_div_assoc', le_div_iff₀ hr]; exact hsl
  · obtain ⟨j, hj, rfl⟩ := mem_gsC hp
    rw [gC_nonneg_iff j hj, hz]; exact hc j hj

lemma slab_p1 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 1 1 z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 1 1 (203 / 613) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_p1.infeasible)

lemma slab_m1 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 1 (-1) z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 1 (-1) (203 / 613) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_m1.infeasible)

lemma slab_p2 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 2 1 z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 2 1 (203 / 614) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_p2.infeasible)

lemma slab_m2 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 2 (-1) z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 2 (-1) (203 / 614) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_m2.infeasible)

lemma slab_p3 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 3 1 z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 3 1 (209 / 588) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_p3.infeasible)

lemma slab_m3 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 3 (-1) z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 3 (-1) (209 / 588) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_m3.infeasible)

lemma slab_p4 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 4 1 z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 4 1 (209 / 587) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_p4.infeasible)

lemma slab_m4 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 4 (-1) z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 4 (-1) (209 / 587) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_m4.infeasible)

lemma slab_p6 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 6 1 z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 6 1 (209 / 588) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_p6.infeasible)

lemma slab_m6 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 6 (-1) z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 6 (-1) (209 / 588) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_m6.infeasible)

lemma slab_p7 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 7 1 z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 7 1 (209 / 587) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_p7.infeasible)

lemma slab_m7 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 7 (-1) z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 7 (-1) (209 / 587) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_m7.infeasible)

lemma slab_p9 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 9 1 z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 9 1 (209 / 588) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_p9.infeasible)

lemma slab_m9 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 9 (-1) z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 9 (-1) (209 / 588) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_m9.infeasible)

lemma slab_p10 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 10 1 z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 10 1 (209 / 587) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_p10.infeasible)

lemma slab_m10 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab 10 (-1) z ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue 10 (-1) (209 / 587) (by norm_num [RHO, CORE, rhoNum]) (by simpa using Slab_m10.infeasible)

/-- every slab is infeasible -/
theorem slab_infeasible (k : ℕ) (hk : k ∈ CENTER) (s : ℝ) (hs : s ∈ SIGNS) :
    ¬ ∃ z : ℕ → ℝ, inBox z ∧ inSlab k s z ∧ ∀ j < 12, 0 ≤ contact j z := by
  simp only [CENTER, SIGNS, List.mem_cons, List.not_mem_nil, or_false] at hk hs
  rcases hs with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact slab_p1
    | exact slab_m1
    | exact slab_p2
    | exact slab_m2
    | exact slab_p3
    | exact slab_m3
    | exact slab_p4
    | exact slab_m4
    | exact slab_p6
    | exact slab_m6
    | exact slab_p7
    | exact slab_m7
    | exact slab_p9
    | exact slab_m9
    | exact slab_p10
    | exact slab_m10

/-- **Main theorem.** No point of the Cayley box outside the inner region satisfies all twelve contact
inequalities `contact k z ≥ 0` (vertex-on-edge incidence functions with Cayley rotations). -/
theorem shell_infeasible : ¬ ∃ z : ℕ → ℝ, inBox z ∧ ¬ inner z ∧ ∀ j < 12, 0 ≤ contact j z := by
  rintro ⟨z, hb, hn, hc⟩
  obtain ⟨k, hk, s, hs, hb', hsl⟩ := (cover z).mp ⟨hb, hn⟩
  exact slab_infeasible k hk s hs ⟨z, hb', hsl, hc⟩

/-- **Main theorem, Euler form.** In the n5_local Euler coordinates x (angles in (-π, π), nonzero half-angle
weights), no configuration whose Cayley image `zE x` lies in the box outside the inner region satisfies all
twelve incidence inequalities `gEuler k x ≥ 0`. (Step 1, not in Lean, says the Euler shell domain maps into
`inBox ∧ ¬ inner`.) -/
theorem shell_infeasible_euler :
    ¬ ∃ x : ℕ → ℝ, AngOK x ∧ inBox (zE x) ∧ ¬ inner (zE x) ∧ ∀ k < 12, 0 ≤ gEuler k x := by
  rintro ⟨x, hx, hb, hn, hg⟩
  exact shell_infeasible ⟨zE x, hb, hn, fun k hk => by rw [contact_euler k hk x hx]; exact hg k hk⟩
end

end N5Pilot.Top

#print axioms N5Pilot.Top.shell_infeasible
#print axioms N5Pilot.Top.cover
#print axioms N5Pilot.Top.shell_infeasible_euler
