/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Top
import N5Pilot.Seam
import N5Pilot.SpinStep
import N5Pilot.IncRed
import N5Pilot.Slab_p0.Final
import N5Pilot.Slab_m0.Final
import N5Pilot.Slab_p5.Final
import N5Pilot.Slab_m5.Final
import N5Pilot.Slab_p8.Final
import N5Pilot.Slab_m8.Final
import N5Pilot.Slab_p11.Final
import N5Pilot.Slab_m11.Final
/-!
# Item 2: the spin collar (spins `< 2.65°` in the inner region), and the full seam with the local certificate

Eight more slab certificates (`Slab_{p,m}{0,5,8,11}`, same checker as the 16 centre slabs) show that no point of the
Cayley box with a spin coordinate `|z_k| ≥ 225/10000` (k = 0, 5, 8, 11) satisfies the twelve contact inequalities.
With `n5_collar` (centres `< 2.65°`) and `SpinStep` this gives spins `< 2.65°` on the Euler box, and with
`Seam.n5_collar_cube` every one of the twelve coordinates lies in the local certificate's cube.
-/
namespace N5Pilot.SpinTop
open N5Pilot N5Pilot.Geom N5Pilot.Top N5Pilot.Step1 N5Pilot.SpinStep N5Pilot.Seam N5Pilot.IncRed

/-- the four spin coordinates (S: z_0, E_m: z_{3m+5}) -/
def SPIN : List ℕ := [0, 5, 8, 11]
noncomputable section
def CORE_SPIN : ℝ := 225 / 10000

/-- transport one slab theorem (scaled coordinates y = z / RHO) to Cayley coordinates, any threshold `c` -/
lemma glue' (k : ℕ) (s A c : ℝ) (hA : A * RHO k = c)
    (H : ¬ ∃ y : ℕ → ℝ, (∀ i < 12, |y i| ≤ 1) ∧ A ≤ s * y k ∧ ∀ p ∈ Common.gsC, 0 ≤ evp p y) :
    ¬ ∃ z : ℕ → ℝ, inBox z ∧ c ≤ s * z k ∧ ∀ j < 12, 0 ≤ contact j z := by
  rintro ⟨z, hb, hsl, hc⟩
  apply H
  have hz : (fun i => RHO i * (z i / RHO i)) = z := by
    funext i; field_simp [(RHO_pos i).ne']
  refine ⟨fun i => z i / RHO i, fun i hi => ?_, ?_, fun p hp => ?_⟩
  · rw [abs_div, abs_of_pos (RHO_pos i), div_le_one (RHO_pos i)]; exact hb i hi
  · have hr := RHO_pos k
    rw [← hA] at hsl
    rw [mul_div_assoc', le_div_iff₀ hr]; exact hsl
  · obtain ⟨j, hj, rfl⟩ := mem_gsC hp
    rw [gC_nonneg_iff j hj, hz]; exact hc j hj

lemma sp_p0 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ CORE_SPIN ≤ 1 * z 0 ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue' 0 1 (5 / 38) _ (by norm_num [RHO, CORE_SPIN, rhoNum]) (by simpa using Slab_p0.infeasible)
lemma sp_m0 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ CORE_SPIN ≤ -1 * z 0 ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue' 0 (-1) (5 / 38) _ (by norm_num [RHO, CORE_SPIN, rhoNum]) (by simpa using Slab_m0.infeasible)
lemma sp_p5 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ CORE_SPIN ≤ 1 * z 5 ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue' 5 1 (5 / 27) _ (by norm_num [RHO, CORE_SPIN, rhoNum]) (by simpa using Slab_p5.infeasible)
lemma sp_m5 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ CORE_SPIN ≤ -1 * z 5 ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue' 5 (-1) (5 / 27) _ (by norm_num [RHO, CORE_SPIN, rhoNum]) (by simpa using Slab_m5.infeasible)
lemma sp_p8 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ CORE_SPIN ≤ 1 * z 8 ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue' 8 1 (5 / 27) _ (by norm_num [RHO, CORE_SPIN, rhoNum]) (by simpa using Slab_p8.infeasible)
lemma sp_m8 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ CORE_SPIN ≤ -1 * z 8 ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue' 8 (-1) (5 / 27) _ (by norm_num [RHO, CORE_SPIN, rhoNum]) (by simpa using Slab_m8.infeasible)
lemma sp_p11 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ CORE_SPIN ≤ 1 * z 11 ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue' 11 1 (5 / 27) _ (by norm_num [RHO, CORE_SPIN, rhoNum]) (by simpa using Slab_p11.infeasible)
lemma sp_m11 : ¬ ∃ z : ℕ → ℝ, inBox z ∧ CORE_SPIN ≤ -1 * z 11 ∧ ∀ j < 12, 0 ≤ contact j z :=
  glue' 11 (-1) (5 / 27) _ (by norm_num [RHO, CORE_SPIN, rhoNum]) (by simpa using Slab_m11.infeasible)

lemma abs_cases {c t : ℝ} (h : c ≤ |t|) : c ≤ 1 * t ∨ c ≤ -1 * t := by
  rcases le_total 0 t with h0 | h0
  · left; rw [abs_of_nonneg h0] at h; linarith
  · right; rw [abs_of_nonpos h0] at h; linarith

/-- **Spin-slab theorem (Cayley form).** No point of the Cayley box with some spin coordinate
`|z_k| ≥ 225/10000` satisfies all twelve contact inequalities. -/
theorem spin_box_infeasible :
    ¬ ∃ z : ℕ → ℝ, inBox z ∧ (∃ k ∈ SPIN, CORE_SPIN ≤ |z k|) ∧ ∀ j < 12, 0 ≤ contact j z := by
  rintro ⟨z, hb, ⟨k, hk, hz⟩, hc⟩
  simp only [SPIN, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> rcases abs_cases hz with h | h
  exacts [sp_p0 ⟨z, hb, h, hc⟩, sp_m0 ⟨z, hb, h, hc⟩, sp_p5 ⟨z, hb, h, hc⟩, sp_m5 ⟨z, hb, h, hc⟩,
    sp_p8 ⟨z, hb, h, hc⟩, sp_m8 ⟨z, hb, h, hc⟩, sp_p11 ⟨z, hb, h, hc⟩, sp_m11 ⟨z, hb, h, hc⟩]

/-- **Item 2 (spin collar).** On the Euler box (centres `≤ 6°`, `|a_S| ≤ 19°`, `|c_m| ≤ 13.5°`), the twelve incidence
inequalities force all four spins strictly inside 2.65°. -/
theorem n5_spin_collar (x : ℕ → ℝ) (hx : EulerBox x) (hg : ∀ k < 12, 0 ≤ gEuler k x) :
    |x 0| < deg (265 / 100) ∧ ∀ m ∈ [5, 8, 11], |x m| < deg (265 / 100) := by
  have hc := n5_collar x hx hg
  obtain ⟨hang, hb⟩ := step1_box x hx
  have tc : ∀ k ∈ CENTER, |th x k| ≤ UC := fun k hk => tan_centre (hc k hk)
  have hcont : ∀ j < 12, 0 ≤ contact j (zE x) := fun j hj => by rw [contact_euler j hj x hang]; exact hg j hj
  obtain ⟨hC, h0, hsp⟩ := hx
  have bad : ∀ k ∈ SPIN, CORE_SPIN ≤ |zE x k| → False := fun k hk h =>
    spin_box_infeasible ⟨zE x, hb, ⟨k, hk, h⟩, hcont⟩
  have hπ0 : |x 0| < Real.pi := lt_pi_of h0 (by norm_num)
  have t13 : |th x 0| ≤ U13 := tan_half_le _ 19 _ (by norm_num) h0 (by norm_num) (by norm_num [U13])
  have t7 : ∀ m ∈ [5, 8, 11], |th x m| ≤ U7 := fun m hm =>
    tan_half_le _ (27 / 2) _ (by norm_num) (hsp m hm) (by norm_num) (by norm_num [U7])
  obtain ⟨z0, -, -⟩ := zE_tri x 0 rfl
  obtain ⟨-, -, z5⟩ := zE_tri x 3 rfl
  obtain ⟨-, -, z8⟩ := zE_tri x 6 rfl
  obtain ⟨-, -, z11⟩ := zE_tri x 9 rfl
  norm_num only at z0 z5 z8 z11
  have eS : ¬ deg (265 / 100) ≤ |x 0| := fun h => by
    have := spinS _ _ _ t13 (tan_half_ge _ h hπ0) (tc 1 (by simp [CENTER])) (tc 2 (by simp [CENTER]))
    exact bad 0 (by simp [SPIN]) (by rw [z0]; unfold CORE_SPIN; linarith)
  have eE : ∀ o ∈ [3, 6, 9], ¬ deg (265 / 100) ≤ |x (o + 2)| := by
    intro o ho h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · have := spinE _ _ _ (tc 3 (by simp [CENTER])) (tc 4 (by simp [CENTER])) (t7 5 (by simp))
        (tan_half_ge _ h (lt_pi_of (hsp 5 (by simp)) (by norm_num)))
      exact bad 5 (by simp [SPIN]) (by rw [z5]; unfold CORE_SPIN; linarith)
    · have := spinE _ _ _ (tc 6 (by simp [CENTER])) (tc 7 (by simp [CENTER])) (t7 8 (by simp))
        (tan_half_ge _ h (lt_pi_of (hsp 8 (by simp)) (by norm_num)))
      exact bad 8 (by simp [SPIN]) (by rw [z8]; unfold CORE_SPIN; linarith)
    · have := spinE _ _ _ (tc 9 (by simp [CENTER])) (tc 10 (by simp [CENTER])) (t7 11 (by simp))
        (tan_half_ge _ h (lt_pi_of (hsp 11 (by simp)) (by norm_num)))
      exact bad 11 (by simp [SPIN]) (by rw [z11]; unfold CORE_SPIN; linarith)
  refine ⟨not_le.mp eS, fun m hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  exacts [not_le.mp (eE 3 (by simp)), not_le.mp (eE 6 (by simp)), not_le.mp (eE 9 (by simp))]

/-- **The full seam.** On the Euler box, the twelve incidence inequalities put all twelve n5_local coordinates in
the cube `|x_i| ≤ rad_2p65deg_ub = 0.04625123` of the existing local certificate (`LocalCertificate.lean`). -/
theorem n5_inner_cube (x : ℕ → ℝ) (hx : EulerBox x) (hg : ∀ k < 12, 0 ≤ gEuler k x) :
    ∀ i < 12, |x i| ≤ rad_2p65deg_ub := by
  obtain ⟨h0, h1⟩ := n5_spin_collar x hx hg
  exact n5_collar_cube x hx hg ⟨h0.le, fun m hm => (h1 m hm).le⟩
end

end N5Pilot.SpinTop

#print axioms N5Pilot.SpinTop.spin_box_infeasible
#print axioms N5Pilot.SpinTop.n5_spin_collar
#print axioms N5Pilot.SpinTop.n5_inner_cube
