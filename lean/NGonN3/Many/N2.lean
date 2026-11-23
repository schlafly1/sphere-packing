/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Two regular spherical `n`-gons (`n ≥ 3`, every `n`). At circumradius `π/2` the vertices lie on
the great circle orthogonal to the center, every edge normal is a positive multiple of the
center, and the open `n`-gon is the open hemisphere. Two such hemispheres are disjoint exactly
when their centers are antipodal, and the two hemispheres about `±e_z` give a packing.
-/
module

public import NGonN3.Many.Cap
public meta import NGonN3.Many.Cap

@[expose] public section

namespace NGonN3

noncomputable section

open Real

variable {n : ℕ}

lemma normal_half_pi (P : RegularNGon n (π / 2)) (k : ℤ) :
    P.normal k = (2 * sn n * cn n) • P.center := by
  rw [P.normal_eq, P.center_eq_act]
  have : nvec n (π / 2) k = cn n • ez := by
    funext i; induction i using fin3_cases' <;> simp [nvec, ez]
  rw [this, Frame.act_smul, smul_smul]
  unfold lam; rw [sin_pi_div_two]; ring_nf

/-- **Hemisphere.** At circumradius `π/2` the open `n`-gon is the open hemisphere about its
center. -/
theorem two_ngon_hemisphere (hn : 3 ≤ n) (P : RegularNGon n (π / 2)) :
    P.openInterior = {x | x ∈ UnitSphere ∧ 0 < dot P.center x} := by
  have hpos : 0 < 2 * sn n * cn n := by have := sn_pos hn; have := cn_pos hn; positivity
  ext x
  simp only [RegularNGon.openInterior, Set.mem_ofPred_eq, normal_half_pi, dot_smul_left]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, pos_of_mul_pos_right (h 0) hpos.le⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun _ => mul_pos hpos h⟩

/-- **Two `n`-gons: antipodal.** Two `n`-gons of circumradius `π/2` with disjoint interiors
have antipodal centers. -/
theorem two_ngon_antipodal (hn : 3 ≤ n) {P Q : RegularNGon n (π / 2)}
    (h : DisjointInteriors P Q) : Q.center = -P.center := by
  set s := P.center + Q.center with hs
  have hss : dot s s = 0 := by
    rcases (dot_self_nonneg s).lt_or_eq with hlt | heq
    · exfalso
      set d := dot P.center Q.center
      have hsd : dot s s = 2 + 2 * d := by
        rw [hs, dot_add_left, dot_add_right, dot_add_right, P.center_unit, Q.center_unit,
          dot_comm Q.center P.center]; ring
      have hd : 0 < 1 + d := by linarith
      have hPs : dot P.center s = 1 + d := by rw [hs, dot_add_right, P.center_unit]
      have hQs : dot Q.center s = 1 + d := by
        rw [hs, dot_add_right, Q.center_unit, dot_comm Q.center P.center]; ring
      clear_value s
      set x := (Real.sqrt (dot s s))⁻¹ • s
      have hxu : x ∈ UnitSphere := normalize_unit s hlt
      have hr : 0 < (Real.sqrt (dot s s))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hlt)
      have h1 : x ∈ P.openInterior := by
        rw [two_ngon_hemisphere hn]
        exact ⟨hxu, by simp only [x, dot_smul_right, hPs]; positivity⟩
      have h2 : x ∈ Q.openInterior := by
        rw [two_ngon_hemisphere hn]
        exact ⟨hxu, by simp only [x, dot_smul_right, hQs]; positivity⟩
      exact Set.disjoint_left.mp h h1 h2
    · exact heq.symm
  have := eq_zero_of_dot_self_eq_zero s hss
  rw [hs] at this
  exact eq_neg_of_add_eq_zero_right this

/-- The half-turn about `e_x`. -/
def flipX : Frame where
  a := ![1, 0, 0]
  b := ![0, -1, 0]
  c := ![0, 0, -1]
  aa := by simp [dot]
  bb := by simp [dot]
  cc := by simp [dot]
  ab := by simp [dot]
  bc := by simp [dot]
  ac := by simp [dot]
  pos := by simp [det3, dot, cross]

/-- **Two `n`-gons: attainment.** Two hemispherical `n`-gons with antipodal centers pack. -/
theorem two_ngon_attained (hn : 3 ≤ n) : Nonempty (NGonPacking n 2 (π / 2)) := by
  let P := stdNGon n (π / 2)
  let Q := P.rotate flipX
  have hQc : Q.center = -P.center := by
    simp only [Q, RegularNGon.center_rotate, P, stdNGon_center]
    funext i; induction i using fin3_cases' <;> simp [Frame.act, comb, flipX, ez]
  have hdis : DisjointInteriors P Q := by
    rw [DisjointInteriors, Set.disjoint_left, two_ngon_hemisphere hn, two_ngon_hemisphere hn,
      hQc]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    rw [dot_neg_left] at h2; linarith
  refine ⟨⟨![P, Q], fun i j hij => ?_⟩⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hdis
  · exact hdis.symm
  · exact absurd rfl hij

end

end NGonN3
