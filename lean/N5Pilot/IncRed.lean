/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Step1
import N5Pilot.Geom.Edges0
import N5Pilot.Geom.Edges1
import N5Pilot.Geom.Edges2
import N5Pilot.Geom.Edges3
import N5Pilot.Geom.Edges4
import N5Pilot.Geom.Edges5
/-!
# Step 2, first piece: the quantitative part of the incidence reduction

On the whole Euler box (centres `≤ 6°`, spins `|a_S| ≤ 19°`, `|c_m| ≤ 13.5°`; no lower bound on the centres), each of
the 12 incident vertices lies strictly inside the two non-touching edge half-spaces of the other triangle.
Hence if an incidence function were negative (`gEuler k x < 0`), the vertex would lie in the open cone of the other
triangle (`incidence_reduction`). Turning "a vertex in the open cone of another triangle" into "the two triangles
overlap" needs the packing definitions (not here).
-/
namespace N5Pilot.IncRed
open N5Pilot N5Pilot.ML3 N5Pilot.Geom N5Pilot.Top N5Pilot.Step1

noncomputable section

/-- step 1, outer part only: the Euler box maps into the Cayley box -/
theorem step1_box (x : ℕ → ℝ) (hx : EulerBox x) : AngOK x ∧ inBox (zE x) := by
  obtain ⟨hC, h0, hsp⟩ := hx
  have t6 : ∀ k ∈ CENTER, |th x k| ≤ U6 := fun k hk =>
    tan_half_le _ 6 _ (by norm_num) (hC k hk) (by norm_num) (by norm_num [U6])
  have t13 : |th x 0| ≤ U13 := tan_half_le _ 19 _ (by norm_num) h0 (by norm_num) (by norm_num [U13])
  have t7 : ∀ m ∈ [5, 8, 11], |th x m| ≤ U7 := fun m hm =>
    tan_half_le _ (27 / 2) _ (by norm_num) (hsp m hm) (by norm_num) (by norm_num [U7])
  have hπ : ∀ i < 12, |x i| < Real.pi := by
    intro i hi
    interval_cases i
    · exact lt_pi_of h0 (by norm_num)
    · exact lt_pi_of (hC 1 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 2 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 3 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 4 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hsp 5 (by simp)) (by norm_num)
    · exact lt_pi_of (hC 6 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 7 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hsp 8 (by simp)) (by norm_num)
    · exact lt_pi_of (hC 9 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hC 10 (by simp [CENTER])) (by norm_num)
    · exact lt_pi_of (hsp 11 (by simp)) (by norm_num)
  obtain ⟨wS, oS0, oS1, oS2, -⟩ := triS (th x 0) (th x 1) (th x 2) t13 (t6 1 (by simp [CENTER])) (t6 2 (by simp [CENTER]))
  obtain ⟨wE0, oE00, oE01, oE02, -⟩ := triE (th x 3) (th x 4) (th x 5) (t6 3 (by simp [CENTER])) (t6 4 (by simp [CENTER])) (t7 5 (by simp))
  obtain ⟨wE1, oE10, oE11, oE12, -⟩ := triE (th x 6) (th x 7) (th x 8) (t6 6 (by simp [CENTER])) (t6 7 (by simp [CENTER])) (t7 8 (by simp))
  obtain ⟨wE2, oE20, oE21, oE22, -⟩ := triE (th x 9) (th x 10) (th x 11) (t6 9 (by simp [CENTER])) (t6 10 (by simp [CENTER])) (t7 11 (by simp))
  obtain ⟨z0, z1, z2⟩ := zE_tri x 0 rfl
  obtain ⟨z3, z4, z5⟩ := zE_tri x 3 rfl
  obtain ⟨z6, z7, z8⟩ := zE_tri x 6 rfl
  obtain ⟨z9, z10, z11⟩ := zE_tri x 9 rfl
  norm_num only at z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11
  refine ⟨⟨hπ, ?_⟩, ?_⟩
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> norm_num <;> linarith
  · intro i hi
    interval_cases i <;> simp only [RHO, rhoNum, List.getD_cons_zero, List.getD_cons_succ] <;> norm_num
    · rw [z0]; linarith
    · rw [z1]; linarith
    · rw [z2]; linarith
    · rw [z3]; linarith
    · rw [z4]; linarith
    · rw [z5]; linarith
    · rw [z6]; linarith
    · rw [z7]; linarith
    · rw [z8]; linarith
    · rw [z9]; linarith
    · rw [z10]; linarith
    · rw [z11]; linarith

lemma edgeNeg_all (m : ℕ) (hm : m < 24) (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) :
    edgeNum m (fun i => RHO i * y i) < 0 := by
  interval_cases m
  exacts [edgeNeg0 y hy, edgeNeg1 y hy, edgeNeg2 y hy, edgeNeg3 y hy, edgeNeg4 y hy, edgeNeg5 y hy, edgeNeg6 y hy,
    edgeNeg7 y hy, edgeNeg8 y hy, edgeNeg9 y hy, edgeNeg10 y hy, edgeNeg11 y hy, edgeNeg12 y hy, edgeNeg13 y hy,
    edgeNeg14 y hy, edgeNeg15 y hy, edgeNeg16 y hy, edgeNeg17 y hy, edgeNeg18 y hy, edgeNeg19 y hy, edgeNeg20 y hy,
    edgeNeg21 y hy, edgeNeg22 y hy, edgeNeg23 y hy]

/-- the 24 non-touching edge functions are negative on the whole Cayley box -/
theorem edges_neg_box (z : ℕ → ℝ) (hz : inBox z) (m : ℕ) (hm : m < 24) : edgeF m z < 0 := by
  have hzz : (fun i => RHO i * (z i / RHO i)) = z := by
    funext i; field_simp [(RHO_pos i).ne']
  rw [edgeF_neg_iff, ← hzz]
  apply edgeNeg_all m hm
  intro i hi
  rw [abs_div, abs_of_pos (RHO_pos i), div_le_one (RHO_pos i)]; exact hz i hi

/-- the same in the n5_local Euler coordinates, on the whole Euler box -/
theorem edges_neg_euler (x : ℕ → ℝ) (hx : EulerBox x) (m : ℕ) (hm : m < 24) : edgeEuler m x < 0 := by
  obtain ⟨hA, hB⟩ := step1_box x hx
  rw [← edge_euler m hm x hA]; exact edges_neg_box _ hB m hm

/-- **Incidence reduction (quantitative part).** On the Euler box, if incidence function k is negative, the
incident vertex `p` of triangle `i` is strictly inside all three edge half-spaces of triangle `j`, i.e. in the open
cone of triangle `j`: the function itself and the two non-touching edge functions `2k`, `2k+1` are all `< 0`. -/
theorem incidence_reduction (x : ℕ → ℝ) (hx : EulerBox x) (k : ℕ) (hk : k < 12) (hneg : gEuler k x < 0) :
    gEuler k x < 0 ∧ edgeEuler (2 * k) x < 0 ∧ edgeEuler (2 * k + 1) x < 0 :=
  ⟨hneg, edges_neg_euler x hx _ (by omega), edges_neg_euler x hx _ (by omega)⟩

/-- the three functions in `incidence_reduction` are the three edge functions of triangle `j` at vertex `p` of
triangle `i` (same vertex, same triangle `j`, edges `a`, `a+1`, `a+2`) -/
theorem incidence_edges (k : ℕ) (hk : k < 12) :
    (edg (2 * k)).1 = (inc k).1 ∧ (edg (2 * k)).2.1 = (inc k).2.1 ∧ (edg (2 * k)).2.2.1 = (inc k).2.2.1 ∧
    (edg (2 * k)).2.2.2.1 = ((inc k).2.2.2.1 + 1) % 3 ∧
    (edg (2 * k + 1)).1 = (inc k).1 ∧ (edg (2 * k + 1)).2.1 = (inc k).2.1 ∧ (edg (2 * k + 1)).2.2.1 = (inc k).2.2.1 ∧
    (edg (2 * k + 1)).2.2.2.1 = ((inc k).2.2.2.1 + 2) % 3 := by
  interval_cases k <;> simp [edg, edgeTab, inc, incTab]
end
end N5Pilot.IncRed

#print axioms N5Pilot.IncRed.edges_neg_euler
#print axioms N5Pilot.IncRed.incidence_reduction
#print axioms N5Pilot.IncRed.incidence_edges
