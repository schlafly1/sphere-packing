/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Geo2
import N5Pilot.SP.Vertex
/-! VX from packing non-overlap, in the Euler / `poseR` parametrization.

`PoseMatches T x n`: the sphere-packing triangle `T` has vertices `poseR n x (vtx n p)`, p = 0,1,2 (same order).
Then interior disjointness of two such triangles gives the Euler VX `EVX x A B` used by item 1. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom
noncomputable section

def toVec (v : V3 ℝ) : SphereTriangles.Vec3 := ![v.x, v.y, v.z]

lemma dot_toVec (u v : V3 ℝ) : SphereTriangles.dot (toVec u) (toVec v) = Geom.dot u v := by
  simp [SphereTriangles.dot, toVec, Geom.dot]

lemma cross_toVec (u v : V3 ℝ) : SphereTriangles.cross (toVec u) (toVec v) = toVec (Geom.cross u v) := by
  funext c; fin_cases c <;> simp [SphereTriangles.cross, toVec, Geom.cross]

/-! rotations commute with the cross product and with scaling -/
lemma Rz_cross (t : ℝ) (u v : V3 ℝ) : Rz t (Geom.cross u v) = Geom.cross (Rz t u) (Rz t v) := by
  have h := Real.sin_sq_add_cos_sq t
  simp only [Rz, Geom.cross, V3.mk.injEq]
  refine ⟨by ring, by ring, by linear_combination (-(u.x * v.y - u.y * v.x)) * h⟩
lemma Ry_cross (t : ℝ) (u v : V3 ℝ) : Ry t (Geom.cross u v) = Geom.cross (Ry t u) (Ry t v) := by
  have h := Real.sin_sq_add_cos_sq t
  simp only [Ry, Geom.cross, V3.mk.injEq]
  refine ⟨by ring, by linear_combination (-(u.z * v.x - u.x * v.z)) * h, by ring⟩
lemma Rx_cross (t : ℝ) (u v : V3 ℝ) : Rx t (Geom.cross u v) = Geom.cross (Rx t u) (Rx t v) := by
  have h := Real.sin_sq_add_cos_sq t
  simp only [Rx, Geom.cross, V3.mk.injEq]
  refine ⟨by linear_combination (-(u.y * v.z - u.z * v.y)) * h, by ring, by ring⟩
lemma axis_cross (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 4) (u v : V3 ℝ) :
    axis n (Geom.cross u v) = Geom.cross (axis n u) (axis n v) := by
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp only [axis, Geom.cross, V3.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring3
lemma axisT_cross (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 4) (u v : V3 ℝ) :
    axisT n (Geom.cross u v) = Geom.cross (axisT n u) (axisT n v) := by
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp only [axisT] <;> exact axis_cross _ (by norm_num) u v

lemma poseR_cross (n : ℕ) (hn : n < 5) (x : ℕ → ℝ) (u v : V3 ℝ) :
    poseR n x (Geom.cross u v) = Geom.cross (poseR n x u) (poseR n x v) := by
  unfold poseR
  split_ifs with h0
  · rfl
  · have hn' : 1 ≤ n ∧ n ≤ 4 := ⟨Nat.one_le_iff_ne_zero.mpr h0, by omega⟩
    rw [axisT_cross n hn', Rx_cross, Ry_cross, Rz_cross, axis_cross n hn']

lemma Rz_smul (t c : ℝ) (v : V3 ℝ) : Rz t (smul c v) = smul c (Rz t v) := by
  simp only [Rz, smul]; congr 1 <;> ring
lemma Ry_smul (t c : ℝ) (v : V3 ℝ) : Ry t (smul c v) = smul c (Ry t v) := by
  simp only [Ry, smul]; congr 1 <;> ring
lemma Rx_smul (t c : ℝ) (v : V3 ℝ) : Rx t (smul c v) = smul c (Rx t v) := by
  simp only [Rx, smul]; congr 1 <;> ring
lemma axisT_smul (n : ℕ) (c : ℝ) (v : V3 ℝ) : axisT n (smul c v) = smul c (axisT n v) := by
  unfold axisT; split <;> exact axis_smul _ c v

lemma poseR_smul (n : ℕ) (x : ℕ → ℝ) (c : ℝ) (v : V3 ℝ) : poseR n x (smul c v) = smul c (poseR n x v) := by
  unfold poseR; split_ifs
  · rfl
  · rw [axisT_smul, Rx_smul, Ry_smul, Rz_smul, axis_smul]

/-- the sphere-packing triangle `T` is triangle `n` of the Euler model at angles `x`. -/
def PoseMatches (T : SphereTriangles.SphericalTriangle) (x : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ p : Fin 3, T.v p = toVec (poseR n x (vtx n p))

/-- one direction: every vertex of `A` has an edge of `B` (outward normal `nB`) with `≥ 0`. -/
lemma vx_dir (x : ℕ → ℝ) (A B : ℕ) (hB : B < 5) (TA TB : SphereTriangles.SphericalTriangle)
    (hA : PoseMatches TA x A) (hBm : PoseMatches TB x B) (hd : SphereTriangles.DisjointInteriors TA TB)
    (p : Fin 3) : ∃ e : Fin 3, 0 ≤ Geom.dot (poseR B x (nB B e)) (poseR A x (vtx A p)) := by
  obtain ⟨k, hk⟩ := SphereTriangles.vertex_exclusion TA TB hd p
  have key : ∀ i j : Fin 3, SphereTriangles.dot (SphereTriangles.cross (TB.v i) (TB.v j)) (TA.v p)
      = Geom.dot (poseR B x (Geom.cross (vtx B i) (vtx B j))) (poseR A x (vtx A p)) := by
    intro i j
    rw [hBm i, hBm j, hA p, cross_toVec, dot_toVec, poseR_cross B hB]
  have neg : ∀ e : Fin 3, Geom.dot (poseR B x (nB B e)) (poseR A x (vtx A p))
      = - Geom.dot (poseR B x (Geom.cross (vtx B e) (vtx B ((e + 1) % 3)))) (poseR A x (vtx A p)) := by
    intro e; rw [nB, poseR_smul]; simp only [Geom.dot, smul]; ring
  fin_cases k
  · refine ⟨1, ?_⟩; rw [neg]; have := key 1 2; simp at hk this ⊢; linarith
  · refine ⟨2, ?_⟩; rw [neg]; have := key 2 0; simp at hk this ⊢; linarith
  · refine ⟨0, ?_⟩; rw [neg]; have := key 0 1; simp at hk this ⊢; linarith

/-- **VX from non-overlap.** Two interior-disjoint sphere-packing triangles matching poses `A`, `B` satisfy the
Euler VX `EVX x A B` (both directions). -/
theorem evx_of_disjoint (x : ℕ → ℝ) (A B : ℕ) (hA5 : A < 5) (hB5 : B < 5)
    (TA TB : SphereTriangles.SphericalTriangle) (hA : PoseMatches TA x A) (hB : PoseMatches TB x B)
    (hd : SphereTriangles.DisjointInteriors TA TB) : EVX x A B :=
  ⟨vx_dir x A B hB5 TA TB hA hB hd, vx_dir x B A hA5 TB TA hB hA hd.symm⟩

/-- **Packing form.** If the five triangles of a packing are the poses `0..4` of the Euler model at `x`
(through a relabeling `σ`), then all ten pairs satisfy the Euler VX; in particular the `vx` field of `Item1Hyp`. -/
theorem evx_of_packing {c : ℝ} (P : SphereTriangles.FiveTrianglePacking c) (σ : Fin 5 → Fin 5)
    (hσ : Function.Injective σ) (x : ℕ → ℝ) (hpose : ∀ n : Fin 5, PoseMatches (P.triangles (σ n)) x n)
    (A B : Fin 5) (hAB : A ≠ B) : EVX x A B :=
  evx_of_disjoint x A B A.2 B.2 _ _ (hpose A) (hpose B) (P.pairwise_disjoint _ _ (fun h => hAB (hσ h)))

theorem item1_vx_of_packing {c : ℝ} (P : SphereTriangles.FiveTrianglePacking c) (σ : Fin 5 → Fin 5)
    (hσ : Function.Injective σ) (x : ℕ → ℝ) (hpose : ∀ n : Fin 5, PoseMatches (P.triangles (σ n)) x n) :
    ∀ m : Fin 3, EVX x 1 (m + 2) ∧ EVX x 0 (m + 2) := by
  intro m
  have h1 := evx_of_packing P σ hσ x hpose 1 ⟨m + 2, by omega⟩ (by intro h; have := congrArg Fin.val h; revert this; simp; try omega)
  have h0 := evx_of_packing P σ hσ x hpose 0 ⟨m + 2, by omega⟩ (by intro h; have := congrArg Fin.val h; revert this; simp; try omega)
  exact ⟨by simpa using h1, by simpa using h0⟩

#print axioms evx_of_disjoint
#print axioms item1_vx_of_packing
end
end N5Pilot.AC
