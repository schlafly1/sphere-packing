/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.FarChain
import N5Pilot.Loc.Glue
/-!
# Uniqueness of the N = 5 packing (modulo the far search's claim)

`n5_unique_from_far_root`: if `FarSearchClaimRoot` holds (the far search's claim on its exact root box, proved by
the `native_decide` run as `N5Native.FullR1.far_root`), then every packing of five
congruent equilateral spherical triangles with edge cosine `-1/8` (θ* = arccos(-1/7)) is congruent (rotation, possibly
a mirror, cyclic vertex relabelings) to the C_{3h} model packing `vtx`: after relabeling the triangles by a
permutation `σ`, triangle `n` has vertices exactly `vtx n p`.
-/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom N5Pilot.Seam SphereTriangles

lemma Rz_zero (v : V3 ℝ) : Rz 0 v = v := by cases v; simp [Rz]
lemma Ry_zero (v : V3 ℝ) : Ry 0 v = v := by cases v; simp [Ry]
lemma Rx_zero (v : V3 ℝ) : Rx 0 v = v := by cases v; simp [Rx]

lemma poseR_zero (n : ℕ) (hn : n < 5) (x : ℕ → ℝ) (hx : ∀ i < 12, x i = 0) (v : V3 ℝ) : poseR n x v = v := by
  unfold poseR
  split_ifs with h
  · rfl
  · have hn' : 1 ≤ n ∧ n ≤ 4 := by omega
    have ho : offTab.getD n 0 + 2 < 12 := by
      obtain ⟨h1, h4⟩ := hn'; interval_cases n <;> simp [offTab]
    rw [hx _ (by omega), hx _ (by omega), hx _ ho, Rx_zero, Ry_zero, Rz_zero, axis_axisT n hn']

/-- **N = 5 uniqueness, modulo `FarSearchClaimRoot`.** -/
theorem n5_unique_from_far_root (hF : FarSearchClaimRoot) (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧
        ∀ (n : Fin 5) (p : Fin 3), (P'.triangles (σ n)).v p = toVec (vtx n p) := by
  obtain ⟨P', hc, σ, hσ, x, hpose, hg, hcube⟩ := n5_from_far_root hF P
  have hx := Loc.x_zero_of_cube x hcube hg
  exact ⟨P', hc, σ, hσ, fun n p => by rw [hpose n p, poseR_zero n.1 n.2 x hx]⟩

#print axioms n5_unique_from_far_root
end N5Pilot.AC
