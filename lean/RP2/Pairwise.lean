/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RP² packings at `θ = 90°` for any `N`: an RP² packing with edge cosine `0` is exactly a family of
octant-shaped triangles in which every pair is in the N = 2 position (`rp2_n2_classification`).
-/
module

public import RP2.N2Class
public meta import RP2.N2Class

@[expose] public section

namespace SphereTriangles

open SphericalTriangle

namespace RP2

/-- The pair `(i, j)` of an RP² packing, as an RP² packing of two triangles. -/
def _root_.SphereTriangles.RP2Packing.pair {N : ℕ} {c : ℝ} (P : RP2Packing N c) (i j : Fin N) (hij : i ≠ j) :
    RP2Packing 2 c :=
  P.restrict ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (by simpa using hij)
    · exact absurd hab (by simpa using Ne.symm hij)
    · rfl)

/-- **Pairwise structure.** In an RP² packing at `θ = 90°` (any `N`), every pair `(i, j)` is in the
    N = 2 position: perpendicular great circles `u⊥, w⊥` with `Tᵢ` in `{u ≥ 0, w ≥ 0}`, `-Tⱼ` in
    `{u ≥ 0, w ≤ 0}`, each of type (A) or (B). -/
theorem rp2_pairwise_classification {N : ℕ} (P : RP2Packing N 0) (i j : Fin N) (hij : i ≠ j) :
    ∃ u w : Vec3, dot u u = 1 ∧ dot w w = 1 ∧ dot u w = 0 ∧
      InQuarter (P.triangles i) u w ∧ InQuarter (neg (P.triangles j)) u (-w) ∧
      QuarterType (P.triangles i) u w ∧ QuarterType (neg (P.triangles j)) u (-w) :=
  rp2_n2_classification (P.pair i j hij)

/-- **Converse (any `N`).** Octant-shaped triangles that are pairwise in quarter position form an
    RP² packing at `θ = 90°`. -/
def rp2_of_pairwise_quarters {N : ℕ} (T : Fin N → SphericalTriangle)
    (hT : ∀ i, (T i).IsEquilateralWithEdgeCos 0)
    (h : ∀ i j, i ≠ j → ∃ u w : Vec3, dot u u ≠ 0 ∧ dot w w ≠ 0 ∧
      InQuarter (T i) u w ∧ InQuarter (neg (T j)) u (-w)) : RP2Packing N 0 where
  triangles := T
  equilateral := hT
  disjoint i j hij := by
    obtain ⟨u, w, hu, hw, hq₀, hq₁⟩ := h i j hij
    apply disjoint_of_weak_sep (T i) (T j) u hu (fun k => (hq₀ k).1)
    intro k
    have e0 := (hq₁ 0).1; have e1 := (hq₁ 1).1; have e2 := (hq₁ 2).1
    simp only [neg_v0, neg_v1, neg_v2, dot_neg_right] at e0 e1 e2
    fin_cases k
    · show dot u ((T j).v 0) ≤ 0; linarith
    · show dot u ((T j).v 1) ≤ 0; linarith
    · show dot u ((T j).v 2) ≤ 0; linarith
  disjoint_neg i j hij := by
    obtain ⟨u, w, hu, hw, hq₀, hq₁⟩ := h i j hij
    apply disjoint_of_weak_sep (T i) (neg (T j)) w hw (fun k => (hq₀ k).2)
    intro k; have := (hq₁ k).2; rw [dot_neg_left] at this; linarith

end RP2

end SphereTriangles
