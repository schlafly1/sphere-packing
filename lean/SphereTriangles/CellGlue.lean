/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  hRed glue: a whole relative-pose cell is certified by one integer atom.
  Combines `poseA_vertex`/`poseB_vertex` (cell radius hd + S·w + ρ) with
  `OverlapCert.not_disjoint_of_atomCheckZ`. `S` is certified from a rational lower bound on the
  vertex z-coordinate (`sinBound_of_z`); `ρ` (rounding of the mid-pose vertices to the integer
  data) is an explicit hypothesis discharged by interval trig (`IntervalTrig.lean`).
-/
module

public import SphereTriangles.PoseCellB
public meta import SphereTriangles.PoseCellB


@[expose] public section

namespace SphereTriangles
open OverlapCert

/-- Certified `S ≥ sin R`: a unit vertex with `z ≥ c₀ ≥ 0` has `x₀²+x₁² ≤ S²` once `1 - c₀² ≤ S²`. -/
lemma sinBound_of_z {x : Vec3} {c₀ S : ℝ} (hx : dot x x = 1) (hc : 0 ≤ c₀) (hz : c₀ ≤ x 2)
    (hS : 1 - c₀ ^ 2 ≤ S ^ 2) : x 0 ^ 2 + x 1 ^ 2 ≤ S ^ 2 := by
  have : dot x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by simp only [dot]; ring
  nlinarith

/-- **Cell certificate.** For every pose (β, d, σ) in the cell around (β₀, d₀, σ₀), the triangles
    `Rz(β)T₀` and `Ry(d)Rz(σ)T₀` overlap, provided the integer atom passes and the radius budget
    `hd + S·w + ρ ≤ E/D` holds. -/
theorem cell_not_disjoint (T₀ : SphericalTriangle) {A B : Fin 3 → AtomCore.ZV} {P : AtomCore.ZV}
    {D Dp E : Int} {β β₀ d d₀ σ σ₀ hd w S ρ : ℝ}
    (hS : 0 ≤ S) (hT : ∀ k, (T₀.v k) 0 ^ 2 + (T₀.v k) 1 ^ 2 ≤ S ^ 2)
    (hhd : 0 ≤ hd) (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hbb : |β - β₀| ≤ w) (hdd : |d - d₀| ≤ hd) (hss : |σ - σ₀| ≤ w)
    (hA : ∀ k, dot (fun i => (rotZ β₀).app (T₀.v k) i - scl (A k) D i)
                   (fun i => (rotZ β₀).app (T₀.v k) i - scl (A k) D i) ≤ ρ ^ 2)
    (hB : ∀ k, dot (fun i => (rotY d₀).app ((rotZ σ₀).app (T₀.v k)) i - scl (B k) D i)
                   (fun i => (rotY d₀).app ((rotZ σ₀).app (T₀.v k)) i - scl (B k) D i) ≤ ρ ^ 2)
    (hbud : hd + S * w + ρ ≤ (E : ℝ) / D)
    (h : AtomCore.atomCheckZ A B P D Dp E = true) :
    ¬ DisjointInteriors ((rotZ β).tri T₀) ((rotY d).tri ((rotZ σ).tri T₀)) := by
  have hE0 : 0 ≤ hd + S * w + ρ := by positivity
  apply not_disjoint_of_atomCheckZ (A := A) (B := B) (P := P) (Dp := Dp) _ _ h
  · intro k
    have h1 := poseA_vertex hS (hT k) hw hρ hbb (hA k)
    have h2 : (S * w + ρ) ^ 2 ≤ ((E : ℝ) / D) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    exact (le_of_eq (by rfl)).trans (h1.trans h2)
  · intro k
    have h1 := poseB_vertex (T₀.unit_vertices k) hS (hT k) hhd hw hρ hdd hss (hB k)
    have h2 : (hd + S * w + ρ) ^ 2 ≤ ((E : ℝ) / D) ^ 2 := pow_le_pow_left₀ hE0 hbud 2
    exact (le_of_eq (by rfl)).trans (h1.trans h2)

end SphereTriangles
