/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RP², N = 1.  A single RP² triangle is a triangle `T` together with its antipode, which never
overlap (`disjoint_self_neg`).  So every edge cosine `c ∈ (-1/2, 1)` is attained, and
`c > -1/2` always (`θ < 180°`): the supremum `θ = 180°` is not attained by a nondegenerate
triangle.  In the degenerate convention of `TrianglesN2` (angle `π`, a hemisphere), the optimum is
a hemisphere together with the opposite hemisphere.
-/
module

public import RP2.Basic
public meta import RP2.Basic

@[expose] public section

namespace SphereTriangles

open SphericalTriangle

namespace RP2

noncomputable section

/-- An equilateral triangle around the `z`-axis, given `h² = (1+2c)/3`, `r² = 2(1-c)/3`,
    `s² = 3` with `h, r, s > 0`. -/
def stdTriAux (h r s : ℝ) (c : ℝ) (hh : h ^ 2 = (1 + 2 * c) / 3) (hr : r ^ 2 = 2 * (1 - c) / 3)
    (hs : s ^ 2 = 3) (hh0 : 0 < h) (hr0 : 0 < r) (hs0 : 0 < s) : SphericalTriangle where
  v := ![![r, 0, h], ![-r / 2, r * s / 2, h], ![-r / 2, -(r * s / 2), h]]
  unit_vertices := by
    intro k
    fin_cases k <;> simp [dot, Matrix.vecHead, Matrix.vecTail]
    · linear_combination hr + hh
    · linear_combination (r ^ 2 / 4) * hs + hr + hh
    · linear_combination (r ^ 2 / 4) * hs + hr + hh
  pos_oriented := by
    simp [det3, dot, cross, Matrix.vecHead, Matrix.vecTail]
    have : 0 < r ^ 2 * s * h := by positivity
    nlinarith

lemma stdTriAux_equilateral (h r s c : ℝ) (hh : h ^ 2 = (1 + 2 * c) / 3)
    (hr : r ^ 2 = 2 * (1 - c) / 3) (hs : s ^ 2 = 3) (hh0 : 0 < h) (hr0 : 0 < r) (hs0 : 0 < s) :
    (stdTriAux h r s c hh hr hs hh0 hr0 hs0).IsEquilateralWithEdgeCos c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [stdTriAux, dot, Matrix.vecHead, Matrix.vecTail]
  · linear_combination (-1 / 2 : ℝ) * hr + hh
  · linear_combination (-r ^ 2 / 4) * hs + (-1 / 2 : ℝ) * hr + hh
  · linear_combination (-1 / 2 : ℝ) * hr + hh

/-- The explicit equilateral triangle with edge cosine `c` around the `z`-axis. -/
def stdTri (c : ℝ) (hc1 : -1 / 2 < c) (hc2 : c < 1) : SphericalTriangle :=
  stdTriAux (Real.sqrt ((1 + 2 * c) / 3)) (Real.sqrt (2 * (1 - c) / 3)) (Real.sqrt 3) c
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by norm_num))
    (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by norm_num))

lemma stdTri_equilateral (c : ℝ) (hc1 : -1 / 2 < c) (hc2 : c < 1) :
    (stdTri c hc1 hc2).IsEquilateralWithEdgeCos c :=
  stdTriAux_equilateral _ _ _ _ _ _ _ _ _ _

/-- Any single triangle is an RP² packing. -/
def single (T : SphericalTriangle) {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) :
    RP2Packing 1 c where
  triangles _ := T
  equilateral _ := hT
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  disjoint_neg i j hij := absurd (Subsingleton.elim i j) hij

/-- **RP², N = 1.** Every edge cosine in `(-1/2, 1)` is attained, and none at or below `-1/2`
    (the angle `θ = 180°` is only reached by the degenerate hemisphere). -/
theorem rp2_n1 :
    (∀ c : ℝ, ∀ _ : RP2Packing 1 c, -1 / 2 < c) ∧
    (∀ c : ℝ, -1 / 2 < c → c < 1 → Nonempty (RP2Packing 1 c)) :=
  ⟨fun _ P => equilateral_cos_gt_neg_half (P.equilateral 0),
   fun c h1 h2 => ⟨single _ (stdTri_equilateral c h1 h2)⟩⟩

/-- **RP², N = 1, degenerate optimum.** A hemisphere (`HemiTriangle`, angle `π`) and its antipodal
    hemisphere have disjoint interiors and together cover every point off the boundary circle. -/
theorem rp2_n1_degenerate (H : HemiTriangle) :
    Disjoint H.openInterior {x | -x ∈ H.openInterior} ∧
    ∀ x : Vec3, dot x x = 1 → dot H.pole x ≠ 0 →
      x ∈ H.openInterior ∨ -x ∈ H.openInterior := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hn
    have h1 := hx.2
    have h2 := hn.2
    rw [dot_neg_right] at h2
    linarith
  · intro x hx hp
    rcases lt_or_gt_of_ne hp with h | h
    · right
      exact ⟨by rw [dot_neg_neg]; exact hx, by rw [dot_neg_right]; linarith⟩
    · left
      exact ⟨hx, h⟩

end

end RP2

end SphereTriangles
