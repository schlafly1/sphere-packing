/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Bridge7
import N5Pilot.SP.Separation
/-!
# The far search's root box, derived in Lean (item (2))

The far search (first the Python program `n5_far.py`, now the `native_decide` run `N5Native.FullR1`) starts
from the root box `lo = (2r, 0, 2r, 0, 2r, 0, 2r, 0)`,
`hi = (π/2, π/3, π − r, 2π, π − r, 2π, π, 2π)` with `r = arccos (2/√7)` the inradius. Here:
* `two_rIn`, `pi_sub_rIn`: `2r = arccos (1/7)` and `π − r = arccos (−2/√7)`;
* `root_facts`: for the canonical labeling (`Far.Normalized`, `Far.FarDom`) of any packing at θ*,
  `t₁ ≤ π/2` (five unit vectors, `five_vectors_nonneg_dot`), `tᵢ ≥ 2r` (interior-disjoint triangles are separated by
  a great circle, `vs_dot_le`), and `t₂, t₃ ≤ π − r` (two centres within `r` of the antipode of `N` would be closer
  than `2r`; `T₄` is the farthest);
* `FarSearchClaimRoot`: the far search's claim with the exact root box as hypotheses, and
  `chainInput_of_claim_root`: it implies the chain inputs for a congruent copy of every packing.
-/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom SphereTriangles

noncomputable section

/-- the inradius `r = arccos (2/√7)` (`r = acos(cos(θ*/2)/sin(π/3))`, `cos θ* = −1/7`) -/
def rIn : ℝ := Real.arccos (2 / Real.sqrt 7)

lemma s7_facts : 0 < Real.sqrt 7 ∧ Real.sqrt 7 ^ 2 = 7 :=
  ⟨Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩

lemma k7_lt_one : 2 / Real.sqrt 7 < 1 := by
  obtain ⟨h0, h2⟩ := s7_facts
  rw [div_lt_one h0]; nlinarith

lemma k7_pos : 0 < 2 / Real.sqrt 7 := div_pos (by norm_num) s7_facts.1

lemma k7_sq : (2 / Real.sqrt 7) ^ 2 = 4 / 7 := by
  rw [div_pow, s7_facts.2]; norm_num

lemma two_rIn : 2 * rIn = Real.arccos (1 / 7) := by
  have hc : Real.cos rIn = 2 / Real.sqrt 7 := Real.cos_arccos (by linarith [k7_pos]) k7_lt_one.le
  have h0 : 0 ≤ rIn := Real.arccos_nonneg _
  have h1 : rIn ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 k7_pos.le
  have hc2 : Real.cos (2 * rIn) = 1 / 7 := by
    rw [Real.cos_two_mul, hc, k7_sq]; norm_num
  rw [← hc2, Real.arccos_cos (by linarith) (by linarith)]

lemma pi_sub_rIn : Real.pi - rIn = Real.arccos (-(2 / Real.sqrt 7)) := by
  rw [Real.arccos_neg]; rfl

lemma vsumT_eq_vs (T : SphericalTriangle) : vsumT T = vs T := by
  funext i; simp [vsumT, vs, Pi.add_apply]

/-- the packing's vertex sums are pairwise `≤ 9/28` -/
lemma pack_dot_le (P : FiveTrianglePacking (-1 / 8)) {i j : Fin 5} (h : i ≠ j) :
    SphereTriangles.dot (vsumT (P.triangles i)) (vsumT (P.triangles j)) ≤ 9 / 28 := by
  rw [vsumT_eq_vs, vsumT_eq_vs]
  exact vs_dot_le (P.equilateral i) (P.equilateral j) (P.pairwise_disjoint i j h)

/-- two unit vectors both closer than `r` to the antipode of `a` are closer than `2r` to each other -/
lemma antipodal {a b c : Vec3} (ha : SphereTriangles.dot a a = 1) (hb : SphereTriangles.dot b b = 1) (hc : SphereTriangles.dot c c = 1)
    (h1 : SphereTriangles.dot a b < -(2 / Real.sqrt 7)) (h2 : SphereTriangles.dot a c < -(2 / Real.sqrt 7)) : 1 / 7 < SphereTriangles.dot b c := by
  set α := - SphereTriangles.dot a b; set β := - SphereTriangles.dot a c
  have hk := k7_pos; have hk2 := k7_sq
  have hα : 2 / Real.sqrt 7 < α := by simp only [α]; linarith
  have hβ : 2 / Real.sqrt 7 < β := by simp only [β]; linarith
  have key : 0 ≤ SphereTriangles.dot b b + SphereTriangles.dot c c + 2 * SphereTriangles.dot b c - 2 * (α + β) * (α + β) + (α + β) ^ 2 * SphereTriangles.dot a a := by
    have e : SphereTriangles.dot b b + SphereTriangles.dot c c + 2 * SphereTriangles.dot b c - 2 * (α + β) * (α + β) + (α + β) ^ 2 * SphereTriangles.dot a a =
        (b 0 + c 0 - (α + β) * (-a 0)) ^ 2 + (b 1 + c 1 - (α + β) * (-a 1)) ^ 2
          + (b 2 + c 2 - (α + β) * (-a 2)) ^ 2 := by
      simp only [α, β]; unfold SphereTriangles.dot; ring
    rw [e]; positivity
  rw [ha, hb, hc] at key
  have : 16 / 7 < (α + β) ^ 2 := by nlinarith
  nlinarith

lemma centre_dot (P : FiveTrianglePacking (-1 / 8)) (σ : Fin 5 → Fin 5) (xf : Fin 8 → ℝ)
    (hcs : ∀ i : Fin 5, vsumT (P.triangles (σ i)) = (3 / 2 : ℝ) • Qmap (Far.centre xf i)) (i j : Fin 5) :
    SphereTriangles.dot (vsumT (P.triangles (σ i))) (vsumT (P.triangles (σ j))) = 9 / 4 * SphereTriangles.dot (Far.centre xf i) (Far.centre xf j) := by
  rw [hcs i, hcs j, dot_smul_left', dot_smul_right', dot_Qmap]; ring

lemma centre_sep (P : FiveTrianglePacking (-1 / 8)) (σ : Fin 5 → Fin 5) (xf : Fin 8 → ℝ)
    (hσ : Function.Injective σ)
    (hcs : ∀ i : Fin 5, vsumT (P.triangles (σ i)) = (3 / 2 : ℝ) • Qmap (Far.centre xf i)) {i j : Fin 5} (h : i ≠ j) :
    SphereTriangles.dot (Far.centre xf i) (Far.centre xf j) ≤ 1 / 7 := by
  have := pack_dot_le P (fun e => h (hσ e))
  rw [centre_dot P σ xf hcs] at this; linarith

lemma sdist_N_centre (xf : Fin 8 → ℝ) (hD : Far.FarDom xf) :
    Far.sdist Far.N (Far.centre xf 1) = xf 0 ∧ Far.sdist Far.N (Far.centre xf 2) = xf 2 ∧
    Far.sdist Far.N (Far.centre xf 3) = xf 4 ∧ Far.sdist Far.N (Far.centre xf 4) = xf 6 := by
  obtain ⟨h0, h2, h4, h6, -⟩ := hD
  exact ⟨Far.sdist_N_cen _ _ h0.1 h0.2, Far.sdist_N_cen _ _ h2.1 h2.2, Far.sdist_N_cen _ _ h4.1 h4.2,
    Far.sdist_N_cen _ _ h6.1 h6.2⟩

lemma ge_two_rIn {u : Vec3} (h : SphereTriangles.dot Far.N u ≤ 1 / 7) : 2 * rIn ≤ Far.sdist Far.N u := by
  rw [two_rIn]; exact Real.antitone_arccos h

lemma lt_of_far {u : Vec3} (h : Real.pi - rIn < Far.sdist Far.N u) : SphereTriangles.dot Far.N u < -(2 / Real.sqrt 7) := by
  by_contra hc; push_neg at hc
  rw [pi_sub_rIn] at h
  exact absurd (Real.antitone_arccos hc) (not_le.2 h)

/-- **Root-box facts** for the canonical labeling of any packing at θ*. -/
theorem root_facts (P : FiveTrianglePacking (-1 / 8)) (σ : Fin 5 → Fin 5) (xf : Fin 8 → ℝ)
    (hσ : Function.Injective σ)
    (hcs : ∀ i : Fin 5, vsumT (P.triangles (σ i)) = (3 / 2 : ℝ) • Qmap (Far.centre xf i))
    (hN : Far.Normalized xf) (hD : Far.FarDom xf) :
    xf 0 ≤ Real.pi / 2 ∧ (2 * rIn ≤ xf 0 ∧ 2 * rIn ≤ xf 2 ∧ 2 * rIn ≤ xf 4 ∧ 2 * rIn ≤ xf 6) ∧
      xf 2 ≤ Real.pi - rIn ∧ xf 4 ≤ Real.pi - rIn := by
  obtain ⟨e1, e2, e3, e4⟩ := sdist_N_centre xf hD
  have c0 : Far.centre xf 0 = Far.N := rfl
  have sep := @centre_sep P σ xf hσ hcs
  have u := Far.centre_unit xf
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨i, j, hij, hd⟩ := five_vectors_nonneg_dot (Far.centre xf)
    exact (hN.pin i j hij).trans (Real.arccos_le_pi_div_two.2 hd)
  · rw [← e1]; exact ge_two_rIn (by rw [← c0]; exact sep (by decide))
  · rw [← e2]; exact ge_two_rIn (by rw [← c0]; exact sep (by decide))
  · rw [← e3]; exact ge_two_rIn (by rw [← c0]; exact sep (by decide))
  · rw [← e4]; exact ge_two_rIn (by rw [← c0]; exact sep (by decide))
  · by_contra h; push_neg at h
    have a2 := lt_of_far (by rw [e2]; exact h)
    have a4 := lt_of_far (by rw [e4]; exact lt_of_lt_of_le h hN.t24)
    have := antipodal (u 0) (u 2) (u 4) a2 a4
    linarith [sep (show (2 : Fin 5) ≠ 4 by decide)]
  · by_contra h; push_neg at h
    have a3 := lt_of_far (by rw [e3]; exact h)
    have a4 := lt_of_far (by rw [e4]; exact lt_of_lt_of_le h hN.t34)
    have := antipodal (u 0) (u 3) (u 4) a3 a4
    linarith [sep (show (3 : Fin 5) ≠ 4 by decide)]

/-- **The far search's claim on its exact root box.** For the canonical labeling (injective `σ`, gauge
`T_{σ0}` = the model's N triangle, centres `(3/2)·Q·centre`, `Normalized`, `FarDom`) with `ψ₁ ∈ [0, π/3]`,
`t₁ ≤ π/2`, all `tᵢ ≥ 2r`, `t₂, t₃ ≤ π − r` (so `xf` lies in the far search's root box and satisfies its ordering
constraints), the far run's collar output holds. Proved by the `native_decide` run: `N5Native.FullR1.far_root`. -/
def FarSearchClaimRoot : Prop :=
  ∀ (P : FiveTrianglePacking (-1 / 8)) (σ : Fin 5 → Fin 5) (xf : Fin 8 → ℝ), Function.Injective σ →
    (∃ k : Fin 3, ∀ p : Fin 3, (P.triangles (σ 0)).v (p + k) = toVec (vtx 0 p)) →
    (∀ i : Fin 5, vsumT (P.triangles (σ i)) = (3 / 2 : ℝ) • Qmap (Far.centre xf i)) →
    Far.Normalized xf → Far.FarDom xf → 0 ≤ xf 1 → xf 1 ≤ Real.pi / 3 →
    xf 0 ≤ Real.pi / 2 → (2 * rIn ≤ xf 0 ∧ 2 * rIn ≤ xf 2 ∧ 2 * rIn ≤ xf 4 ∧ 2 * rIn ≤ xf 6) →
    xf 2 ≤ Real.pi - rIn → xf 4 ≤ Real.pi - rIn →
    ∀ j : Fin 8, (j : ℕ) < 7 → |xf j - cSym j| ≤ degA 6

theorem claimDom_of_root (h : FarSearchClaimRoot) : FarSearchClaimDom := by
  intro P σ xf hσ hg hcs hN hD h0 h1
  obtain ⟨r1, r2, r3, r4⟩ := root_facts P σ xf hσ hcs hN hD
  exact h P σ xf hσ hg hcs hN hD h0 h1 r1 r2 r3 r4

/-- **End to end (root box).** Given the far search's claim on its exact root box, every packing at θ* is
congruent to one satisfying the inputs of `n5_chain`. -/
theorem chainInput_of_claim_root (hF : FarSearchClaimRoot) (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧ ChainInput P' :=
  chainInput_of_claim_dom (claimDom_of_root hF) P

end
end N5Pilot.AC

#print axioms N5Pilot.AC.root_facts
#print axioms N5Pilot.AC.chainInput_of_claim_root
