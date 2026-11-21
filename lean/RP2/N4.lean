/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RP², N = 4: the regular octahedron.

* `rp2_n4_sharp_bound`: `θ ≤ 90°` (from N = 2 by restriction), attained by four coordinate octants.
* `rp2_n4_octahedron`: every optimal RP² 4-packing is the regular octahedron: in some orthonormal
  frame every triangle is a coordinate octant.  Proof: the 8 lifts form an optimal S² 8-packing, so
  `n8_classification` gives a twisted octahedron (upper octants, lower octants turned by `(c, s)`
  about the pole).  The antipode of a triangle is a triangle of the packing on the other side, which
  forces `c = 0` or `s = 0`: the twist is a multiple of `90°`, so there is no twist family in RP².
-/
module

public import RP2.Pairwise
public meta import RP2.Pairwise
public import SphereTriangles.N8ClassMain
public meta import SphereTriangles.N8ClassMain

@[expose] public section

namespace SphereTriangles

open SphericalTriangle N8

namespace RP2

/-! ### Attainment -/

/-- Signs of the four upper octants. -/
def oct4 : Fin 4 → Bool × Bool := ![(true, true), (false, true), (false, false), (true, false)]

noncomputable def octUpper (i : Fin 4) : SphericalTriangle := octTri (oct4 i).1 (oct4 i).2 true

noncomputable def n4Octahedron : RP2Packing 4 0 :=
  rp2_of_pairwise_quarters octUpper (fun i => octTri_equilateral _ _ _) (by
    intro i j hij
    refine ⟨![if (oct4 i).1 = (oct4 j).1 then 0 else sg (oct4 i).1,
              if (oct4 i).1 = (oct4 j).1 then sg (oct4 i).2 else 0, 0],
            ![0, 0, 1], ?_, by simp [dot], ?_, ?_⟩ <;>
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (unfold InQuarter; intro k; fin_cases k <;>
          simp [octUpper, neg, oct4, octTri, octV, sg, dot])
      | simp [dot, oct4, sg]
    )

theorem rp2_n4_sharp_bound :
    (∀ c : ℝ, ∀ _ : RP2Packing 4 c, 0 ≤ c) ∧ Nonempty (RP2Packing 4 0) :=
  ⟨fun _ P => rp2_cos_nonneg_of_two_le (by norm_num) P, ⟨n4Octahedron⟩⟩

/-! ### Uniqueness: the regular octahedron -/

/-- Index the eight lifts. -/
def idx8 : Fin 8 → Fin 4 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true), (2, false), (2, true), (3, false), (3, true)]

lemma idx8_injective : Function.Injective idx8 := by
  unfold Function.Injective; decide

/-- The eight lifts of an RP² 4-packing form an S² 8-packing. -/
def toEight {c : ℝ} (P : RP2Packing 4 c) : EightTrianglePacking c where
  triangles k := P.lift (idx8 k)
  equilateral k := P.lift_equilateral _
  pairwise_disjoint i j h := P.lift_disjoint (idx8_injective.ne h)

lemma hv_mem {T : SphericalTriangle} {f : Fin 3 → Vec3} (h : HasVertices T (f 0) (f 1) (f 2))
    (k : Fin 3) : ∃ j, T.v j = f k := by
  fin_cases k
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

lemma hv_cover {T : SphericalTriangle} {f : Fin 3 → Vec3} (h : HasVertices T (f 0) (f 1) (f 2))
    (j : Fin 3) : ∃ k, T.v j = f k := by
  rcases h.1 j with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

lemma ref_z_upper (c s : ℝ) (b0 b1 : Bool) (k : Fin 3) : 0 ≤ refVertex c s true b0 b1 k 2 := by
  cases b0 <;> cases b1 <;> fin_cases k <;> simp [refVertex, octV, sg]

lemma ref_z_lower (c s : ℝ) (b0 b1 : Bool) (k : Fin 3) : refVertex c s false b0 b1 k 2 ≤ 0 := by
  cases b0 <;> cases b1 <;> fin_cases k <;> simp [refVertex, octV, sg]

lemma ref_pole_upper (c s : ℝ) (b0 b1 : Bool) : ∃ k, refVertex c s true b0 b1 k 2 = 1 := by
  cases b0 <;> cases b1 <;>
    first
    | (refine ⟨0, ?_⟩; simp [refVertex, octV, sg]; done)
    | (refine ⟨1, ?_⟩; simp [refVertex, octV, sg]; done)
    | (refine ⟨2, ?_⟩; simp [refVertex, octV, sg]; done)

lemma ref_pole_lower (c s : ℝ) (b0 b1 : Bool) : ∃ k, refVertex c s false b0 b1 k 2 = -1 := by
  cases b0 <;> cases b1 <;>
    first
    | (refine ⟨0, ?_⟩; simp [refVertex, octV, sg]; done)
    | (refine ⟨1, ?_⟩; simp [refVertex, octV, sg]; done)
    | (refine ⟨2, ?_⟩; simp [refVertex, octV, sg]; done)

lemma lower_eq_axis {c s : ℝ} {b0 b1 b0' b1' : Bool} {k : Fin 3}
    (h : -(refVertex c s true b0 b1 0) = refVertex c s false b0' b1' k) : c = 0 ∨ s = 0 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  fin_cases k <;> cases b0 <;> cases b1 <;> cases b0' <;> cases b1' <;>
    simp [refVertex, octV, sg] at e0 e1 e2 <;>
    first
    | (left; linarith)
    | (right; linarith)
    | (exfalso; linarith)
    | simp_all

/-- In reference coordinates: if `B = -A` as vertex sets and both are faces of the twisted
    octahedron `(c, s)`, the twist is a multiple of `90°`. -/
lemma twist_axis_of_antipodal {c s : ℝ} {A B : SphericalTriangle}
    (hneg : ∀ k, ∃ j, B.v j = -A.v k) (hneg' : ∀ j, ∃ k, A.v k = -B.v j)
    {u0 u1 b0 b1 b0' b1' : Bool}
    (hA : HasVertices A (refVertex c s u0 b0 b1 0) (refVertex c s u0 b0 b1 1)
      (refVertex c s u0 b0 b1 2))
    (hB : HasVertices B (refVertex c s u1 b0' b1' 0) (refVertex c s u1 b0' b1' 1)
      (refVertex c s u1 b0' b1' 2)) : c = 0 ∨ s = 0 := by
  cases u0 <;> cases u1
  · -- both lower: `A` has the vertex `-e₂`, so `B` has `e₂`
    exfalso
    obtain ⟨k0, hk0⟩ := ref_pole_lower c s b0 b1
    obtain ⟨j, hj⟩ := hv_mem hA k0
    obtain ⟨j', hj'⟩ := hneg j
    obtain ⟨k', hk'⟩ := hv_cover hB j'
    have h1 := congrFun hj' 2
    rw [hk', Pi.neg_apply, hj, hk0] at h1
    have := ref_z_lower c s b0' b1' k'
    linarith
  · -- `A` lower, `B` upper
    obtain ⟨j', hj'⟩ := hv_mem hB 0
    obtain ⟨k, hk⟩ := hneg' j'
    obtain ⟨k', hk'⟩ := hv_cover hA k
    rw [hk', hj'] at hk
    exact lower_eq_axis hk.symm
  · -- `A` upper, `B` lower
    obtain ⟨j, hj⟩ := hv_mem hA 0
    obtain ⟨j', hj'⟩ := hneg j
    obtain ⟨k', hk'⟩ := hv_cover hB j'
    rw [hk', hj] at hj'
    exact lower_eq_axis hj'.symm
  · exfalso
    obtain ⟨k0, hk0⟩ := ref_pole_upper c s b0 b1
    obtain ⟨j, hj⟩ := hv_mem hA k0
    obtain ⟨j', hj'⟩ := hneg j
    obtain ⟨k', hk'⟩ := hv_cover hB j'
    have h1 := congrFun hj' 2
    rw [hk', Pi.neg_apply, hj, hk0] at h1
    have := ref_z_upper c s b0' b1' k'
    linarith

lemma pullVertex_neg (F : ONBFrame) (x : Vec3) : pullVertex F (-x) = -pullVertex F x := by
  funext i; fin_cases i <;> simp [pullVertex, dot_neg_right]

/-- **RP², N = 4 uniqueness.** Every optimal RP² 4-packing is the regular octahedron: in some
    orthonormal frame each triangle is a coordinate octant. -/
theorem rp2_n4_octahedron (P : RP2Packing 4 0) :
    ∃ F : ONBFrame, ∀ i : Fin 4, ∃ b0 b1 b2 : Bool,
      HasVertices (P.triangles i)
        (preimage F (octV b0 b1 b2 0))
        (preimage F (octV b0 b1 b2 1))
        (preimage F (octV b0 b1 b2 2)) := by
  set E := toEight P
  obtain ⟨F, c, s, hcs, hall⟩ := n8_classification E
  have hE0 : E.triangles 0 = P.triangles 0 := rfl
  have hE1 : E.triangles 1 = neg (P.triangles 0) := rfl
  have haxis : c = 0 ∨ s = 0 := by
    obtain ⟨u0, b0, b1, h0⟩ := hall 0
    obtain ⟨u1, b0', b1', h1⟩ := hall 1
    have p0 := hasVertices_pull F h0
    have p1 := hasVertices_pull F h1
    simp only [pull_preimage] at p0 p1
    rw [hE0] at p0
    rw [hE1] at p1
    refine twist_axis_of_antipodal (A := pullTri F (P.triangles 0))
      (B := pullTri F (neg (P.triangles 0))) ?_ ?_ p0 p1
    · intro k
      fin_cases k
      · exact ⟨0, by simp [pullTri, pullVertex_neg]⟩
      · exact ⟨2, by simp [pullTri, pullVertex_neg]⟩
      · exact ⟨1, by simp [pullTri, pullVertex_neg]⟩
    · intro j
      fin_cases j
      · exact ⟨0, by simp [pullTri, pullVertex_neg]⟩
      · exact ⟨2, by simp [pullTri, pullVertex_neg]⟩
      · exact ⟨1, by simp [pullTri, pullVertex_neg]⟩
  have hoct : ∀ k : Fin 8, ∃ b0 b1 b2 : Bool,
      HasVertices (E.triangles k)
        (preimage F (octV b0 b1 b2 0))
        (preimage F (octV b0 b1 b2 1))
        (preimage F (octV b0 b1 b2 2)) := by
    intro i
    obtain ⟨upper, b0, b1, hv⟩ := hall i
    cases upper
    · rcases haxis with hc | hs
      · have hs1 : s ^ 2 = 1 := by nlinarith [hcs, hc]
        rcases (sq_eq_one_iff).mp hs1 with hs' | hs'
        · have hpull := hasVertices_pull F hv
          have hv' : HasVertices (pullTri F (E.triangles i))
              (refVertex 0 1 false b0 b1 0) (refVertex 0 1 false b0 b1 1)
              (refVertex 0 1 false b0 b1 2) := by
            simpa [pullTri, pull_preimage, hc, hs'] using hpull
          obtain ⟨b0', b1', b2', hoct⟩ := ref_lower_oct_s1 hv'
          exact ⟨b0', b1', b2', hasVertices_of_pull F hoct⟩
        · have hpull := hasVertices_pull F hv
          have hv' : HasVertices (pullTri F (E.triangles i))
              (refVertex 0 (-1) false b0 b1 0) (refVertex 0 (-1) false b0 b1 1)
              (refVertex 0 (-1) false b0 b1 2) := by
            simpa [pullTri, pull_preimage, hc, hs'] using hpull
          obtain ⟨b0', b1', b2', hoct⟩ := ref_lower_oct_sm1 hv'
          exact ⟨b0', b1', b2', hasVertices_of_pull F hoct⟩
      · have hc1 : c ^ 2 = 1 := by nlinarith [hcs, hs]
        rcases (sq_eq_one_iff).mp hc1 with hc' | hc'
        · have hpull := hasVertices_pull F hv
          have hv' : HasVertices (pullTri F (E.triangles i))
              (refVertex 1 0 false b0 b1 0) (refVertex 1 0 false b0 b1 1)
              (refVertex 1 0 false b0 b1 2) := by
            simpa [pullTri, pull_preimage, hc', hs] using hpull
          obtain ⟨b0', b1', b2', hoct⟩ := ref_lower_oct_c1 hv'
          exact ⟨b0', b1', b2', hasVertices_of_pull F hoct⟩
        · have hpull := hasVertices_pull F hv
          have hv' : HasVertices (pullTri F (E.triangles i))
              (refVertex (-1) 0 false b0 b1 0) (refVertex (-1) 0 false b0 b1 1)
              (refVertex (-1) 0 false b0 b1 2) := by
            simpa [pullTri, pull_preimage, hc', hs] using hpull
          obtain ⟨b0', b1', b2', hoct⟩ := ref_lower_oct_cm1 hv'
          exact ⟨b0', b1', b2', hasVertices_of_pull F hoct⟩
    · have hpull := hasVertices_pull F hv
      have hv' : HasVertices (pullTri F (E.triangles i))
          (refVertex c s true b0 b1 0) (refVertex c s true b0 b1 1)
          (refVertex c s true b0 b1 2) := by
        simpa [pullTri, pull_preimage] using hpull
      exact ⟨b0, b1, true, hasVertices_of_pull F (ref_upper_oct hv')⟩
  refine ⟨F, fun i => ?_⟩
  fin_cases i
  · exact hoct 0
  · exact hoct 2
  · exact hoct 4
  · exact hoct 6

end RP2

end SphereTriangles
