/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Classification of an optimal eight-triangle packing as a twisted octahedron.
-/
module

public import SphereTriangles.N8Done
public meta import SphereTriangles.N8Done


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

/-- Upper coordinate octants, or lower coordinate octants rotated about `e₂`. -/
def refVertex (c s : ℝ) (upper : Bool) (b0 b1 : Bool) : Fin 3 → Vec3 :=
  if upper then octV b0 b1 true
  else fun k =>
    let v := octV b0 b1 false k
    ![c * v fin3_0 - s * v fin3_1,
      s * v fin3_0 + c * v fin3_1,
      v fin3_2]

/-- No vertex of the packing lies in an open edge of any triangle. -/
def CornerToCorner (P : EightTrianglePacking 0) : Prop :=
  ∀ i j : Fin 8, ∀ k : Fin 3, ¬ OnOpenEdge (P.triangles j) ((P.triangles i).v k)

lemma dot_nonneg_same_closed {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {x y : Vec3} (hx : x ∈ closedCone T) (hy : y ∈ closedCone T) : 0 ≤ dot x y := by
  rw [mem_closedCone_iff hT] at hx hy
  have hrec := coords_recompose hT x
  have hdot : dot x y =
      dot (T.v 0) x * dot (T.v 0) y + dot (T.v 1) x * dot (T.v 1) y +
        dot (T.v 2) x * dot (T.v 2) y := by
    conv_lhs => rw [hrec]
    simp only [dot]
    ring
  nlinarith [hx 0, hx 1, hx 2, hy 0, hy 1, hy 2, hdot]

/-- If `v₂ = -e₂`, the ordered legs are `(c,s,0)` and `(s,-c,0)`. -/
lemma legs_form {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h2 : T.v 2 = negBasis 2) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ T.v 0 = ![c, s, 0] ∧ T.v 1 = ![s, -c, 0] := by
  obtain ⟨hz0raw, hz1raw⟩ := legs_equatorial hT h2
  have h0i : ((2 : Fin 3) + 1) = 0 := by decide
  have h1i : ((2 : Fin 3) + 2) = 1 := by decide
  have hz0 : (T.v 0) 2 = 0 := by simpa [h0i] using hz0raw
  have hz1 : (T.v 1) 2 = 0 := by simpa [h1i] using hz1raw
  set c : ℝ := (T.v 0) 0
  set s : ℝ := (T.v 0) 1
  have hv0 : T.v 0 = ![c, s, 0] := by
    ext i
    fin_cases i <;> simp [c, s, hz0, Matrix.vecHead, Matrix.vecTail]
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    have h := T.unit_vertices 0
    rw [hv0] at h
    simp [dot, Matrix.vecHead, Matrix.vecTail] at h
    linarith
  have horth : c * (T.v 1) 0 + s * (T.v 1) 1 = 0 := by
    have h := orth_off hT (by decide : (0 : Fin 3) ≠ 1)
    have h' : (T.v 0) 0 * (T.v 1) 0 + (T.v 0) 1 * (T.v 1) 1 + (T.v 0) 2 * (T.v 1) 2 = 0 := by
      simpa [dot] using h
    rw [hz0, hz1] at h'
    simp [c, s] at h'
    linarith
  have hcross := cross_octant_01 hT
  have hxy := cross_xy (T.v 0) (T.v 1) hz0 hz1
  have hdet : c * (T.v 1) 1 - s * (T.v 1) 0 = -1 := by
    have hvz := congr_fun hcross 2
    have hcz := congr_fun hxy 2
    rw [hvz] at hcz
    have hneg : (T.v 2) 2 = -1 := by simp [h2, negBasis, basisVec]
    rw [hneg] at hcz
    have hcz' :
        (T.v 0) 0 * (T.v 1) 1 - (T.v 0) 1 * (T.v 1) 0 = -1 := by
      simpa [Matrix.vecHead, Matrix.vecTail] using hcz.symm
    simpa [c, s] using hcz'
  set x : ℝ := (T.v 1) 0
  set y : ℝ := (T.v 1) 1
  have horthx : c * x + s * y = 0 := by simpa [x, y] using horth
  have hdetx : c * y - s * x = -1 := by simpa [x, y] using hdet
  have hx : x = s := by
    have hpoly : (c ^ 2 + s ^ 2) * x = c * (c * x + s * y) - s * (c * y - s * x) := by ring
    rw [hunit, horthx, hdetx] at hpoly
    simpa using hpoly
  have hy : y = -c := by
    have hpoly : (c ^ 2 + s ^ 2) * y = s * (c * x + s * y) + c * (c * y - s * x) := by ring
    rw [hunit, horthx, hdetx] at hpoly
    simpa using hpoly
  refine ⟨c, s, hunit, hv0, ?_⟩
  ext i
  fin_cases i
  · simpa [x, Matrix.vecHead, Matrix.vecTail] using hx
  · simpa [y, Matrix.vecHead, Matrix.vecTail] using hy
  · simpa [hz1, Matrix.vecHead, Matrix.vecTail] using hz1

/-- Cycle until `-e₂` sits in slot 2, and read off the orthonormal legs. -/
lemma ordered_negE2 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hk : ∃ k, T.v k = negBasis 2) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      HasVertices T ![c, s, 0] ![s, -c, 0] (negBasis 2) ∧
      (∃ U : SphericalTriangle, U.IsEquilateralWithEdgeCos 0 ∧ U.v 0 = ![c, s, 0] ∧
        U.v 1 = ![s, -c, 0] ∧ U.v 2 = negBasis 2) := by
  obtain ⟨k, hk⟩ := hk
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · -- k = 0: one cycle, new v2 = old v0
    have ek : (⟨0, hkv⟩ : Fin 3) = 0 := Fin.ext (by simp)
    rw [ek] at hk
    let U := cycleTri T
    have hU := cycleTri_equilateral hT
    have h2 : U.v 2 = negBasis 2 := by simpa [U, cycleTri] using hk
    obtain ⟨c, s, hcs, h0, h1⟩ := legs_form hU h2
    refine ⟨c, s, hcs, ?_, ⟨U, hU, h0, h1, h2⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      rcases j with ⟨jv, hjv⟩
      interval_cases jv
      · have ej : (⟨0, hjv⟩ : Fin 3) = 0 := Fin.ext (by simp)
        rw [ej]
        -- U.v 2 = T.v 0, U.v 0 = T.v 1, U.v 1 = T.v 2
        have hT0 : T.v 0 = negBasis 2 := hk
        exact Or.inr (Or.inr hT0)
      · have ej : (⟨1, hjv⟩ : Fin 3) = 1 := Fin.ext (by simp)
        rw [ej]
        have : T.v 1 = ![c, s, 0] := by simpa [U, cycleTri] using h0
        exact Or.inl this
      · have ej : (⟨2, hjv⟩ : Fin 3) = 2 := Fin.ext (by simp)
        rw [ej]
        have : T.v 2 = ![s, -c, 0] := by simpa [U, cycleTri] using h1
        exact Or.inr (Or.inl this)
    · exact ⟨1, by simpa [U, cycleTri] using h0⟩
    · exact ⟨2, by simpa [U, cycleTri] using h1⟩
    · exact ⟨0, hk⟩
  · -- k = 1: two cycles, new v2 = old v1
    have ek : (⟨1, hkv⟩ : Fin 3) = 1 := Fin.ext (by simp)
    rw [ek] at hk
    let U := cycleTri (cycleTri T)
    have hU := cycleTri_equilateral (cycleTri_equilateral hT)
    have h2 : U.v 2 = negBasis 2 := by simpa [U, cycleTri] using hk
    obtain ⟨c, s, hcs, h0, h1⟩ := legs_form hU h2
    refine ⟨c, s, hcs, ?_, ⟨U, hU, h0, h1, h2⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      rcases j with ⟨jv, hjv⟩
      interval_cases jv
      · have ej : (⟨0, hjv⟩ : Fin 3) = 0 := Fin.ext (by simp)
        rw [ej]
        have : T.v 0 = ![s, -c, 0] := by simpa [U, cycleTri] using h1
        exact Or.inr (Or.inl this)
      · have ej : (⟨1, hjv⟩ : Fin 3) = 1 := Fin.ext (by simp)
        rw [ej]
        exact Or.inr (Or.inr hk)
      · have ej : (⟨2, hjv⟩ : Fin 3) = 2 := Fin.ext (by simp)
        rw [ej]
        have : T.v 2 = ![c, s, 0] := by simpa [U, cycleTri] using h0
        exact Or.inl this
    · exact ⟨2, by simpa [U, cycleTri] using h0⟩
    · exact ⟨0, by simpa [U, cycleTri] using h1⟩
    · exact ⟨1, hk⟩
  · -- k = 2
    have ek : (⟨2, hkv⟩ : Fin 3) = 2 := Fin.ext (by simp)
    rw [ek] at hk
    obtain ⟨c, s, hcs, h0, h1⟩ := legs_form hT hk
    refine ⟨c, s, hcs, ?_, ⟨T, hT, h0, h1, hk⟩⟩
    refine ⟨?_, ⟨0, h0⟩, ⟨1, h1⟩, ⟨2, hk⟩⟩
    intro j
    rcases j with ⟨jv, hjv⟩
    interval_cases jv
    · have ej : (⟨0, hjv⟩ : Fin 3) = 0 := Fin.ext (by simp)
      rw [ej, h0]; exact Or.inl rfl
    · have ej : (⟨1, hjv⟩ : Fin 3) = 1 := Fin.ext (by simp)
      rw [ej, h1]; exact Or.inr (Or.inl rfl)
    · have ej : (⟨2, hjv⟩ : Fin 3) = 2 := Fin.ext (by simp)
      rw [ej, hk]; exact Or.inr (Or.inr rfl)

def legFrame (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : ONBFrame where
  q0 := ![c, s, 0]
  q1 := ![s, -c, 0]
  q2 := negBasis 2
  h00 := by simp [dot, Matrix.vecHead, Matrix.vecTail]; linarith
  h11 := by simp [dot, Matrix.vecHead, Matrix.vecTail]; linarith
  h22 := by simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  h01 := by simp [dot, Matrix.vecHead, Matrix.vecTail]; ring
  h02 := by simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  h12 := by simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  hdet := by
    simp [negBasis, basisVec, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]
    ring_nf
    linarith

lemma hasVertices_pull_frame (F : ONBFrame) {T : SphericalTriangle}
    (h : HasVertices T F.q0 F.q1 F.q2) :
    HasVertices (pullTri F T) (basisVec 0) (basisVec 1) (basisVec 2) := by
  have hpull := hasVertices_pull F h
  have hb := pull_basis F
  rw [hb.1, hb.2.1, hb.2.2] at hpull
  exact hpull

lemma hasVertices_std_of_octant {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) :
    HasVertices (pullTri (ONBFrame.ofOctant hT) T) (basisVec 0) (basisVec 1) (basisVec 2) := by
  refine ⟨?_, ⟨0, pull_octant_vertex hT 0⟩, ⟨1, pull_octant_vertex hT 1⟩,
    ⟨2, pull_octant_vertex hT 2⟩⟩
  intro k
  fin_cases k
  · exact Or.inl (pull_octant_vertex hT 0)
  · exact Or.inr (Or.inl (pull_octant_vertex hT 1))
  · exact Or.inr (Or.inr (pull_octant_vertex hT 2))

lemma south_of_four (P : EightTrianglePacking 0) (i0 i1 i2 i3 : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) :
    ∃ j c s, j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3 ∧ c ^ 2 + s ^ 2 = 1 ∧
      HasVertices (P.triangles j) ![c, s, 0] ![s, -c, 0] (negBasis 2) := by
  obtain ⟨j, hj0, hj1, hj2, hj3, a, b, hab, ha, hb⟩ :=
    exists_double_equatorial P i0 i1 i2 i3 h0 h1 h2 h3
  have hz := lower_vertex_z P i0 i1 i2 i3 j h0 h1 h2 h3 hj0 hj1 hj2 hj3
  obtain ⟨k, hk⟩ := any_pair_negE2 (P.equilateral j) hz hab ha hb
  obtain ⟨c, s, hcs, hv, _⟩ := ordered_negE2 (P.equilateral j) ⟨k, hk⟩
  exact ⟨j, c, s, hj0, hj1, hj2, hj3, hcs, hv⟩

/-- A triangle with vertex `-e₂` has its closed cone in `z ≤ 0`. -/
lemma closed_negE2_z {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (he : ∃ k, T.v k = negBasis 2) {x : Vec3} (hx : x ∈ closedCone T) : x 2 ≤ 0 := by
  obtain ⟨k, hk⟩ := he
  rw [mem_closedCone_iff hT] at hx
  have h := hx k
  rw [hk, dot_negBasis] at h
  linarith

lemma pullVertex_e2_neg (F : ONBFrame) (hF : F.q2 = negBasis 2) :
    pullVertex F (basisVec 2) = negBasis 2 := by
  have h02 : dot F.q0 (negBasis 2) = 0 := by simpa [hF] using F.h02
  have h12 : dot F.q1 (negBasis 2) = 0 := by simpa [hF] using F.h12
  have h0 : dot F.q0 (basisVec 2) = 0 := by
    have h := h02
    rw [dot_comm, dot_negBasis] at h
    have hb : dot (basisVec 2) F.q0 = F.q0 2 := basis_coord 2 F.q0
    have hdot : dot F.q0 (basisVec 2) = F.q0 2 := by rw [dot_comm]; exact hb
    linarith
  have h1 : dot F.q1 (basisVec 2) = 0 := by
    have h := h12
    rw [dot_comm, dot_negBasis] at h
    have hb : dot (basisVec 2) F.q1 = F.q1 2 := basis_coord 2 F.q1
    have hdot : dot F.q1 (basisVec 2) = F.q1 2 := by rw [dot_comm]; exact hb
    linarith
  have h2 : dot (negBasis 2) (basisVec 2) = -1 := by simp [dot_negBasis, basisVec]
  have n0 : (negBasis 2) 0 = 0 := by simp [negBasis, basisVec]
  have n1 : (negBasis 2) 1 = 0 := by simp [negBasis, basisVec]
  have n2 : (negBasis 2) 2 = -1 := by simp [negBasis, basisVec]
  ext i
  fin_cases i
  · simpa [pullVertex, n0, Matrix.vecHead, Matrix.vecTail] using h0
  · simpa [pullVertex, n1, Matrix.vecHead, Matrix.vecTail] using h1
  · simpa [pullVertex, hF, n2, Matrix.vecHead, Matrix.vecTail] using h2

lemma edge_x_nonpos {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hk : ∃ k, T.v k = negBasis 0) {x : Vec3} (hx : x ∈ closedCone T) : x 0 ≤ 0 := by
  obtain ⟨k, hk⟩ := hk
  rw [mem_closedCone_iff hT] at hx
  have h := hx k
  rw [hk, dot_negBasis] at h
  linarith

lemma dot_neg_self : dot (negBasis 0) (negBasis 0) = 1 := by
  simp [negBasis, basisVec, dot]

lemma dot_negE0_e2 : dot (negBasis 0) (basisVec 2) = 0 := by
  simp [dot_negBasis, basisVec]

/-- Endpoints of an open edge through `e₂` whose opposite vertex is `-e₀`. -/
lemma edge_legs_negE0 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hedge : OnOpenEdge T (basisVec 2)) (hk : ∃ k, T.v k = negBasis 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
      ((∃ i, T.v i = ![0, β, α]) ∧ (∃ j, T.v j = ![0, -α, β]) ∨
        (∃ i, T.v i = ![0, -β, α]) ∧ (∃ j, T.v j = ![0, α, β])) := by
  obtain ⟨a, b, hab, α, β, hα, hβ, hsq, hcomb⟩ := hedge
  obtain ⟨k, hk⟩ := hk
  have hrepr : basisVec 2 = fun t => α * (T.v a) t + β * (T.v b) t := funext hcomb
  have hka : k ≠ a := by
    intro hka
    have hd := dot_comb2 (negBasis 0) (T.v a) (T.v b) α β
    rw [← hrepr] at hd
    have hva : T.v a = negBasis 0 := by simpa [hka] using hk
    have horth : dot (negBasis 0) (T.v b) = 0 := by
      have hne : k ≠ b := by simpa [hka] using hab
      have ho := orth_off hT hne
      simpa [hva, hka] using ho
    rw [hva, horth, dot_neg_self, dot_negE0_e2] at hd
    linarith
  have hkb : k ≠ b := by
    intro hkb
    have hd := dot_comb2 (negBasis 0) (T.v a) (T.v b) α β
    rw [← hrepr] at hd
    have hvb : T.v b = negBasis 0 := by simpa [hkb] using hk
    have horth : dot (negBasis 0) (T.v a) = 0 := by
      have hne : k ≠ a := by simpa [hkb] using hab.symm
      have ho := orth_off hT hne
      simpa [hvb, hkb] using ho
    rw [hvb, horth, dot_neg_self, dot_negE0_e2] at hd
    linarith
  have hax : (T.v a) 0 = 0 := by
    have ho := orth_off hT hka
    rw [hk, dot_negBasis] at ho
    linarith
  have hbx : (T.v b) 0 = 0 := by
    have ho := orth_off hT hkb
    rw [hk, dot_negBasis] at ho
    linarith
  have haz : (T.v a) 2 = α := by
    have hd := dot_comb2 (T.v a) (T.v a) (T.v b) α β
    rw [← hrepr] at hd
    have horth := orth_off hT hab
    rw [T.unit_vertices a, horth] at hd
    have hb := basis_coord 2 (T.v a)
    rw [dot_comm] at hb
    linarith
  have hbz : (T.v b) 2 = β := by
    have hd := dot_comb2 (T.v b) (T.v a) (T.v b) α β
    rw [← hrepr] at hd
    have horth : dot (T.v b) (T.v a) = 0 := by rw [dot_comm]; exact orth_off hT hab
    rw [horth, T.unit_vertices b] at hd
    have hb := basis_coord 2 (T.v b)
    rw [dot_comm] at hb
    linarith
  have hay : α * (T.v a) 1 + β * (T.v b) 1 = 0 := by
    have hy := congr_fun hrepr 1
    simp [basisVec] at hy
    linarith
  have ha_sq : (T.v a) 1 * (T.v a) 1 = β * β := by
    have hu := T.unit_vertices a
    have hdot : (T.v a) 0 * (T.v a) 0 + (T.v a) 1 * (T.v a) 1 + (T.v a) 2 * (T.v a) 2 = 1 := by
      simpa [dot] using hu
    nlinarith [hax, haz, hsq, hdot]
  have hsign : (T.v a) 1 = β ∨ (T.v a) 1 = -β := by
    have hfac : (T.v a) 1 * (T.v a) 1 - β * β =
        ((T.v a) 1 - β) * ((T.v a) 1 + β) := by ring
    have hzero : (T.v a) 1 * (T.v a) 1 - β * β = 0 := by linarith
    rw [hfac] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · left; linarith
    · right; linarith
  rcases hsign with hp | hm
  · have hby : (T.v b) 1 = -α := by nlinarith [hβ, hay, hp]
    refine ⟨α, β, hα, hβ, hsq, Or.inl ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩⟩
    · ext i; fin_cases i <;> simp [hax, hp, haz, Matrix.vecHead, Matrix.vecTail]
    · ext i; fin_cases i <;> simp [hbx, hby, hbz, Matrix.vecHead, Matrix.vecTail]
  · have hby : (T.v b) 1 = α := by nlinarith [hβ, hay, hm]
    refine ⟨α, β, hα, hβ, hsq, Or.inr ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩⟩
    · ext i; fin_cases i <;> simp [hax, hm, haz, Matrix.vecHead, Matrix.vecTail]
    · ext i; fin_cases i <;> simp [hbx, hby, hbz, Matrix.vecHead, Matrix.vecTail]

def gapW (α β : ℝ) : Vec3 := ![-1, α + β, α * β]

def gapSW (α β : ℝ) : Vec3 := ![-1, -(α + β), α * β]

def gapSE : Vec3 := ![1, -((1 : ℝ) / 4), (1 : ℝ) / 4]

lemma gapW_z {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < (gapW α β) 2 := by
  simp [gapW, Matrix.vecHead, Matrix.vecTail]
  nlinarith

lemma gapSW_z {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < (gapSW α β) 2 := by
  simp [gapSW, Matrix.vecHead, Matrix.vecTail]
  nlinarith

lemma gapSE_z : 0 < gapSE 2 := by
  simp [gapSE, Matrix.vecHead, Matrix.vecTail]

lemma gap_dots {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsq : α ^ 2 + β ^ 2 = 1) :
    dot (gapW α β) (gapSW α β) < 0 ∧ dot (gapW α β) gapSE < 0 ∧
      dot (gapSW α β) gapSE < 0 := by
  have hab : α * β ≤ 1 / 2 := by nlinarith [sq_nonneg (α - β), hsq]
  have ha1 : α ≤ 1 := by nlinarith [hsq, sq_nonneg β, hα]
  have hb1 : β ≤ 1 := by nlinarith [hsq, sq_nonneg α, hβ]
  refine ⟨?_, ?_, ?_⟩
  · have hdot : dot (gapW α β) (gapSW α β) =
        (α ^ 2 + β ^ 2) - (α + β) * (α + β) + (α * β) * (α * β) := by
      simp [gapW, gapSW, dot, Matrix.vecHead, Matrix.vecTail]
      linarith [hsq]
    have hcalc : (α ^ 2 + β ^ 2) - (α + β) * (α + β) + (α * β) * (α * β) =
        α * β * (α * β - 2) := by ring
    nlinarith [hα, hβ, hab, hdot, hcalc]
  · have hdot : dot (gapW α β) gapSE =
        -1 + (α * β - α - β) / 4 := by
      simp [gapW, gapSE, dot, Matrix.vecHead, Matrix.vecTail]; ring
    nlinarith [hab, hα, hβ, hdot]
  · have hdot : dot (gapSW α β) gapSE =
        -1 + (α + β + α * β) / 4 := by
      simp [gapSW, gapSE, dot, Matrix.vecHead, Matrix.vecTail]; ring
    nlinarith [ha1, hb1, hdot]

lemma gapW_not_cone {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsq : α ^ 2 + β ^ 2 = 1)
    (hlegs : (∃ i, T.v i = ![0, β, α]) ∧ (∃ j, T.v j = ![0, -α, β]) ∨
      (∃ i, T.v i = ![0, -β, α]) ∧ (∃ j, T.v j = ![0, α, β])) :
    gapW α β ∉ closedCone T := by
  intro hx
  rw [mem_closedCone_iff hT] at hx
  rcases hlegs with ⟨_, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, _⟩
  · have h := hx j
    rw [hj] at h
    simp [gapW, dot, Matrix.vecHead, Matrix.vecTail] at h
    have hdiv : α + β ≤ β * β := by
      have hmul : α * (α + β) ≤ α * (β * β) := by linarith
      exact le_of_mul_le_mul_left hmul hα
    have hb1 : β ≤ 1 := by nlinarith [hsq, sq_nonneg α, hβ]
    nlinarith [hα, hb1, hdiv]
  · have h := hx i
    rw [hi] at h
    simp [gapW, dot, Matrix.vecHead, Matrix.vecTail] at h
    have hdiv : β + α ≤ α * α := by
      have hmul : β * (β + α) ≤ β * (α * α) := by linarith
      exact le_of_mul_le_mul_left hmul hβ
    have ha1 : α ≤ 1 := by nlinarith [hsq, sq_nonneg β, hα]
    nlinarith [hβ, ha1, hdiv]

lemma gapSW_not_cone {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsq : α ^ 2 + β ^ 2 = 1)
    (hlegs : (∃ i, T.v i = ![0, β, α]) ∧ (∃ j, T.v j = ![0, -α, β]) ∨
      (∃ i, T.v i = ![0, -β, α]) ∧ (∃ j, T.v j = ![0, α, β])) :
    gapSW α β ∉ closedCone T := by
  intro hx
  rw [mem_closedCone_iff hT] at hx
  rcases hlegs with ⟨⟨i, hi⟩, _⟩ | ⟨_, ⟨j, hj⟩⟩
  · have h := hx i
    rw [hi] at h
    simp [gapSW, dot, Matrix.vecHead, Matrix.vecTail] at h
    have hnonneg : 0 ≤ α * α - α - β := by
      have hmul : 0 ≤ (α * α - α - β) * β := by
        have h0 : 0 ≤ β * (α * α - α - β) := by linarith
        linarith
      exact nonneg_of_mul_nonneg_left hmul hβ
    have ha1 : α ≤ 1 := by nlinarith [hsq, sq_nonneg β, hα]
    nlinarith [hβ, ha1, hnonneg]
  · have h := hx j
    rw [hj] at h
    simp [gapSW, dot, Matrix.vecHead, Matrix.vecTail] at h
    have hnonneg : 0 ≤ β * β - β - α := by
      have hmul : 0 ≤ (β * β - β - α) * α := by
        have h0 : 0 ≤ α * (β * β - β - α) := by linarith
        linarith
      exact nonneg_of_mul_nonneg_left hmul hα
    have hb1 : β ≤ 1 := by nlinarith [hsq, sq_nonneg α, hβ]
    nlinarith [hα, hb1, hnonneg]

lemma std_miss_x {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h : HasVertices T (basisVec 0) (basisVec 1) (basisVec 2))
    {x : Vec3} (hx : x 0 < 0) : x ∉ closedCone T := by
  intro hxc
  have hmem := (hasVertices_closedCone_std hT h x).1 hxc
  linarith

lemma std_miss_y {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h : HasVertices T (basisVec 0) (basisVec 1) (basisVec 2))
    {x : Vec3} (hy : x 1 < 0) : x ∉ closedCone T := by
  intro hxc
  have hmem := (hasVertices_closedCone_std hT h x).1 hxc
  linarith

lemma card_compl6 {a b c d e f : Fin 8}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    (Finset.univ.filter (fun i : Fin 8 =>
      i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e ∧ i ≠ f)).card = 2 := by
  have hS : ({a, b, c, d, e, f} : Finset (Fin 8)).card = 6 := by
    have ha : a ∉ ({b, c, d, e, f} : Finset _) := by
      simp [hab, hac, had, hae, haf]
    have hb : b ∉ ({c, d, e, f} : Finset _) := by
      simp [hbc, hbd, hbe, hbf]
    have hc : c ∉ ({d, e, f} : Finset _) := by simp [hcd, hce, hcf]
    have hd : d ∉ ({e, f} : Finset _) := by simp [hde, hdf]
    have he : e ∉ ({f} : Finset _) := by simp [hef]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_insert_of_notMem hd,
      Finset.card_insert_of_notMem he, Finset.card_singleton]
  have hfil : Finset.univ.filter (fun i : Fin 8 =>
        i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e ∧ i ≠ f) =
      Finset.univ \ ({a, b, c, d, e, f} : Finset (Fin 8)) := by
    ext i
    simp [Finset.mem_sdiff]
  have hdiff : ((Finset.univ : Finset (Fin 8)) \ ({a, b, c, d, e, f} : Finset (Fin 8))).card =
      (Finset.univ : Finset (Fin 8)).card - ({a, b, c, d, e, f} : Finset (Fin 8)).card := by
    simpa [Finset.inter_univ] using
      Finset.card_sdiff (t := (Finset.univ : Finset (Fin 8)))
        (s := ({a, b, c, d, e, f} : Finset (Fin 8)))
  rw [hfil, hdiff, hS]
  simp

lemma e2_mem_edge0 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hedge : OnOpenEdge T (basisVec 2)) (hapex : ∃ k, T.v k = negBasis 0) :
    basisVec 2 ∈ closedCone T := by
  obtain ⟨α, β, hα, hβ, _, hlegs⟩ := edge_legs_negE0 hT hedge hapex
  obtain ⟨k, hk⟩ := hapex
  rw [mem_closedCone_iff hT]
  intro r
  rcases hlegs with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · have hij : i ≠ j := by
      intro h
      have hcoord := congr_fun (hi.symm.trans (by simpa [h] using hj)) 1
      simp [Matrix.vecHead, Matrix.vecTail] at hcoord
      linarith
    have hik : i ≠ k := by
      intro h
      have hcoord := congr_fun (hi.symm.trans (by simpa [h] using hk)) 0
      simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hcoord
    have hjk : j ≠ k := by
      intro h
      have hcoord := congr_fun (hj.symm.trans (by simpa [h] using hk)) 0
      simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hcoord
    obtain ⟨k0, _, _, hall⟩ := third_of_ne i j hij
    have hk0 : k = k0 := by
      rcases hall k with hki | hkj | hk0'
      · exact absurd hki.symm hik
      · exact absurd hkj.symm hjk
      · exact hk0'
    rcases hall r with hr | hr | hr
    · have hd : dot (T.v r) (basisVec 2) = α := by
        rw [hr, hi, dot_comm, basis_coord]
        simp [Matrix.vecHead, Matrix.vecTail]
      linarith
    · have hd : dot (T.v r) (basisVec 2) = β := by
        rw [hr, hj, dot_comm, basis_coord]
        simp [Matrix.vecHead, Matrix.vecTail]
      linarith
    · have hr' : r = k := by rw [hr, hk0]
      rw [hr', hk, dot_negBasis]
      simp [basisVec]
  · have hij : i ≠ j := by
      intro h
      have hcoord := congr_fun (hi.symm.trans (by simpa [h] using hj)) 1
      simp [Matrix.vecHead, Matrix.vecTail] at hcoord
      linarith
    have hik : i ≠ k := by
      intro h
      have hcoord := congr_fun (hi.symm.trans (by simpa [h] using hk)) 0
      simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hcoord
    have hjk : j ≠ k := by
      intro h
      have hcoord := congr_fun (hj.symm.trans (by simpa [h] using hk)) 0
      simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hcoord
    obtain ⟨k0, _, _, hall⟩ := third_of_ne i j hij
    have hk0 : k = k0 := by
      rcases hall k with hki | hkj | hk0'
      · exact absurd hki.symm hik
      · exact absurd hkj.symm hjk
      · exact hk0'
    rcases hall r with hr | hr | hr
    · have hd : dot (T.v r) (basisVec 2) = α := by
        rw [hr, hi, dot_comm, basis_coord]
        simp [Matrix.vecHead, Matrix.vecTail]
      linarith
    · have hd : dot (T.v r) (basisVec 2) = β := by
        rw [hr, hj, dot_comm, basis_coord]
        simp [Matrix.vecHead, Matrix.vecTail]
      linarith
    · have hr' : r = k := by rw [hr, hk0]
      rw [hr', hk, dot_negBasis]
      simp [basisVec]

lemma no_edge_apex0 (P : EightTrianglePacking 0) (a b c d j iE : Fin 8)
    (ha : ∃ k, (P.triangles a).v k = negBasis 2)
    (hb : ∃ k, (P.triangles b).v k = negBasis 2)
    (hc : ∃ k, (P.triangles c).v k = negBasis 2)
    (hd : ∃ k, (P.triangles d).v k = negBasis 2)
    (hstd : HasVertices (P.triangles j) (basisVec 0) (basisVec 1) (basisVec 2))
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) (hjd : j ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hedge : OnOpenEdge (P.triangles iE) (basisVec 2))
    (hapex : ∃ k, (P.triangles iE).v k = negBasis 0) : False := by
  obtain ⟨α, β, hα, hβ, hsq, hlegs⟩ :=
    edge_legs_negE0 (P.equilateral iE) hedge hapex
  have hEj : iE ≠ j := by
    intro h
    have hE : OnOpenEdge (P.triangles j) (basisVec 2) := by simpa [h] using hedge
    obtain ⟨k, hk⟩ := hstd.2.2.2
    exact not_openEdge_of_vertex (P.equilateral j) k (by simpa [hk] using hE)
  have memE2 : basisVec 2 ∈ closedCone (P.triangles iE) := e2_mem_edge0 (P.equilateral iE) hedge hapex
  have hEa : iE ≠ a := by
    intro h
    have hz := closed_negE2_z (P.equilateral a) ha (by simpa [h] using memE2)
    simp [basisVec] at hz
    linarith
  have hEb : iE ≠ b := by
    intro h
    have hz := closed_negE2_z (P.equilateral b) hb (by simpa [h] using memE2)
    simp [basisVec] at hz
    linarith
  have hEc : iE ≠ c := by
    intro h
    have hz := closed_negE2_z (P.equilateral c) hc (by simpa [h] using memE2)
    simp [basisVec] at hz
    linarith
  have hEd : iE ≠ d := by
    intro h
    have hz := closed_negE2_z (P.equilateral d) hd (by simpa [h] using memE2)
    simp [basisVec] at hz
    linarith
  obtain ⟨iW, hiW⟩ := closedCone_cover P (gapW α β)
  obtain ⟨iS, hiS⟩ := closedCone_cover P (gapSW α β)
  obtain ⟨iE2, hiE2⟩ := closedCone_cover P gapSE
  have hout (i : Fin 8) {x : Vec3} (hx : x ∈ closedCone (P.triangles i))
      (hx1 : x 1 < 0 ∨ x 0 < 0) (hz : 0 < x 2)
      (hnotE : x ∉ closedCone (P.triangles iE)) : 
      i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ j ∧ i ≠ iE := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact lt_irrefl _ (lt_of_lt_of_le hz
        (closed_negE2_z (P.equilateral a) ha (by simpa [h] using hx)))
    · intro h; exact lt_irrefl _ (lt_of_lt_of_le hz
        (closed_negE2_z (P.equilateral b) hb (by simpa [h] using hx)))
    · intro h; exact lt_irrefl _ (lt_of_lt_of_le hz
        (closed_negE2_z (P.equilateral c) hc (by simpa [h] using hx)))
    · intro h; exact lt_irrefl _ (lt_of_lt_of_le hz
        (closed_negE2_z (P.equilateral d) hd (by simpa [h] using hx)))
    · intro h
      rcases hx1 with hy | hxneg
      · exact std_miss_y (P.equilateral j) hstd hy (by simpa [h] using hx)
      · exact std_miss_x (P.equilateral j) hstd hxneg (by simpa [h] using hx)
    · intro h; exact hnotE (by simpa [h] using hx)
  have hWout := hout iW hiW
      (Or.inr (by simp [gapW, Matrix.vecHead, Matrix.vecTail])) (gapW_z hα hβ)
      (gapW_not_cone (P.equilateral iE) hα hβ hsq hlegs)
  have hSout := hout iS hiS
      (Or.inr (by simp [gapSW, Matrix.vecHead, Matrix.vecTail])) (gapSW_z hα hβ)
      (gapSW_not_cone (P.equilateral iE) hα hβ hsq hlegs)
  have hEout := hout iE2 hiE2
      (Or.inl (by simp [gapSE, Matrix.vecHead, Matrix.vecTail])) gapSE_z
      (by
        intro hxe
        have hx0 := edge_x_nonpos (P.equilateral iE) hapex hxe
        simp [gapSE, Matrix.vecHead, Matrix.vecTail] at hx0
        norm_num at hx0)
  have hdots := gap_dots hα hβ hsq
  have hWS : iW ≠ iS := by
    intro h
    have hdot := dot_nonneg_same_closed (P.equilateral iW) hiW (by simpa [h] using hiS)
    linarith [hdots.1]
  have hWE : iW ≠ iE2 := by
    intro h
    have hdot := dot_nonneg_same_closed (P.equilateral iW) hiW (by simpa [h] using hiE2)
    linarith [hdots.2.1]
  have hSE : iS ≠ iE2 := by
    intro h
    have hdot := dot_nonneg_same_closed (P.equilateral iS) hiS (by simpa [h] using hiE2)
    linarith [hdots.2.2]
  have hcard := card_compl6 hab hac had hja.symm hEa.symm
      hbc hbd hjb.symm hEb.symm
      hcd hjc.symm hEc.symm
      hjd.symm hEd.symm hEj.symm
  have hWmem : iW ∈ Finset.univ.filter (fun i : Fin 8 =>
      i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ j ∧ i ≠ iE) := by
    simp [hWout.1, hWout.2.1, hWout.2.2.1, hWout.2.2.2.1, hWout.2.2.2.2.1, hWout.2.2.2.2.2]
  have hSmem : iS ∈ Finset.univ.filter (fun i : Fin 8 =>
      i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ j ∧ i ≠ iE) := by
    simp [hSout.1, hSout.2.1, hSout.2.2.1, hSout.2.2.2.1, hSout.2.2.2.2.1, hSout.2.2.2.2.2]
  have hEmem : iE2 ∈ Finset.univ.filter (fun i : Fin 8 =>
      i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ j ∧ i ≠ iE) := by
    simp [hEout.1, hEout.2.1, hEout.2.2.1, hEout.2.2.2.1, hEout.2.2.2.2.1, hEout.2.2.2.2.2]
  have hthree : ({iW, iS, iE2} : Finset (Fin 8)).card = 3 := by
    have h1 : iW ∉ ({iS, iE2} : Finset _) := by simp [hWS, hWE]
    have h2 : iS ∉ ({iE2} : Finset _) := by simp [hSE]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hsub : ({iW, iS, iE2} : Finset (Fin 8)) ⊆
      Finset.univ.filter (fun i : Fin 8 =>
        i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ j ∧ i ≠ iE) := by
    intro i hi
    simp [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi | hi
    · simpa [hi] using hWmem
    · simpa [hi] using hSmem
    · simpa [hi] using hEmem
  have hle := Finset.card_le_card hsub
  rw [hthree, hcard] at hle
  linarith

lemma onOpenEdge_pull (F : ONBFrame) {T : SphericalTriangle} {x : Vec3}
    (h : OnOpenEdge T x) : OnOpenEdge (pullTri F T) (pullVertex F x) := by
  obtain ⟨i, j, hij, α, β, hα, hβ, hsq, hcomb⟩ := h
  refine ⟨i, j, hij, α, β, hα, hβ, hsq, ?_⟩
  intro t
  have hx : x = fun s => α * (T.v i) s + β * (T.v j) s := funext hcomb
  have hdot := dot_comb2 (match t with | 0 => F.q0 | 1 => F.q1 | 2 => F.q2) (T.v i) (T.v j) α β
  fin_cases t <;> simp [pullTri, pullVertex, hx, dot_comb2, Matrix.vecHead, Matrix.vecTail]

lemma pull_keeps_negE2 {T : SphericalTriangle} (he : ∃ k, T.v k = negBasis 2) :
    ∃ k, (pullTri frameWest T).v k = negBasis 2 := by
  obtain ⟨k, hk⟩ := he
  refine ⟨k, ?_⟩
  have hpull : (pullTri frameWest T).v k = pullVertex frameWest (T.v k) := rfl
  rw [hpull, hk]
  ext i
  fin_cases i <;>
    simp [pullVertex, frameWest, negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]

lemma pull_negBasis1_west : pullVertex frameWest (negBasis 1) = negBasis 0 := by
  ext i
  fin_cases i <;>
    simp [pullVertex, frameWest, negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]

lemma negBasis_coords :
    negBasis 0 = ![-1, 0, 0] ∧ negBasis 1 = ![0, -1, 0] ∧ negBasis 2 = ![0, 0, -1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma ref_std (c s : ℝ) :
    refVertex c s true true true 0 = basisVec 0 ∧
    refVertex c s true true true 1 = basisVec 1 ∧
    refVertex c s true true true 2 = basisVec 2 := by
  simp [refVertex, octV, sg, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma ref_west (c s : ℝ) :
    refVertex c s true false true 0 = negBasis 0 ∧
    refVertex c s true false true 1 = basisVec 2 ∧
    refVertex c s true false true 2 = basisVec 1 := by
  simp [refVertex, octV, sg, negBasis_coords, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma ref_sw (c s : ℝ) :
    refVertex c s true false false 0 = negBasis 0 ∧
    refVertex c s true false false 1 = negBasis 1 ∧
    refVertex c s true false false 2 = basisVec 2 := by
  simp [refVertex, octV, sg, negBasis_coords, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma ref_se (c s : ℝ) :
    refVertex c s true true false 0 = basisVec 0 ∧
    refVertex c s true true false 1 = basisVec 2 ∧
    refVertex c s true true false 2 = negBasis 1 := by
  simp [refVertex, octV, sg, negBasis_coords, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma ref_lower_tf (c s : ℝ) :
    refVertex c s false true false 0 = ![c, s, 0] ∧
    refVertex c s false true false 1 = ![s, -c, 0] ∧
    refVertex c s false true false 2 = negBasis 2 := by
  simp [refVertex, octV, sg, negBasis_coords, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma ref_lower_ff (c s : ℝ) :
    refVertex c s false false false 0 = ![-c, -s, 0] ∧
    refVertex c s false false false 1 = negBasis 2 ∧
    refVertex c s false false false 2 = ![s, -c, 0] := by
  simp [refVertex, octV, sg, negBasis_coords, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma ref_lower_ft (c s : ℝ) :
    refVertex c s false false true 0 = ![-c, -s, 0] ∧
    refVertex c s false false true 1 = ![-s, c, 0] ∧
    refVertex c s false false true 2 = negBasis 2 := by
  simp [refVertex, octV, sg, negBasis_coords, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma ref_lower_tt (c s : ℝ) :
    refVertex c s false true true 0 = ![c, s, 0] ∧
    refVertex c s false true true 1 = negBasis 2 ∧
    refVertex c s false true true 2 = ![-s, c, 0] := by
  simp [refVertex, octV, sg, negBasis_coords, basisVec, Matrix.vecHead, Matrix.vecTail]

lemma pull_upper_negE2 (F : ONBFrame) (hF : F.q2 = negBasis 2) {T : SphericalTriangle}
    (he : ∃ k, T.v k = basisVec 2) : ∃ k, (pullTri F T).v k = negBasis 2 := by
  obtain ⟨k, hk⟩ := he
  refine ⟨k, ?_⟩
  have : (pullTri F T).v k = pullVertex F (T.v k) := rfl
  rw [this, hk, pullVertex_e2_neg F hF]

lemma hasVertices_ref_std (c s : ℝ) {T : SphericalTriangle}
    (h : HasVertices T (basisVec 0) (basisVec 1) (basisVec 2)) :
    HasVertices T (refVertex c s true true true 0) (refVertex c s true true true 1)
      (refVertex c s true true true 2) := by
  simpa [ref_std c s] using h

lemma hasVertices_ref_west (c s : ℝ) {T : SphericalTriangle}
    (h : HasVertices T (basisVec 2) (basisVec 1) (negBasis 0)) :
    HasVertices T (refVertex c s true false true 0) (refVertex c s true false true 1)
      (refVertex c s true false true 2) := by
  simpa [ref_west c s] using hasVertices_cycle (hasVertices_cycle h)

lemma hasVertices_ref_sw (c s : ℝ) {T : SphericalTriangle}
    (h : HasVertices T (basisVec 2) (negBasis 0) (negBasis 1)) :
    HasVertices T (refVertex c s true false false 0) (refVertex c s true false false 1)
      (refVertex c s true false false 2) := by
  simpa [ref_sw c s] using hasVertices_cycle h

lemma hasVertices_ref_se (c s : ℝ) {T : SphericalTriangle}
    (h : HasVertices T (basisVec 2) (negBasis 1) (basisVec 0)) :
    HasVertices T (refVertex c s true true false 0) (refVertex c s true true false 1)
      (refVertex c s true true false 2) := by
  simpa [ref_se c s] using hasVertices_cycle (hasVertices_cycle h)

lemma hasVertices_ref_lower_tf (c s : ℝ) {T : SphericalTriangle}
    (h : HasVertices T ![c, s, 0] ![s, -c, 0] (negBasis 2)) :
    HasVertices T (refVertex c s false true false 0) (refVertex c s false true false 1)
      (refVertex c s false true false 2) := by
  simpa [ref_lower_tf c s] using h

lemma hasVertices_ref_lower_ff (c s : ℝ) {T : SphericalTriangle}
    (h : HasVertices T (negBasis 2) ![s, -c, 0] ![-c, -s, 0]) :
    HasVertices T (refVertex c s false false false 0) (refVertex c s false false false 1)
      (refVertex c s false false false 2) := by
  simpa [ref_lower_ff c s] using hasVertices_cycle (hasVertices_cycle h)

lemma hasVertices_ref_lower_ft (c s : ℝ) {T : SphericalTriangle}
    (h : HasVertices T (negBasis 2) ![-c, -s, 0] ![-s, c, 0]) :
    HasVertices T (refVertex c s false false true 0) (refVertex c s false false true 1)
      (refVertex c s false false true 2) := by
  simpa [ref_lower_ft c s] using hasVertices_cycle h

lemma hasVertices_ref_lower_tt (c s : ℝ) {T : SphericalTriangle}
    (h : HasVertices T (negBasis 2) ![-s, c, 0] ![c, s, 0]) :
    HasVertices T (refVertex c s false true true 0) (refVertex c s false true true 1)
      (refVertex c s false true true 2) := by
  simpa [ref_lower_tt c s] using hasVertices_cycle (hasVertices_cycle h)

lemma both_poles_false {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (he : ∃ k, T.v k = basisVec 2) (hn : ∃ k, T.v k = negBasis 2) : False := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨m, hm⟩ := hn
  have hne : k ≠ m := by
    intro h
    rw [h] at hk
    have : basisVec 2 = negBasis 2 := hk.symm.trans hm
    have hc := congr_fun this 2
    simp [basisVec, negBasis] at hc
    linarith
  have horth := orth_off hT hne
  rw [hk, hm] at horth
  simp [basisVec, negBasis, dot] at horth

lemma upper_pattern_no_negE2 {T : SphericalTriangle} {a b c : Vec3}
    (h : HasVertices T a b c) (ha : a ≠ negBasis 2) (hb : b ≠ negBasis 2)
    (hc : c ≠ negBasis 2) : ¬ ∃ k, T.v k = negBasis 2 := by
  rintro ⟨k, hk⟩
  rcases h.1 k with h1 | h1 | h1
  · exact ha (h1.symm.trans hk)
  · exact hb (h1.symm.trans hk)
  · exact hc (h1.symm.trans hk)

lemma basis_ne_negE2_0 : basisVec 0 ≠ negBasis 2 := by
  intro h; have := congr_fun h 0; simp [basisVec, negBasis] at this

lemma basis_ne_negE2_1 : basisVec 1 ≠ negBasis 2 := by
  intro h; have := congr_fun h 1; simp [basisVec, negBasis] at this

lemma basis_ne_negE2_2 : basisVec 2 ≠ negBasis 2 := by
  intro h; have := congr_fun h 2; simp [basisVec, negBasis] at this; linarith

lemma negBasis_ne_negE2_0 : negBasis 0 ≠ negBasis 2 := by
  intro h; have := congr_fun h 0; simp [negBasis, basisVec] at this

lemma negBasis_ne_negE2_1 : negBasis 1 ≠ negBasis 2 := by
  intro h; have := congr_fun h 1; simp [negBasis, basisVec] at this

lemma preimage_neg (F : ONBFrame) (v : Vec3) :
    preimage F (fun t => -v t) = fun t => -preimage F v t := by
  funext t
  simp [preimage]
  ring

lemma preimage_negBasis1 (F : ONBFrame) :
    preimage F (negBasis 1) = fun t => -F.q1 t := by
  have hneg : negBasis 1 = fun t => -(basisVec 1) t := by
    funext t; rfl
  rw [hneg, preimage_neg, (preimage_basis F).2.1]

/-- Eight pairwise distinct indices fill `Fin 8`. -/
lemma eight_eq_univ {a b c d e f g h : Fin 8}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g)
    (hah : a ≠ h) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g)
    (hbh : b ≠ h) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hde : d ≠ e) (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h) (hef : e ≠ f) (heg : e ≠ g)
    (heh : e ≠ h) (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    ({a, b, c, d, e, f, g, h} : Finset (Fin 8)) = Finset.univ := by
  let s : Finset (Fin 8) := {a, b, c, d, e, f, g, h}
  have hcard : s.card = 8 := by
    have ha : a ∉ ({b, c, d, e, f, g, h} : Finset _) := by
      simp [hab, hac, had, hae, haf, hag, hah]
    have hb : b ∉ ({c, d, e, f, g, h} : Finset _) := by
      simp [hbc, hbd, hbe, hbf, hbg, hbh]
    have hc : c ∉ ({d, e, f, g, h} : Finset _) := by simp [hcd, hce, hcf, hcg, hch]
    have hd : d ∉ ({e, f, g, h} : Finset _) := by simp [hde, hdf, hdg, hdh]
    have he : e ∉ ({f, g, h} : Finset _) := by simp [hef, heg, heh]
    have hf : f ∉ ({g, h} : Finset _) := by simp [hfg, hfh]
    have hg : g ∉ ({h} : Finset _) := by simp [hgh]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_insert_of_notMem hd,
      Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem hf,
      Finset.card_insert_of_notMem hg, Finset.card_singleton]
  have hs : s ⊆ (Finset.univ : Finset (Fin 8)) := fun _ _ => Finset.mem_univ _
  have hle : (Finset.univ : Finset (Fin 8)).card ≤ s.card := by
    rw [Finset.card_univ, hcard]
    decide
  exact Finset.eq_of_subset_of_card_le hs hle

lemma pulled_e2_is_neg (F : ONBFrame) (hF : F.q2 = negBasis 2) {T : SphericalTriangle} {k : Fin 3}
    (hk : (pullTri F T).v k = basisVec 2) : T.v k = negBasis 2 := by
  have hpull : pullVertex F (T.v k) = basisVec 2 := by simpa [pullTri] using hk
  have hpre := congrArg (preimage F) hpull
  rw [preimage_pull] at hpre
  simpa [show preimage F (basisVec 2) = F.q2 from (preimage_basis F).2.2, hF] using hpre

/-- Four upper octants determine the twisted octahedron in the standard frame. -/
theorem class_of_four_upper (P : EightTrianglePacking 0) (i0 i1 i2 i3 : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ∀ i : Fin 8, ∃ upper b0 b1,
      HasVertices (P.triangles i) (refVertex c s upper b0 b1 0)
        (refVertex c s upper b0 b1 1) (refVertex c s upper b0 b1 2) := by
  obtain ⟨j, hj0, hj1, hj2, hj3, a, b, hab, ha, hb⟩ :=
    exists_double_equatorial P i0 i1 i2 i3 h0 h1 h2 h3
  have hz := lower_vertex_z P i0 i1 i2 i3 j h0 h1 h2 h3 hj0 hj1 hj2 hj3
  obtain ⟨kv, hkv⟩ := any_pair_negE2 (P.equilateral j) hz hab ha hb
  obtain ⟨c, s, hcs, hv, ⟨U, hU, hU0, hU1, hU2⟩⟩ :=
    ordered_negE2 (P.equilateral j) ⟨kv, hkv⟩
  let F := ONBFrame.ofOctant hU
  have hF0 : F.q0 = ![c, s, 0] := by simpa [F, ONBFrame.ofOctant] using hU0
  have hF1 : F.q1 = ![s, -c, 0] := by simpa [F, ONBFrame.ofOctant] using hU1
  have hF2 : F.q2 = negBasis 2 := by simpa [F, ONBFrame.ofOctant] using hU2
  have hvF : HasVertices (P.triangles j) F.q0 F.q1 F.q2 := by
    simpa [hF0, hF1, hF2] using hv
  let R := pullPack F P
  have hstdR : HasVertices (R.triangles j) (basisVec 0) (basisVec 1) (basisVec 2) := by
    simpa [R, pullPack] using hasVertices_pull_frame F hvF
  have haR : ∃ k, (R.triangles i0).v k = negBasis 2 := by
    simpa [R, pullPack] using pull_upper_negE2 F hF2 h0.2.2.2
  have hbR : ∃ k, (R.triangles i1).v k = negBasis 2 := by
    simpa [R, pullPack] using pull_upper_negE2 F hF2 h1.2.1
  have hcR : ∃ k, (R.triangles i2).v k = negBasis 2 := by
    simpa [R, pullPack] using pull_upper_negE2 F hF2 h2.2.1
  have hdR : ∃ k, (R.triangles i3).v k = negBasis 2 := by
    simpa [R, pullPack] using pull_upper_negE2 F hF2 h3.2.1
  have h01 := upper_idx_ne_01 P h0 h1
  have h02 := upper_idx_ne_02 P h0 h2
  have h03 := upper_idx_ne_03 P h0 h3
  have h12 := upper_idx_ne_12 P h1 h2
  have h13 := upper_idx_ne_13 P h1 h3
  have h23 := upper_idx_ne_23 P h2 h3
  have hu0 := upper_pattern_no_negE2 h0 basis_ne_negE2_0 basis_ne_negE2_1 basis_ne_negE2_2
  have hu1 := upper_pattern_no_negE2 h1 basis_ne_negE2_2 basis_ne_negE2_1 negBasis_ne_negE2_0
  have hu2 := upper_pattern_no_negE2 h2 basis_ne_negE2_2 negBasis_ne_negE2_0 negBasis_ne_negE2_1
  have hu3 := upper_pattern_no_negE2 h3 basis_ne_negE2_2 negBasis_ne_negE2_1 basis_ne_negE2_0
  have ne_pole {u v : Fin 8} (hs : ∃ k, (P.triangles u).v k = negBasis 2)
      (hn : ¬ ∃ k, (P.triangles v).v k = negBasis 2) : u ≠ v := by
    intro h
    exact hn (by simpa [h] using hs)
  obtain ⟨iW, _, howner⟩ := past_e1_owner R j hstdR
  rcases howner with hW | ⟨hedge, k, hk⟩
  · obtain ⟨iSW, _, hnext⟩ := past_owner_after_west R iW hW
    rcases hnext with hSW | ⟨hedge, k, hk⟩
    · obtain ⟨iSE, _, hlast⟩ := past_owner_after_sw R iSW hSW
      rcases hlast with hSE | ⟨hedge, k, hk⟩
      · have hs01 := upper_idx_ne_01 R hstdR hW
        have hs02 := upper_idx_ne_02 R hstdR hSW
        have hs03 := upper_idx_ne_03 R hstdR hSE
        have hs12 := upper_idx_ne_12 R hW hSW
        have hs13 := upper_idx_ne_13 R hW hSE
        have hs23 := upper_idx_ne_23 R hSW hSE
        have hbasis0 : preimage F (basisVec 0) = ![c, s, 0] := by
          simpa [hF0] using (preimage_basis F).1
        have hbasis1 : preimage F (basisVec 1) = ![s, -c, 0] := by
          simpa [hF1] using (preimage_basis F).2.1
        have hbasis2 : preimage F (basisVec 2) = negBasis 2 := by
          simpa [hF2] using (preimage_basis F).2.2
        have hneg0 : preimage F (negBasis 0) = ![-c, -s, 0] := by
          rw [preimage_negBasis0, hF0]
          ext t; fin_cases t <;> simp [Matrix.vecHead, Matrix.vecTail]
        have hneg1 : preimage F (negBasis 1) = ![-s, c, 0] := by
          rw [preimage_negBasis1, hF1]
          ext t; fin_cases t <;> simp [Matrix.vecHead, Matrix.vecTail]
        have hPj : HasVertices (P.triangles j) ![c, s, 0] ![s, -c, 0] (negBasis 2) := by
          simpa [hbasis0, hbasis1, hbasis2] using hasVertices_of_pull F hstdR
        have hPw : HasVertices (P.triangles iW) (negBasis 2) ![s, -c, 0] ![-c, -s, 0] := by
          simpa [hbasis2, hbasis1, hneg0] using hasVertices_of_pull F hW
        have hPs : HasVertices (P.triangles iSW) (negBasis 2) ![-c, -s, 0] ![-s, c, 0] := by
          simpa [hbasis2, hneg0, hneg1] using hasVertices_of_pull F hSW
        have hPe : HasVertices (P.triangles iSE) (negBasis 2) ![-s, c, 0] ![c, s, 0] := by
          simpa [hbasis2, hneg1, hbasis0] using hasVertices_of_pull F hSE
        have hjN := hv.2.2.2
        have hWN := hPw.2.1
        have hSN := hPs.2.1
        have hEN := hPe.2.1
        have hj0' := ne_pole hjN hu0
        have hj1' := ne_pole hjN hu1
        have hj2' := ne_pole hjN hu2
        have hj3' := ne_pole hjN hu3
        have hW0 := ne_pole hWN hu0
        have hW1 := ne_pole hWN hu1
        have hW2 := ne_pole hWN hu2
        have hW3 := ne_pole hWN hu3
        have hS0 := ne_pole hSN hu0
        have hS1 := ne_pole hSN hu1
        have hS2 := ne_pole hSN hu2
        have hS3 := ne_pole hSN hu3
        have hE0 := ne_pole hEN hu0
        have hE1 := ne_pole hEN hu1
        have hE2 := ne_pole hEN hu2
        have hE3 := ne_pole hEN hu3
        have huniv := eight_eq_univ h01 h02 h03 hj0'.symm hW0.symm hS0.symm hE0.symm
          h12 h13 hj1'.symm hW1.symm hS1.symm hE1.symm
          h23 hj2'.symm hW2.symm hS2.symm hE2.symm
          hj3'.symm hW3.symm hS3.symm hE3.symm
          hs01 hs02 hs03 hs12 hs13 hs23
        refine ⟨c, s, hcs, ?_⟩
        intro i
        have hmem : i ∈ ({i0, i1, i2, i3, j, iW, iSW, iSE} : Finset (Fin 8)) := by
          rw [huniv]; exact Finset.mem_univ i
        simp [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hi | hi | hi | hi | hi | hi | hi | hi
        · exact ⟨true, true, true, by simpa [hi] using hasVertices_ref_std c s h0⟩
        · exact ⟨true, false, true, by simpa [hi] using hasVertices_ref_west c s h1⟩
        · exact ⟨true, false, false, by simpa [hi] using hasVertices_ref_sw c s h2⟩
        · exact ⟨true, true, false, by simpa [hi] using hasVertices_ref_se c s h3⟩
        · exact ⟨false, true, false, by simpa [hi] using hasVertices_ref_lower_tf c s hPj⟩
        · exact ⟨false, false, false, by simpa [hi] using hasVertices_ref_lower_ff c s hPw⟩
        · exact ⟨false, false, true, by simpa [hi] using hasVertices_ref_lower_ft c s hPs⟩
        · exact ⟨false, true, true, by simpa [hi] using hasVertices_ref_lower_tt c s hPe⟩
      · have hne : iSE ≠ j := by
          intro h
          have hE : OnOpenEdge (R.triangles j) (basisVec 2) := by simpa [h] using hedge
          obtain ⟨t, ht⟩ := hstdR.2.2.2
          exact not_openEdge_of_vertex (R.equilateral j) t (by simpa [ht] using hE)
        exact False.elim (edge_apex_e0_meets R j iSE hstdR hne hedge ⟨k, hk⟩)
    · have hW0 : iW ≠ i0 := by
        intro h
        exact both_poles_false (R.equilateral i0) (by simpa [h] using hW.2.1) haR
      have hW1 : iW ≠ i1 := by
        intro h
        exact both_poles_false (R.equilateral i1) (by simpa [h] using hW.2.1) hbR
      have hW2 : iW ≠ i2 := by
        intro h
        exact both_poles_false (R.equilateral i2) (by simpa [h] using hW.2.1) hcR
      have hW3 : iW ≠ i3 := by
        intro h
        exact both_poles_false (R.equilateral i3) (by simpa [h] using hW.2.1) hdR
      have he2 : pullVertex frameWest (basisVec 2) = basisVec 2 := by
        simpa [frameWest] using (pull_basis frameWest).2.2
      have hedge' : OnOpenEdge ((pullPack frameWest R).triangles iSW) (basisVec 2) := by
        simpa [pullPack, he2] using onOpenEdge_pull frameWest hedge
      have hapex' : ∃ t, ((pullPack frameWest R).triangles iSW).v t = negBasis 0 := by
        refine ⟨k, ?_⟩
        simp [pullPack, pullTri, hk, pull_negBasis1_west]
      exact False.elim (no_edge_apex0 (pullPack frameWest R) i0 i1 i2 i3 iW iSW
        (pull_keeps_negE2 haR) (pull_keeps_negE2 hbR) (pull_keeps_negE2 hcR)
        (pull_keeps_negE2 hdR) (by simpa [pullPack] using std_pull_west hW)
        hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hedge' hapex')
  · exact False.elim (no_edge_apex0 R i0 i1 i2 i3 j iW haR hbR hcR hdR hstdR
      hj0 hj1 hj2 hj3 h01 h02 h03 h12 h13 h23 hedge ⟨k, hk⟩)

/-- Second frame turn `(e₂, e₀, e₁)`, sending `e₁` to `e₂`. -/
def frame240 : ONBFrame where
  q0 := basisVec 2
  q1 := basisVec 0
  q2 := basisVec 1
  h00 := by simp [basisVec, dot]
  h11 := by simp [basisVec, dot]
  h22 := by simp [basisVec, dot]
  h01 := by simp [basisVec, dot]
  h02 := by simp [basisVec, dot]
  h12 := by simp [basisVec, dot]
  hdet := by simp [basisVec, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]

lemma std_pull240 {T : SphericalTriangle}
    (h : HasVertices T (basisVec 0) (basisVec 1) (basisVec 2)) :
    HasVertices (pullTri frame240 T) (basisVec 0) (basisVec 1) (basisVec 2) := by
  have hpull := hasVertices_pull frame240 h
  have h0 : pullVertex frame240 (basisVec 0) = basisVec 1 := by
    ext i; fin_cases i <;> simp [pullVertex, frame240, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  have h1 : pullVertex frame240 (basisVec 1) = basisVec 2 := by
    ext i; fin_cases i <;> simp [pullVertex, frame240, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  have h2 : pullVertex frame240 (basisVec 2) = basisVec 0 := by
    ext i; fin_cases i <;> simp [pullVertex, frame240, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  rw [h0, h1, h2] at hpull
  exact hasVertices_cycle (hasVertices_cycle hpull)

def frameComp (F G : ONBFrame) : ONBFrame where
  q0 := preimage F G.q0
  q1 := preimage F G.q1
  q2 := preimage F G.q2
  h00 := by
    have h := preimage_norm F G.q0
    rwa [G.h00] at h
  h11 := by
    have h := preimage_norm F G.q1
    rwa [G.h11] at h
  h22 := by
    have h := preimage_norm F G.q2
    rwa [G.h22] at h
  h01 := by
    have h := pullVertex_dot F (preimage F G.q0) (preimage F G.q1)
    rw [pull_preimage, pull_preimage, G.h01] at h
    exact h.symm
  h02 := by
    have h := pullVertex_dot F (preimage F G.q0) (preimage F G.q2)
    rw [pull_preimage, pull_preimage, G.h02] at h
    exact h.symm
  h12 := by
    have h := pullVertex_dot F (preimage F G.q1) (preimage F G.q2)
    rw [pull_preimage, pull_preimage, G.h12] at h
    exact h.symm
  hdet := by
    have h := pull_det F (preimage F G.q0) (preimage F G.q1) (preimage F G.q2)
    rw [pull_preimage, pull_preimage, pull_preimage, F.hdet, one_mul, G.hdet] at h
    exact h.symm

lemma preimage_comp (F G : ONBFrame) (x : Vec3) :
    preimage (frameComp F G) x = preimage F (preimage G x) := by
  funext t
  simp [frameComp, preimage]
  ring

lemma hasVertices_preimage_comp (F G : ONBFrame) {T : SphericalTriangle} {a b c : Vec3}
    (h : HasVertices (pullTri G (pullTri F T)) a b c) :
    HasVertices T (preimage (frameComp F G) a) (preimage (frameComp F G) b)
      (preimage (frameComp F G) c) := by
  simpa [preimage_comp] using hasVertices_of_pull F (hasVertices_of_pull G h)

lemma classify_transport (F : ONBFrame) (P : EightTrianglePacking 0)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hall : ∀ i : Fin 8, ∃ upper b0 b1,
      HasVertices ((pullPack F P).triangles i) (refVertex c s upper b0 b1 0)
        (refVertex c s upper b0 b1 1) (refVertex c s upper b0 b1 2)) :
    ∀ i : Fin 8, ∃ upper b0 b1,
      HasVertices (P.triangles i) (preimage F (refVertex c s upper b0 b1 0))
        (preimage F (refVertex c s upper b0 b1 1))
        (preimage F (refVertex c s upper b0 b1 2)) := by
  intro i
  obtain ⟨upper, b0, b1, hv⟩ := hall i
  exact ⟨upper, b0, b1, by simpa [pullPack] using hasVertices_of_pull F hv⟩

lemma leg_trichotomy {T : SphericalTriangle} {u v w : Vec3}
    (hu : ∃ i, T.v i = u) (hv : ∃ j, T.v j = v) (hw : ∃ k, T.v k = w)
    (hij : ∀ i j, T.v i = u → T.v j = v → i ≠ j)
    (hik : ∀ i k, T.v i = u → T.v k = w → i ≠ k)
    (hjk : ∀ j k, T.v j = v → T.v k = w → j ≠ k) (t : Fin 3) :
    T.v t = u ∨ T.v t = v ∨ T.v t = w := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  obtain ⟨k, hk⟩ := hw
  have hneij : i ≠ j := hij i j hi hj
  have hneik : i ≠ k := hik i k hi hk
  have hnejk : j ≠ k := hjk j k hj hk
  obtain ⟨k0, _, _, hall⟩ := third_of_ne i j hneij
  have hk0 : k = k0 := by
    rcases hall k with hk | hk | hk
    · exact False.elim (hneik hk.symm)
    · exact False.elim (hnejk hk.symm)
    · exact hk
  rcases hall t with ht | ht | ht
  · exact Or.inl (by simpa [ht] using hi)
  · exact Or.inr (Or.inl (by simpa [ht] using hj))
  · exact Or.inr (Or.inr (by simpa [ht, hk0] using hk))

lemma edge_meets_west (P : EightTrianglePacking 0) (j i : Fin 8)
    (hwest : HasVertices (P.triangles j) (basisVec 2) (basisVec 1) (negBasis 0))
    (hne : i ≠ j) (hedge : OnOpenEdge (P.triangles i) (basisVec 2))
    (hapex : ∃ k, (P.triangles i).v k = negBasis 0) : False := by
  obtain ⟨α, β, hα, hβ, hsq, hlegs⟩ := edge_legs_negE0 (P.equilateral i) hedge hapex
  rcases hlegs with ⟨⟨_, hi1⟩, ⟨_, hj1⟩⟩ | ⟨⟨_, hi1⟩, ⟨_, hj1⟩⟩
  · let p : Vec3 := ![- (α + 1), β, 1 + α]
    have hpW : p ∈ openCone (P.triangles j) := by
      rw [mem_openCone_iff (P.equilateral j)]
      intro k
      rcases hwest.1 k with hk | hk | hk
      · rw [hk]; simp [p, basis_coord, Matrix.vecHead, Matrix.vecTail]; linarith
      · rw [hk]; simp [p, basis_coord, Matrix.vecHead, Matrix.vecTail]; linarith
      · rw [hk, dot_negBasis]; simp [p, Matrix.vecHead, Matrix.vecTail]; linarith
    have hpE : p ∈ openCone (P.triangles i) := by
      rw [mem_openCone_iff (P.equilateral i)]
      intro k
      have htri := leg_trichotomy ⟨_, hi1⟩ ⟨_, hj1⟩ hapex
        (fun i j hvi hvj hij => by
          have hvj' := hvj
          rw [← hij] at hvj'
          have hc := congr_fun (hvi.symm.trans hvj') 1
          simp [Matrix.vecHead, Matrix.vecTail] at hc
          linarith [hα, hβ])
        (fun i k hvi hvk hik => by
          have hvk' := hvk
          rw [← hik] at hvk'
          have hc := congr_fun (hvi.symm.trans hvk') 0
          simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hc)
        (fun j k hvj hvk hjk => by
          have hvk' := hvk
          rw [← hjk] at hvk'
          have hc := congr_fun (hvj.symm.trans hvk') 0
          simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hc) k
      rcases htri with htri | htri | htri
      · rw [htri]; simp [p, dot, Matrix.vecHead, Matrix.vecTail]; nlinarith [hsq]
      · rw [htri]; simp [p, dot, Matrix.vecHead, Matrix.vecTail]; nlinarith [hsq, hα, hβ]
      · rw [htri, dot_negBasis]; simp [p, Matrix.vecHead, Matrix.vecTail]; linarith
    exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hne) hpE hpW
  · let p : Vec3 := ![- (α + 1), α, 1 + β]
    have hpW : p ∈ openCone (P.triangles j) := by
      rw [mem_openCone_iff (P.equilateral j)]
      intro k
      rcases hwest.1 k with hk | hk | hk
      · rw [hk]; simp [p, basis_coord, Matrix.vecHead, Matrix.vecTail]; linarith
      · rw [hk]; simp [p, basis_coord, Matrix.vecHead, Matrix.vecTail]; linarith
      · rw [hk, dot_negBasis]; simp [p, Matrix.vecHead, Matrix.vecTail]; linarith
    have hpE : p ∈ openCone (P.triangles i) := by
      rw [mem_openCone_iff (P.equilateral i)]
      intro k
      have htri := leg_trichotomy ⟨_, hi1⟩ ⟨_, hj1⟩ hapex
        (fun i j hvi hvj hij => by
          have hvj' := hvj
          rw [← hij] at hvj'
          have hc := congr_fun (hvi.symm.trans hvj') 1
          simp [Matrix.vecHead, Matrix.vecTail] at hc
          linarith [hα, hβ])
        (fun i k hvi hvk hik => by
          have hvk' := hvk
          rw [← hik] at hvk'
          have hc := congr_fun (hvi.symm.trans hvk') 0
          simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hc)
        (fun j k hvj hvk hjk => by
          have hvk' := hvk
          rw [← hjk] at hvk'
          have hc := congr_fun (hvj.symm.trans hvk') 0
          simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hc) k
      rcases htri with htri | htri | htri
      · rw [htri]; simp [p, dot, Matrix.vecHead, Matrix.vecTail]; nlinarith [hsq, hα, hβ]
      · rw [htri]; simp [p, dot, Matrix.vecHead, Matrix.vecTail]; nlinarith [hsq]
      · rw [htri, dot_negBasis]; simp [p, Matrix.vecHead, Matrix.vecTail]; linarith
    exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hne) hpE hpW

lemma classify_pull (F : ONBFrame) (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hstd : HasVertices ((pullPack F P).triangles i0) (basisVec 0) (basisVec 1) (basisVec 2)) :
    (∃ i1 i2 i3,
        HasVertices ((pullPack F P).triangles i1) (basisVec 2) (basisVec 1) (negBasis 0) ∧
        HasVertices ((pullPack F P).triangles i2) (basisVec 2) (negBasis 0) (negBasis 1) ∧
        HasVertices ((pullPack F P).triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) →
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ∀ i, ∃ upper b0 b1,
      HasVertices (P.triangles i) (preimage F (refVertex c s upper b0 b1 0))
        (preimage F (refVertex c s upper b0 b1 1))
        (preimage F (refVertex c s upper b0 b1 2)) := by
  intro ⟨i1, i2, i3, h1, h2, h3⟩
  obtain ⟨c, s, hcs, hall⟩ :=
    class_of_four_upper (pullPack F P) i0 i1 i2 i3 hstd h1 h2 h3
  exact ⟨c, s, hcs, classify_transport F P hcs hall⟩

lemma classify_comp (F G : ONBFrame) (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hstd : HasVertices ((pullPack G (pullPack F P)).triangles i0)
      (basisVec 0) (basisVec 1) (basisVec 2)) :
    (∃ i1 i2 i3,
        HasVertices ((pullPack G (pullPack F P)).triangles i1)
          (basisVec 2) (basisVec 1) (negBasis 0) ∧
        HasVertices ((pullPack G (pullPack F P)).triangles i2)
          (basisVec 2) (negBasis 0) (negBasis 1) ∧
        HasVertices ((pullPack G (pullPack F P)).triangles i3)
          (basisVec 2) (negBasis 1) (basisVec 0)) →
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ∀ i, ∃ upper b0 b1,
      HasVertices (P.triangles i)
        (preimage (frameComp F G) (refVertex c s upper b0 b1 0))
        (preimage (frameComp F G) (refVertex c s upper b0 b1 1))
        (preimage (frameComp F G) (refVertex c s upper b0 b1 2)) := by
  intro ⟨i1, i2, i3, h1, h2, h3⟩
  obtain ⟨c, s, hcs, hall⟩ :=
    class_of_four_upper (pullPack G (pullPack F P)) i0 i1 i2 i3 hstd h1 h2 h3
  refine ⟨c, s, hcs, ?_⟩
  intro i
  obtain ⟨upper, b0, b1, hv⟩ := hall i
  exact ⟨upper, b0, b1, hasVertices_preimage_comp F G (by simpa [pullPack] using hv)⟩

lemma edge_cone_has_negx (P : EightTrianglePacking 0) (i : Fin 8)
    (hedge : OnOpenEdge (P.triangles i) (basisVec 2))
    (hapex : ∃ k, (P.triangles i).v k = negBasis 0) :
    (![-1, 0, 1] : Vec3) ∈ openCone (P.triangles i) := by
  obtain ⟨α, β, hα, hβ, _, hlegs⟩ := edge_legs_negE0 (P.equilateral i) hedge hapex
  rw [mem_openCone_iff (P.equilateral i)]
  rcases hlegs with ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩ | ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩
  · intro k
    have htri := leg_trichotomy ⟨i1, hi1⟩ ⟨j1, hj1⟩ hapex
      (fun a b ha hb hab => by
        have hb' := hb; rw [← hab] at hb'
        have hc := congr_fun (ha.symm.trans hb') 1
        simp [Matrix.vecHead, Matrix.vecTail] at hc
        linarith [hα, hβ])
      (fun a b ha hb hab => by
        have hb' := hb; rw [← hab] at hb'
        have hc := congr_fun (ha.symm.trans hb') 0
        simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hc)
      (fun a b ha hb hab => by
        have hb' := hb; rw [← hab] at hb'
        have hc := congr_fun (ha.symm.trans hb') 0
        simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hc) k
    rcases htri with ht | ht | ht
    · rw [ht]; simp [dot, Matrix.vecHead, Matrix.vecTail]; linarith
    · rw [ht]; simp [dot, Matrix.vecHead, Matrix.vecTail]; linarith
    · rw [ht, dot_negBasis]; simp [Matrix.vecHead, Matrix.vecTail]
  · intro k
    have htri := leg_trichotomy ⟨i1, hi1⟩ ⟨j1, hj1⟩ hapex
      (fun a b ha hb hab => by
        have hb' := hb; rw [← hab] at hb'
        have hc := congr_fun (ha.symm.trans hb') 1
        simp [Matrix.vecHead, Matrix.vecTail] at hc
        linarith [hα, hβ])
      (fun a b ha hb hab => by
        have hb' := hb; rw [← hab] at hb'
        have hc := congr_fun (ha.symm.trans hb') 0
        simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hc)
      (fun a b ha hb hab => by
        have hb' := hb; rw [← hab] at hb'
        have hc := congr_fun (ha.symm.trans hb') 0
        simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] at hc) k
    rcases htri with ht | ht | ht
    · rw [ht]; simp [dot, Matrix.vecHead, Matrix.vecTail]; linarith
    · rw [ht]; simp [dot, Matrix.vecHead, Matrix.vecTail]; linarith
    · rw [ht, dot_negBasis]; simp [Matrix.vecHead, Matrix.vecTail]

lemma two_edges_meet (P : EightTrianglePacking 0) (i j : Fin 8) (hne : i ≠ j)
    (hi : OnOpenEdge (P.triangles i) (basisVec 2))
    (hj : OnOpenEdge (P.triangles j) (basisVec 2))
    (hai : ∃ k, (P.triangles i).v k = negBasis 0)
    (haj : ∃ k, (P.triangles j).v k = negBasis 0) : False := by
  exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hne)
    (edge_cone_has_negx P i hi hai) (edge_cone_has_negx P j hj haj)

/-- `(−e₁, e₀, e₂)`, sending the southeast octant to the standard octant and an
apex `−e₁` to `+e₀`. -/
def frameSE : ONBFrame where
  q0 := negBasis 1
  q1 := basisVec 0
  q2 := basisVec 2
  h00 := by simp [negBasis, basisVec, dot]
  h11 := by simp [basisVec, dot]
  h22 := by simp [basisVec, dot]
  h01 := by simp [negBasis, basisVec, dot]
  h02 := by simp [negBasis, basisVec, dot]
  h12 := by simp [basisVec, dot]
  hdet := by simp [negBasis, basisVec, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]

/-- An open edge through `e₂` with apex `-e₁` meets the southeast octant. -/
lemma edge_meets_se (P : EightTrianglePacking 0) (j i : Fin 8)
    (hse : HasVertices (P.triangles j) (basisVec 2) (negBasis 1) (basisVec 0))
    (hne : i ≠ j) (hedge : OnOpenEdge (P.triangles i) (basisVec 2))
    (hapex : ∃ k, (P.triangles i).v k = negBasis 1) : False := by
  have hpull := hasVertices_pull frameSE hse
  have hn := negBasis_coords
  have he2 : pullVertex frameSE (basisVec 2) = basisVec 2 := by
    ext t; fin_cases t <;>
      simp [pullVertex, frameSE, hn, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  have he1 : pullVertex frameSE (negBasis 1) = basisVec 0 := by
    ext t; fin_cases t <;>
      simp [pullVertex, frameSE, hn, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  have he0 : pullVertex frameSE (basisVec 0) = basisVec 1 := by
    ext t; fin_cases t <;>
      simp [pullVertex, frameSE, hn, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  rw [he2, he1, he0] at hpull
  have hstd := hasVertices_cycle hpull
  have hedge' : OnOpenEdge ((pullPack frameSE P).triangles i) (basisVec 2) := by
    simpa [pullPack, he2] using onOpenEdge_pull frameSE hedge
  have hapex' : ∃ k, ((pullPack frameSE P).triangles i).v k = basisVec 0 := by
    obtain ⟨k, hk⟩ := hapex
    refine ⟨k, ?_⟩
    simpa [pullPack, pullTri, hk, he1]
  exact edge_apex_e0_meets (pullPack frameSE P) j i hstd hne hedge' hapex'

lemma pull120_coord (v : Vec3) :
    pullVertex frame120 v = ![v 1, v 2, v 0] := by
  ext i; fin_cases i <;>
    simp [pullVertex, frame120, basisVec, dot, Matrix.vecHead, Matrix.vecTail]

/-- In the closed cone of an edge through `e₂` with apex `-e₁`, the third coordinate
is nonnegative: both endpoints have positive height and the apex has height zero. -/
lemma edge_z_nonneg_negE1 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hedge : OnOpenEdge T (basisVec 2)) (hk : ∃ k, T.v k = negBasis 1)
    {x : Vec3} (hx : x ∈ closedCone T) : 0 ≤ x 2 := by
  obtain ⟨a, b, hab, α, β, hα, hβ, _, hcomb⟩ := hedge
  obtain ⟨k, hk⟩ := hk
  have hrepr : basisVec 2 = fun t => α * (T.v a) t + β * (T.v b) t := funext hcomb
  have hka : k ≠ a := by
    intro hka
    have hd := dot_comb2 (negBasis 1) (T.v a) (T.v b) α β
    rw [← hrepr] at hd
    have hv : T.v a = negBasis 1 := by simpa [hka] using hk
    have horth : dot (negBasis 1) (T.v b) = 0 := by
      rw [← hv]; exact orth_off hT (by simpa [hka] using hab)
    have hself : dot (negBasis 1) (negBasis 1) = 1 := by simp [negBasis, basisVec, dot]
    rw [hv, hself, horth] at hd
    have : (0 : ℝ) = α := by simpa [negBasis, basisVec, dot] using hd
    linarith
  have hkb : k ≠ b := by
    intro hkb
    have hd := dot_comb2 (negBasis 1) (T.v a) (T.v b) α β
    rw [← hrepr] at hd
    have hv : T.v b = negBasis 1 := by simpa [hkb] using hk
    have horth : dot (negBasis 1) (T.v a) = 0 := by
      rw [← hv, dot_comm]; exact orth_off hT (by simpa [hkb] using hab)
    have hself : dot (negBasis 1) (negBasis 1) = 1 := by simp [negBasis, basisVec, dot]
    rw [hv, hself, horth] at hd
    have : (0 : ℝ) = β := by simpa [negBasis, basisVec, dot] using hd
    linarith
  have ha2 : (T.v a) 2 = α := by
    have hd := dot_comb2 (T.v a) (T.v a) (T.v b) α β
    rw [← hrepr] at hd
    rw [T.unit_vertices a, orth_off hT hab] at hd
    have hb := basis_coord 2 (T.v a)
    rw [dot_comm] at hb
    linarith
  have hb2 : (T.v b) 2 = β := by
    have hd := dot_comb2 (T.v b) (T.v a) (T.v b) α β
    rw [← hrepr] at hd
    have hba : dot (T.v b) (T.v a) = 0 := by rw [dot_comm]; exact orth_off hT hab
    rw [hba, T.unit_vertices b] at hd
    have hb := basis_coord 2 (T.v b)
    rw [dot_comm] at hb
    linarith
  have hk2 : (T.v k) 2 = 0 := by
    rw [hk]; simp [negBasis, basisVec]
  rw [mem_closedCone_iff hT] at hx
  have hxrec := coords_recompose hT x
  have hz : x 2 = dot (T.v 0) x * (T.v 0) 2 + dot (T.v 1) x * (T.v 1) 2 +
      dot (T.v 2) x * (T.v 2) 2 := by
    have hfun := congr_fun hxrec 2
    simpa using hfun
  -- Each vertex is `a`, `b`, or the apex, all of which have nonnegative height.
  have hpos : ∀ j : Fin 3, 0 ≤ (T.v j) 2 := by
    intro j
    rcases third_of_ne a b hab with ⟨k0, hka0, hkb0, hall⟩
    have hk0 : k = k0 := by
      rcases hall k with hk | hk | hk
      · exact absurd hk hka
      · exact absurd hk hkb
      · exact hk
    rcases hall j with hj | hj | hj
    · rw [hj, ha2]; exact le_of_lt hα
    · rw [hj, hb2]; exact le_of_lt hβ
    · have hz0 : (T.v k0) 2 = 0 := by simpa [hk0] using hk2
      rw [hj, hz0]
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have hd0 := hx 0
  have hd1 := hx 1
  have hd2 := hx 2
  nlinarith

/-- Four upper octants are visible after some orthonormal change of coordinates. -/
def FourOctants (P : EightTrianglePacking 0) : Prop :=
  ∃ (F : ONBFrame) (i0 i1 i2 i3 : Fin 8),
    HasVertices ((pullPack F P).triangles i0) (basisVec 0) (basisVec 1) (basisVec 2) ∧
    HasVertices ((pullPack F P).triangles i1) (basisVec 2) (basisVec 1) (negBasis 0) ∧
    HasVertices ((pullPack F P).triangles i2) (basisVec 2) (negBasis 0) (negBasis 1) ∧
    HasVertices ((pullPack F P).triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)

/-- The configuration left after both the normalized vertex and its partner are T-junctions:
the standard octant, the west octant, an edge through `e₂` with apex `-e₁`, an edge through
`e₀` with apex `-e₁`, and an edge through `e₁` with apex `-e₂`. -/
def PartnerDoubleEdge (P : EightTrianglePacking 0) : Prop :=
  ∃ i0 iW iE2 iE0 iL : Fin 8,
    HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2) ∧
    HasVertices (P.triangles iW) (basisVec 2) (basisVec 1) (negBasis 0) ∧
    OnOpenEdge (P.triangles iE2) (basisVec 2) ∧
      (∃ k, (P.triangles iE2).v k = negBasis 1) ∧
    OnOpenEdge (P.triangles iE0) (basisVec 0) ∧
      (∃ k, (P.triangles iE0).v k = negBasis 1) ∧
    OnOpenEdge (P.triangles iL) (basisVec 1) ∧
      (∃ k, (P.triangles iL).v k = negBasis 2)

/-- Point `(1/(n+1), -1/(n+1)², 1)`, just off the ray `e₀` on the side `y < 0`. -/
def probeSE (n : ℕ) : Vec3 :=
  ![1 / ((n : ℝ) + 1), -1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)), 1]

lemma probeSE_0 (n : ℕ) : probeSE n 0 = 1 / ((n : ℝ) + 1) := by
  simp [probeSE]

lemma probeSE_1 (n : ℕ) : probeSE n 1 = -1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
  simp [probeSE]

lemma probeSE_2 (n : ℕ) : probeSE n 2 = 1 := by
  simp [probeSE]

lemma probeSE_x_pos (n : ℕ) : 0 < probeSE n 0 := by
  rw [probeSE_0]
  exact div_pos (by norm_num) (by positivity)

lemma probeSE_y_neg (n : ℕ) : probeSE n 1 < 0 := by
  rw [probeSE_1]
  have : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) this

lemma dot_probeSE (v : Vec3) (n : ℕ) :
    dot v (probeSE n) =
      v 0 * (1 / ((n : ℝ) + 1)) + v 1 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) + v 2 := by
  simp only [dot, probeSE_0, probeSE_1, probeSE_2]
  ring

lemma frequent_probeSE (P : EightTrianglePacking 0) :
    ∃ i, ∀ N : ℕ, ∃ n, N ≤ n ∧ probeSE n ∈ closedCone (P.triangles i) := by
  choose f hf using fun n : ℕ => closedCone_cover P (probeSE n)
  obtain ⟨i, hi⟩ := pigeon8 f
  refine ⟨i, ?_⟩
  intro N
  obtain ⟨n, hn, hn'⟩ := hi N
  exact ⟨n, hn, by simpa [hn'] using hf n⟩

lemma eq_negBasis1 {r : Vec3} (h0 : r 0 = 0) (h1 : r 1 = -1) (h2 : r 2 = 0) :
    r = negBasis 1 := by
  ext i
  fin_cases i <;> simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail, h0, h1, h2]

/-- The apex of an edge through `e₂` disjoint from the standard octant lies in the closed
third quadrant of the tangent plane. -/
lemma apex_xy_nonpos (P : EightTrianglePacking 0) (i0 i : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hine : i ≠ i0) (hedge : OnOpenEdge (P.triangles i) (basisVec 2)) :
    ∃ k, ((P.triangles i).v k) 0 ≤ 0 ∧ ((P.triangles i).v k) 1 ≤ 0 ∧
      ((P.triangles i).v k) 2 = 0 := by
  obtain ⟨a, b, hab, α, β, hα, hβ, _, hcomb⟩ := hedge
  obtain ⟨k, hka, hkb, _⟩ := third_of_ne a b hab
  set T := P.triangles i
  set r := T.v k
  have hrepr : basisVec 2 = fun t => α * (T.v a) t + β * (T.v b) t := funext hcomb
  have hda0 : dot (T.v a) (basisVec 2) = α := by
    rw [hrepr, dot_comb2, T.unit_vertices a, orth_off (P.equilateral i) hab]
    ring
  have hdb0 : dot (T.v b) (basisVec 2) = β := by
    rw [hrepr, dot_comb2, T.unit_vertices b]
    have hba : dot (T.v b) (T.v a) = 0 := by
      rw [dot_comm]; exact orth_off (P.equilateral i) hab
    rw [hba]
    ring
  have hr_orth : dot r (basisVec 2) = 0 := by
    rw [hrepr, dot_comb2, orth_off (P.equilateral i) hka, orth_off (P.equilateral i) hkb]
    ring
  have hr2 : r 2 = 0 := by
    have hcomm : dot (basisVec 2) r = 0 := by rw [dot_comm]; exact hr_orth
    rw [basis_coord] at hcomm
    exact hcomm
  have hr_nonpos : r 0 ≤ 0 ∧ r 1 ≤ 0 := by
    by_contra hbad
    push_neg at hbad
    have hpos : 0 < r 0 ∨ 0 < r 1 := by
      rcases lt_or_ge 0 (r 0) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (hbad h0)
    obtain ⟨t, ht, hhalf⟩ := witness_halfplane (r 0) (r 1) hpos
    let y : Vec3 := ![1, t, 0]
    have hy0 : y 0 = 1 := by simp [y]
    have hy1 : y 1 = t := by simp [y]
    have hy2 : y 2 = 0 := by simp [y]
    have hry : dot r y = r 0 + t * r 1 := by
      simp only [dot, hy0, hy1, hy2, hr2]; ring
    let M : ℝ := |dot (T.v a) y| + |dot (T.v b) y| + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min (α / (2 * M)) (β / (2 * M))
    have hδ : 0 < δ := lt_min (div_pos hα (by positivity)) (div_pos hβ (by positivity))
    let x : Vec3 := fun s => (basisVec 2) s + δ * y s
    have hx0 : x 0 = δ := by simp [x, hy0, basisVec]
    have hx1 : x 1 = δ * t := by simp [x, hy1, basisVec]
    have hx2 : x 2 = 1 := by simp [x, hy2, basisVec]
    have hxstd : x ∈ openCone (P.triangles i0) := by
      rw [mem_openCone_iff (P.equilateral i0)]
      intro m
      rcases hstd.1 m with hm | hm | hm
      · rw [hm, basis_coord, hx0]; exact hδ
      · rw [hm, basis_coord, hx1]; positivity
      · rw [hm, basis_coord, hx2]; norm_num
    have hle_a : |dot (T.v a) y| ≤ M := by
      have : |dot (T.v a) y| ≤ |dot (T.v a) y| + |dot (T.v b) y| + 1 := by
        linarith [abs_nonneg (dot (T.v b) y)]
      simpa [M] using this
    have hle_b : |dot (T.v b) y| ≤ M := by
      have : |dot (T.v b) y| ≤ |dot (T.v a) y| + |dot (T.v b) y| + 1 := by
        linarith [abs_nonneg (dot (T.v a) y)]
      simpa [M] using this
    have hcap_a : δ * |dot (T.v a) y| ≤ α / 2 :=
      half_budget (le_of_lt hα) hM (abs_nonneg _) hle_a (min_le_left _ _)
    have hcap_b : δ * |dot (T.v b) y| ≤ β / 2 :=
      half_budget (le_of_lt hβ) hM (abs_nonneg _) hle_b (min_le_right _ _)
    have hda : 0 < dot (T.v a) x := by
      have hid : dot (T.v a) x = α + δ * dot (T.v a) y := by
        simpa [x, hda0] using dot_lin (T.v a) (basisVec 2) y δ
      have hlow : α + δ * dot (T.v a) y ≥ α - δ * |dot (T.v a) y| := by
        nlinarith [neg_abs_le (dot (T.v a) y)]
      linarith [hα, hcap_a]
    have hdb : 0 < dot (T.v b) x := by
      have hid : dot (T.v b) x = β + δ * dot (T.v b) y := by
        simpa [x, hdb0] using dot_lin (T.v b) (basisVec 2) y δ
      have hlow : β + δ * dot (T.v b) y ≥ β - δ * |dot (T.v b) y| := by
        nlinarith [neg_abs_le (dot (T.v b) y)]
      linarith [hβ, hcap_b]
    have hdr : 0 < dot r x := by
      have hid : dot r x = δ * dot r y := by
        simpa [x, hr_orth] using dot_lin r (basisVec 2) y δ
      rw [hid, hry]
      positivity
    have hxT : x ∈ openCone T := by
      rw [mem_openCone_iff (P.equilateral i)]
      intro m
      rcases third_of_ne a b hab with ⟨k0, hka0, hkb0, hall⟩
      have hk0 : k = k0 := by
        rcases hall k with hk | hk | hk
        · exact absurd hk hka
        · exact absurd hk hkb
        · exact hk
      rcases hall m with hm | hm | hm
      · rw [hm]; exact hda
      · rw [hm]; exact hdb
      · rw [hm, ← hk0]; exact hdr
    have hdis := openCone_of_packing_disjoint P hine
    exact Set.disjoint_left.mp hdis hxT hxstd
  exact ⟨k, hr_nonpos.1, hr_nonpos.2, hr2⟩

set_option maxHeartbeats 1500000 in
lemma se_edge_apex (P : EightTrianglePacking 0) (i0 i : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hine : i ≠ i0) (hedge : OnOpenEdge (P.triangles i) (basisVec 2))
    (hi : ∀ N : ℕ, ∃ n, N ≤ n ∧ probeSE n ∈ closedCone (P.triangles i)) :
    ∃ k, (P.triangles i).v k = negBasis 1 := by
  obtain ⟨k, hr0le, hr1le, hr2⟩ := apex_xy_nonpos P i0 i hstd hine hedge
  set r := (P.triangles i).v k
  have hrunit : dot r r = 1 := (P.triangles i).unit_vertices k
  have hr0 : 0 ≤ r 0 :=
    nonneg_of_arbitrarily_small (r 0) (-r 1) (by
      intro N
      obtain ⟨n, hn, hmem⟩ := hi N
      rw [mem_closedCone_iff (P.equilateral i)] at hmem
      refine ⟨n, hn, ?_⟩
      have hd := hmem k
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hscaled : 0 ≤ ((n : ℝ) + 1) * dot r (probeSE n) :=
        mul_nonneg (le_of_lt hden) hd
      have hid : ((n : ℝ) + 1) * dot r (probeSE n) =
          r 0 + (1 / ((n : ℝ) + 1)) * (-r 1) := by
        rw [dot_probeSE, hr2]
        field_simp
        ring
      linarith)
  have hr0eq : r 0 = 0 := le_antisymm hr0le hr0
  have hr1 : r 1 = -1 := by
    have hsq : r 0 * r 0 + r 1 * r 1 + r 2 * r 2 = 1 := by simpa [dot] using hrunit
    have hr1sq : r 1 ^ 2 = 1 := by nlinarith [hsq, hr0eq, hr2]
    rcases (sq_eq_one_iff).mp hr1sq with h | h
    · linarith [hr1le, h]
    · exact h
  exact ⟨k, eq_negBasis1 hr0eq hr1 hr2⟩

lemma se_vertex (P : EightTrianglePacking 0) (i0 i : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hine : i ≠ i0) {k : Fin 3}
    (hk : (P.triangles i).v k = basisVec 2)
    (horth : dot ((P.triangles i).v (k + 1)) (basisVec 2) = 0)
    (hcross : cross (basisVec 2) ((P.triangles i).v (k + 1)) = (P.triangles i).v (k + 2))
    (hunit : dot ((P.triangles i).v (k + 1)) ((P.triangles i).v (k + 1)) = 1)
    (hi : ∀ N : ℕ, ∃ n, N ≤ n ∧ probeSE n ∈ closedCone (P.triangles i)) :
    HasVertices (P.triangles i) (basisVec 2) (negBasis 1) (basisVec 0) := by
  set p : Vec3 := (P.triangles i).v (k + 1)
  have hp2 : p 2 = 0 := by
    have hcomm : dot (basisVec 2) p = 0 := by rw [dot_comm]; exact horth
    rw [basis_coord] at hcomm
    exact hcomm
  have hp0le : p 0 ≤ 0 := leg_nonpos P i0 i hstd hine hk hcross hp2
  have hp0 : 0 ≤ p 0 :=
    nonneg_of_arbitrarily_small (p 0) (-p 1) (by
      intro N
      obtain ⟨n, hn, hmem⟩ := hi N
      rw [mem_closedCone_iff (P.equilateral i)] at hmem
      refine ⟨n, hn, ?_⟩
      have hd := hmem (k + 1)
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hscaled : 0 ≤ ((n : ℝ) + 1) * dot p (probeSE n) :=
        mul_nonneg (le_of_lt hden) hd
      have hid : ((n : ℝ) + 1) * dot p (probeSE n) =
          p 0 + (1 / ((n : ℝ) + 1)) * (-p 1) := by
        rw [dot_probeSE, hp2]
        field_simp
        ring
      linarith)
  have hp1le : p 1 ≤ 0 := by
    have hneg : 0 ≤ -p 1 :=
      nonneg_of_arbitrarily_small (-p 1) (-p 0) (by
        intro N
        obtain ⟨n, hn, hmem⟩ := hi N
        rw [mem_closedCone_iff (P.equilateral i)] at hmem
        refine ⟨n, hn, ?_⟩
        have hd := hmem (k + 2)
        rw [← hcross] at hd
        have hc : cross (basisVec 2) p = ![-p 1, p 0, 0] := cross_e2_xy p hp2
        have hdot : dot (cross (basisVec 2) p) (probeSE n) =
            -p 1 * (1 / ((n : ℝ) + 1)) + p 0 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) := by
          have h0 : (cross (basisVec 2) p) 0 = -p 1 := by rw [hc]; simp
          have h1 : (cross (basisVec 2) p) 1 = p 0 := by rw [hc]; simp
          have h2 : (cross (basisVec 2) p) 2 = 0 := by rw [hc]; simp
          simp only [dot, h0, h1, h2, probeSE_0, probeSE_1, probeSE_2]
          ring
        have hden : 0 < (n : ℝ) + 1 := by positivity
        have hscaled : 0 ≤ ((n : ℝ) + 1) * dot (cross (basisVec 2) p) (probeSE n) :=
          mul_nonneg (le_of_lt hden) (by simpa [hdot] using hd)
        have hid : ((n : ℝ) + 1) * dot (cross (basisVec 2) p) (probeSE n) =
            -p 1 + (1 / ((n : ℝ) + 1)) * (-p 0) := by
          rw [hdot]
          field_simp
        linarith)
    linarith
  have hp0eq : p 0 = 0 := le_antisymm hp0le hp0
  have hp1 : p 1 = -1 := by
    have hsq : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 = 1 := by simpa [dot] using hunit
    have hp1sq : p 1 ^ 2 = 1 := by nlinarith [hsq, hp0eq, hp2]
    rcases (sq_eq_one_iff).mp hp1sq with h | h
    · linarith [hp1le, h]
    · exact h
  have hp : p = negBasis 1 := eq_negBasis1 hp0eq hp1 hp2
  have hthird : (P.triangles i).v (k + 2) = basisVec 0 := by
    rw [← hcross, hp, cross_e2_neg1]
  refine ⟨?_, ⟨k, hk⟩, ⟨k + 1, hp⟩, ⟨k + 2, hthird⟩⟩
  intro j
  rcases fin3_cycle k j with hj | hj | hj
  · rw [hj, hk]; exact Or.inl rfl
  · rw [hj]; exact Or.inr (Or.inl (by simpa [p] using hp))
  · rw [hj, hthird]; exact Or.inr (Or.inr rfl)

/-- Owner of the probe just outside the standard octant on the side `y < 0`: the southeast
octant, or an edge through `e₂` with apex `-e₁`. -/
theorem se_or_edge (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2)) :
    ∃ i, i ≠ i0 ∧
      (HasVertices (P.triangles i) (basisVec 2) (negBasis 1) (basisVec 0) ∨
        OnOpenEdge (P.triangles i) (basisVec 2) ∧
          ∃ k, (P.triangles i).v k = negBasis 1) := by
  obtain ⟨i, hi⟩ := frequent_probeSE P
  have hnot : ∀ n, probeSE n ∉ closedCone (P.triangles i0) := by
    intro n hn
    rw [hasVertices_closedCone_std (P.equilateral i0) hstd] at hn
    exact not_le_of_gt (probeSE_y_neg n) hn.2.1
  have hine : i ≠ i0 := by
    intro h
    subst h
    obtain ⟨n, _, hn⟩ := hi 0
    exact hnot n hn
  have hlim : ∀ k, 0 ≤ ((P.triangles i).v k) 2 := by
    intro k
    apply nonneg_quad (((P.triangles i).v k) 2) (((P.triangles i).v k) 0)
      (-((P.triangles i).v k) 1)
    intro N
    obtain ⟨n, hn, hmem⟩ := hi N
    rw [mem_closedCone_iff (P.equilateral i)] at hmem
    refine ⟨n, hn, ?_⟩
    have hd := hmem k
    rw [dot_probeSE] at hd
    have heq : ((P.triangles i).v k) 2 + ((P.triangles i).v k) 0 / ((n : ℝ) + 1) +
        (-((P.triangles i).v k) 1) / ((n : ℝ) + 1) ^ 2 =
        ((P.triangles i).v k) 0 * (1 / ((n : ℝ) + 1)) +
          ((P.triangles i).v k) 1 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) +
          ((P.triangles i).v k) 2 := by
      field_simp
      ring
    linarith
  have he2cone : basisVec 2 ∈ closedCone (P.triangles i) := by
    rw [mem_closedCone_iff (P.equilateral i)]
    intro k
    have hdot : 0 ≤ dot (basisVec 2) ((P.triangles i).v k) := by
      rw [basis_coord]; exact hlim k
    rw [dot_comm]; exact hdot
  have he2unit : dot (basisVec 2) (basisVec 2) = 1 := by simp [basisVec, dot]
  have he2open : basisVec 2 ∉ openCone (P.triangles i) := by
    obtain ⟨k0, hk0⟩ := hstd.2.2.2
    rw [← hk0]
    exact vertex_not_mem_openCone P i0 i k0
  rcases support_edge_or_vertex (P.equilateral i) he2cone he2unit he2open with hvert | hedge
  · refine ⟨i, hine, Or.inl ?_⟩
    rcases hvert with hk | hk | hk
    · have hleg := leg_of_e2 (P.equilateral i) (0 : Fin 3) hk.symm
      exact se_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi
    · have hleg := leg_of_e2 (P.equilateral i) (1 : Fin 3) hk.symm
      exact se_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi
    · have hleg := leg_of_e2 (P.equilateral i) (2 : Fin 3) hk.symm
      exact se_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi
  · refine ⟨i, hine, Or.inr ⟨hedge, se_edge_apex P i0 i hstd hine hedge hi⟩⟩

/-- An edge through `e₂` with apex `-e₀` forces the southeast octant. The quarter `x > 0`, `y < 0`
is not covered by that edge, and an edge through `e₂` with apex `-e₁` meets it. -/
theorem se_of_apex0 (P : EightTrianglePacking 0) (i0 iE : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hedge : OnOpenEdge (P.triangles iE) (basisVec 2))
    (hapex : ∃ k, (P.triangles iE).v k = negBasis 0) :
    ∃ i, HasVertices (P.triangles i) (basisVec 2) (negBasis 1) (basisVec 0) := by
  obtain ⟨i, hi⟩ := frequent_probeSE P
  have hnot : ∀ n, probeSE n ∉ closedCone (P.triangles i0) := by
    intro n hn
    rw [hasVertices_closedCone_std (P.equilateral i0) hstd] at hn
    exact not_le_of_gt (probeSE_y_neg n) hn.2.1
  have hnotE : ∀ n, probeSE n ∉ closedCone (P.triangles iE) := by
    intro n hn
    exact not_le_of_gt (probeSE_x_pos n) (edge_x_nonpos (P.equilateral iE) hapex hn)
  have hine : i ≠ i0 := by
    intro h
    subst h
    obtain ⟨n, _, hn⟩ := hi 0
    exact hnot n hn
  have hneE : i ≠ iE := by
    intro h
    subst h
    obtain ⟨n, _, hn⟩ := hi 0
    exact hnotE n hn
  have hlim : ∀ k, 0 ≤ ((P.triangles i).v k) 2 := by
    intro k
    apply nonneg_quad (((P.triangles i).v k) 2) (((P.triangles i).v k) 0)
      (-((P.triangles i).v k) 1)
    intro N
    obtain ⟨n, hn, hmem⟩ := hi N
    rw [mem_closedCone_iff (P.equilateral i)] at hmem
    refine ⟨n, hn, ?_⟩
    have hd := hmem k
    rw [dot_probeSE] at hd
    have heq : ((P.triangles i).v k) 2 + ((P.triangles i).v k) 0 / ((n : ℝ) + 1) +
        (-((P.triangles i).v k) 1) / ((n : ℝ) + 1) ^ 2 =
        ((P.triangles i).v k) 0 * (1 / ((n : ℝ) + 1)) +
          ((P.triangles i).v k) 1 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) +
          ((P.triangles i).v k) 2 := by
      field_simp
      ring
    linarith
  have he2cone : basisVec 2 ∈ closedCone (P.triangles i) := by
    rw [mem_closedCone_iff (P.equilateral i)]
    intro k
    have hdot : 0 ≤ dot (basisVec 2) ((P.triangles i).v k) := by
      rw [basis_coord]; exact hlim k
    rw [dot_comm]; exact hdot
  have he2unit : dot (basisVec 2) (basisVec 2) = 1 := by simp [basisVec, dot]
  have he2open : basisVec 2 ∉ openCone (P.triangles i) := by
    obtain ⟨k0, hk0⟩ := hstd.2.2.2
    rw [← hk0]
    exact vertex_not_mem_openCone P i0 i k0
  rcases support_edge_or_vertex (P.equilateral i) he2cone he2unit he2open with hvert | hedge1
  · rcases hvert with hk | hk | hk
    · have hleg := leg_of_e2 (P.equilateral i) (0 : Fin 3) hk.symm
      exact ⟨i, se_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi⟩
    · have hleg := leg_of_e2 (P.equilateral i) (1 : Fin 3) hk.symm
      exact ⟨i, se_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi⟩
    · have hleg := leg_of_e2 (P.equilateral i) (2 : Fin 3) hk.symm
      exact ⟨i, se_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi⟩
  · have hapex1 := se_edge_apex P i0 i hstd hine hedge1 hi
    exact False.elim (edges_through_e2_meet P iE i hneE.symm hedge hapex hedge1 hapex1)

lemma pullVertex_comp (F G : ONBFrame) (v : Vec3) :
    pullVertex (frameComp F G) v = pullVertex G (pullVertex F v) := by
  ext i
  fin_cases i
  · calc (pullVertex (frameComp F G) v) 0
        = dot (preimage F G.q0) v := by
          simp [pullVertex, frameComp, Matrix.vecHead, Matrix.vecTail]
      _ = dot v (preimage F G.q0) := dot_comm _ _
      _ = dot (pullVertex F v) G.q0 := dot_preimage F v G.q0
      _ = dot G.q0 (pullVertex F v) := dot_comm _ _
      _ = (pullVertex G (pullVertex F v)) 0 := by
          simp [pullVertex, Matrix.vecHead, Matrix.vecTail]
  · calc (pullVertex (frameComp F G) v) 1
        = dot (preimage F G.q1) v := by
          simp [pullVertex, frameComp, Matrix.vecHead, Matrix.vecTail]
      _ = dot v (preimage F G.q1) := dot_comm _ _
      _ = dot (pullVertex F v) G.q1 := dot_preimage F v G.q1
      _ = dot G.q1 (pullVertex F v) := dot_comm _ _
      _ = (pullVertex G (pullVertex F v)) 1 := by
          simp [pullVertex, Matrix.vecHead, Matrix.vecTail]
  · calc (pullVertex (frameComp F G) v) 2
        = dot (preimage F G.q2) v := by
          simp [pullVertex, frameComp, Matrix.vecHead, Matrix.vecTail]
      _ = dot v (preimage F G.q2) := dot_comm _ _
      _ = dot (pullVertex F v) G.q2 := dot_preimage F v G.q2
      _ = dot G.q2 (pullVertex F v) := dot_comm _ _
      _ = (pullVertex G (pullVertex F v)) 2 := by
          simp [pullVertex, Matrix.vecHead, Matrix.vecTail]

lemma hasVertices_v_eq {T S : SphericalTriangle} (hv : ∀ k, T.v k = S.v k) {a b c : Vec3}
    (hS : HasVertices S a b c) : HasVertices T a b c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rcases hS.1 k with hk | hk | hk
    · exact Or.inl ((hv k).trans hk)
    · exact Or.inr (Or.inl ((hv k).trans hk))
    · exact Or.inr (Or.inr ((hv k).trans hk))
  · obtain ⟨k, hk⟩ := hS.2.1
    exact ⟨k, (hv k).trans hk⟩
  · obtain ⟨k, hk⟩ := hS.2.2.1
    exact ⟨k, (hv k).trans hk⟩
  · obtain ⟨k, hk⟩ := hS.2.2.2
    exact ⟨k, (hv k).trans hk⟩

lemma four_pull (F : ONBFrame) {P : EightTrianglePacking 0}
    (h : FourOctants (pullPack F P)) : FourOctants P := by
  rcases h with ⟨G, i0, i1, i2, i3, h0, h1, h2, h3⟩
  refine ⟨frameComp F G, i0, i1, i2, i3, ?_, ?_, ?_, ?_⟩
  · simpa [pullPack, pullTri, pullVertex_comp] using h0
  · simpa [pullPack, pullTri, pullVertex_comp] using h1
  · simpa [pullPack, pullTri, pullVertex_comp] using h2
  · simpa [pullPack, pullTri, pullVertex_comp] using h3

lemma pull240_coord (v : Vec3) : pullVertex frame240 v = ![v 2, v 0, v 1] := by
  ext i
  fin_cases i <;> simp [pullVertex, frame240, basisVec, dot, Matrix.vecHead, Matrix.vecTail]

lemma pullSE_coord (v : Vec3) : pullVertex frameSE v = ![-v 1, v 0, v 2] := by
  ext i
  fin_cases i <;>
    simp [pullVertex, frameSE, negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]

/-- The link at `e₂`, keeping the west octant in the apex `-e₁` branch. -/
theorem link_at_e2 (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2)) :
    (∃ i1 i2 i3,
      HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0) ∧
      HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1) ∧
      HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) ∨
    (∃ i, OnOpenEdge (P.triangles i) (basisVec 2) ∧
      ∃ k, (P.triangles i).v k = negBasis 0) ∨
    (∃ iW i, HasVertices (P.triangles iW) (basisVec 2) (basisVec 1) (negBasis 0) ∧
      OnOpenEdge (P.triangles i) (basisVec 2) ∧
        ∃ k, (P.triangles i).v k = negBasis 1) := by
  obtain ⟨i, _, howner⟩ := past_e1_owner P i0 hstd
  rcases howner with hwest | hedge0
  · obtain ⟨j, _, hj⟩ := past_owner_after_west P i hwest
    rcases hj with hsw | hedge1
    · obtain ⟨k, hkne, hk⟩ := past_owner_after_sw P j hsw
      rcases hk with hse | hedge2
      · exact Or.inl ⟨i, j, k, hwest, hsw, hse⟩
      · obtain ⟨hedge, m, hm⟩ := hedge2
        have hk0 : k ≠ i0 := by
          intro hk0
          rw [hk0] at hedge
          obtain ⟨t, ht⟩ := hstd.2.2.2
          have hedge' : OnOpenEdge (P.triangles i0) ((P.triangles i0).v t) := by
            simpa [ht] using hedge
          exact not_openEdge_of_vertex (P.equilateral i0) t hedge'
        exact False.elim (edge_apex_e0_meets P i0 k hstd hk0 hedge ⟨m, hm⟩)
    · exact Or.inr (Or.inr ⟨i, j, hwest, hedge1⟩)
  · exact Or.inr (Or.inl ⟨i, hedge0⟩)

/-- Standard octant, west octant, and an edge through `e₂` with apex `-e₁` force four octants
around the partner `e₁`. -/
theorem four_of_apex1 (P : EightTrianglePacking 0) (i0 iW iE : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hwest : HasVertices (P.triangles iW) (basisVec 2) (basisVec 1) (negBasis 0))
    (hedge : OnOpenEdge (P.triangles iE) (basisVec 2))
    (hapex : ∃ k, (P.triangles iE).v k = negBasis 1) : FourOctants P := by
  let R := pullPack frame120 P
  have hstdR : HasVertices (R.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2) :=
    std_pull120 hstd
  obtain ⟨i, hine, howner⟩ := past_e1_owner R i0 hstdR
  have hpole : ∃ iS, HasVertices (P.triangles iS) (basisVec 0) (negBasis 2) (basisVec 1) := by
    rcases howner with hwestR | hedgeR
    · have hback := hasVertices_of_pull frame120 hwestR
      have h2 : preimage frame120 (basisVec 2) = basisVec 0 := by
        simpa [frame120] using (preimage_basis frame120).2.2
      have h1 : preimage frame120 (basisVec 1) = basisVec 2 := by
        simpa [frame120] using (preimage_basis frame120).2.1
      have h0 : preimage frame120 (negBasis 0) = negBasis 1 := by
        rw [preimage_negBasis0]
        funext t
        simp [frame120, negBasis, basisVec]
      rw [h2, h1, h0] at hback
      have hse := hasVertices_cycle hback
      have hne : i ≠ iE := by
        intro h
        obtain ⟨t, ht⟩ := hse.2.1
        have hedge' : OnOpenEdge (P.triangles i) (basisVec 2) := by simpa [h] using hedge
        exact not_openEdge_of_vertex (P.equilateral i) t (by simpa [ht] using hedge')
      exact False.elim (edge_meets_se P i iE hse hne.symm hedge hapex)
    · obtain ⟨hedgeR, hapexR⟩ := hedgeR
      obtain ⟨iS, hseR⟩ := se_of_apex0 R i0 i hstdR hedgeR hapexR
      have hback := hasVertices_of_pull frame120 hseR
      have h2 : preimage frame120 (basisVec 2) = basisVec 0 := by
        simpa [frame120] using (preimage_basis frame120).2.2
      have h1 : preimage frame120 (negBasis 1) = negBasis 2 := by
        ext t
        fin_cases t <;>
          simp [preimage, negBasis, frame120, basisVec, Matrix.vecHead, Matrix.vecTail]
      have h0 : preimage frame120 (basisVec 0) = basisVec 1 := by
        simpa [frame120] using (preimage_basis frame120).1
      rw [h2, h1, h0] at hback
      exact ⟨iS, hback⟩
  obtain ⟨iS, hpole⟩ := hpole
  let Q := pullPack frame240 P
  have hstdQ : HasVertices (Q.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2) :=
    std_pull240 hstd
  have hseQ : HasVertices (Q.triangles iW) (basisVec 2) (negBasis 1) (basisVec 0) := by
    have hpull := hasVertices_pull frame240 hwest
    have he2 : pullVertex frame240 (basisVec 2) = basisVec 0 := by
      simp [pull240_coord, basisVec]
    have he1 : pullVertex frame240 (basisVec 1) = basisVec 2 := by
      simp [pull240_coord, basisVec]
    have he0 : pullVertex frame240 (negBasis 0) = negBasis 1 := by
      simp [pull240_coord, negBasis_coords]
    rw [he2, he1, he0] at hpull
    exact hasVertices_cycle hpull
  have hwestQ : HasVertices (Q.triangles iS) (basisVec 2) (basisVec 1) (negBasis 0) := by
    have hpull := hasVertices_pull frame240 hpole
    have he0 : pullVertex frame240 (basisVec 0) = basisVec 1 := by
      simp [pull240_coord, basisVec]
    have he2 : pullVertex frame240 (negBasis 2) = negBasis 0 := by
      simp [pull240_coord, negBasis_coords]
    have he1 : pullVertex frame240 (basisVec 1) = basisVec 2 := by
      simp [pull240_coord, basisVec]
    rw [he0, he2, he1] at hpull
    exact hasVertices_cycle (hasVertices_cycle hpull)
  obtain h4 | hE0 | hE1 := upper_or_edge Q i0 hstdQ
  · rcases h4 with ⟨i1, i2, i3, h1, h2, h3⟩
    exact ⟨frame240, i0, i1, i2, i3, hstdQ, h1, h2, h3⟩
  · obtain ⟨j, hedgeQ, hapexQ⟩ := hE0
    have hne : j ≠ iS := by
      intro h
      obtain ⟨t, ht⟩ := hwestQ.2.1
      have hedge' : OnOpenEdge (Q.triangles iS) (basisVec 2) := by simpa [h] using hedgeQ
      exact not_openEdge_of_vertex (Q.equilateral iS) t (by simpa [ht] using hedge')
    exact False.elim (edge_meets_west Q iS j hwestQ hne hedgeQ hapexQ)
  · obtain ⟨j, hedgeQ, hapexQ⟩ := hE1
    have hne : j ≠ iW := by
      intro h
      obtain ⟨t, ht⟩ := hseQ.2.1
      have hedge' : OnOpenEdge (Q.triangles iW) (basisVec 2) := by simpa [h] using hedgeQ
      exact not_openEdge_of_vertex (Q.equilateral iW) t (by simpa [ht] using hedge')
    exact False.elim (edge_meets_se Q iW j hseQ hne hedgeQ hapexQ)

/-- An edge through `e₂` with apex `-e₀` is the frameSE image of the previous configuration. -/
theorem four_of_apex0 (P : EightTrianglePacking 0) (i0 iE : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hedge : OnOpenEdge (P.triangles iE) (basisVec 2))
    (hapex : ∃ k, (P.triangles iE).v k = negBasis 0) : FourOctants P := by
  obtain ⟨iS, hse⟩ := se_of_apex0 P i0 iE hstd hedge hapex
  let R := pullPack frameSE P
  have hstdR : HasVertices (R.triangles iS) (basisVec 0) (basisVec 1) (basisVec 2) := by
    have hpull := hasVertices_pull frameSE hse
    have he2 : pullVertex frameSE (basisVec 2) = basisVec 2 := by
      simp [pullSE_coord, basisVec]
    have he1 : pullVertex frameSE (negBasis 1) = basisVec 0 := by
      ext t
      fin_cases t <;>
        simp [pullSE_coord, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have he0 : pullVertex frameSE (basisVec 0) = basisVec 1 := by
      simp [pullSE_coord, basisVec]
    rw [he2, he1, he0] at hpull
    exact hasVertices_cycle hpull
  have hwestR : HasVertices (R.triangles i0) (basisVec 2) (basisVec 1) (negBasis 0) := by
    have hpull := hasVertices_pull frameSE hstd
    have he0 : pullVertex frameSE (basisVec 0) = basisVec 1 := by
      simp [pullSE_coord, basisVec]
    have he1 : pullVertex frameSE (basisVec 1) = negBasis 0 := by
      simp [pullSE_coord, basisVec, negBasis_coords]
    have he2 : pullVertex frameSE (basisVec 2) = basisVec 2 := by
      simp [pullSE_coord, basisVec]
    rw [he0, he1, he2] at hpull
    exact hasVertices_cycle (hasVertices_cycle hpull)
  have hedgeR : OnOpenEdge (R.triangles iE) (basisVec 2) := by
    have h := onOpenEdge_pull frameSE hedge
    simpa [R, pullPack, pullSE_coord, basisVec] using h
  have hapexR : ∃ k, (R.triangles iE).v k = negBasis 1 := by
    obtain ⟨k, hk⟩ := hapex
    refine ⟨k, ?_⟩
    simp [R, pullPack, pullTri, hk, pullSE_coord, negBasis_coords]
  exact four_pull frameSE (four_of_apex1 R iS i0 iE hstdR hwestR hedgeR hapexR)

lemma hasVertices_ofOctant (P : EightTrianglePacking 0) (i : Fin 8) :
    HasVertices ((pullPack (ONBFrame.ofOctant (P.equilateral i)) P).triangles i)
      (basisVec 0) (basisVec 1) (basisVec 2) := by
  refine ⟨?_, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨2, ?_⟩⟩
  · intro k
    fin_cases k <;> simp [pullPack, pull_octant_vertex (P.equilateral i)]
  · simp [pullPack, pull_octant_vertex (P.equilateral i)]
  · simp [pullPack, pull_octant_vertex (P.equilateral i)]
  · simp [pullPack, pull_octant_vertex (P.equilateral i)]

lemma exists_four_octant_frame (P : EightTrianglePacking 0) : FourOctants P := by
  let F := ONBFrame.ofOctant (P.equilateral 0)
  let R := pullPack F P
  have hstd : HasVertices (R.triangles 0) (basisVec 0) (basisVec 1) (basisVec 2) :=
    hasVertices_ofOctant P 0
  obtain h4 | h0 | h1 := link_at_e2 R 0 hstd
  · rcases h4 with ⟨i1, i2, i3, h1, h2, h3⟩
    exact ⟨F, 0, i1, i2, i3, hstd, h1, h2, h3⟩
  · obtain ⟨iE, hedge, hapex⟩ := h0
    exact four_pull F (four_of_apex0 R 0 iE hstd hedge hapex)
  · obtain ⟨iW, iE, hwest, hedge, hapex⟩ := h1
    exact four_pull F (four_of_apex1 R 0 iW iE hstd hwest hedge hapex)

lemma classification_of_four_octants {P : EightTrianglePacking 0} (h : FourOctants P) :
    ∃ F : ONBFrame, ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      ∀ i : Fin 8, ∃ upper b0 b1,
        HasVertices (P.triangles i)
          (preimage F (refVertex c s upper b0 b1 0))
          (preimage F (refVertex c s upper b0 b1 1))
          (preimage F (refVertex c s upper b0 b1 2)) := by
  rcases h with ⟨F, i0, i1, i2, i3, h0, h1, h2, h3⟩
  obtain ⟨c, s, hcs, hall⟩ := classify_pull F P i0 h0 ⟨i1, i2, i3, h1, h2, h3⟩
  exact ⟨F, c, s, hcs, hall⟩

theorem n8_classification (P : EightTrianglePacking 0) :
    ∃ F : ONBFrame, ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      ∀ i : Fin 8, ∃ upper : Bool, ∃ b0 b1 : Bool,
        HasVertices (P.triangles i)
          (preimage F (refVertex c s upper b0 b1 0))
          (preimage F (refVertex c s upper b0 b1 1))
          (preimage F (refVertex c s upper b0 b1 2)) :=
  classification_of_four_octants (exists_four_octant_frame P)

lemma hasVertices_perm {T : SphericalTriangle} {a b c x y z : Vec3}
    (h : HasVertices T a b c)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c)
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z) :
    HasVertices T x y z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rcases h.1 k with hk | hk | hk
    · rcases ha with ha | ha | ha <;> simp [hk, ha]
    · rcases hb with hb | hb | hb <;> simp [hk, hb]
    · rcases hc with hc | hc | hc <;> simp [hk, hc]
  · rcases hx with hx | hx | hx
    · obtain ⟨k, hk⟩ := h.2.1; exact ⟨k, hk.trans hx.symm⟩
    · obtain ⟨k, hk⟩ := h.2.2.1; exact ⟨k, hk.trans hx.symm⟩
    · obtain ⟨k, hk⟩ := h.2.2.2; exact ⟨k, hk.trans hx.symm⟩
  · rcases hy with hy | hy | hy
    · obtain ⟨k, hk⟩ := h.2.1; exact ⟨k, hk.trans hy.symm⟩
    · obtain ⟨k, hk⟩ := h.2.2.1; exact ⟨k, hk.trans hy.symm⟩
    · obtain ⟨k, hk⟩ := h.2.2.2; exact ⟨k, hk.trans hy.symm⟩
  · rcases hz with hz | hz | hz
    · obtain ⟨k, hk⟩ := h.2.1; exact ⟨k, hk.trans hz.symm⟩
    · obtain ⟨k, hk⟩ := h.2.2.1; exact ⟨k, hk.trans hz.symm⟩
    · obtain ⟨k, hk⟩ := h.2.2.2; exact ⟨k, hk.trans hz.symm⟩

set_option maxHeartbeats 4000000 in
/-- A lower vertex with both coordinates nonzero lies on an open upper edge. -/
lemma twist_not_corner (P : EightTrianglePacking 0)
    (hcc : CornerToCorner P) (F : ONBFrame) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hall : ∀ i : Fin 8, ∃ upper b0 b1,
      HasVertices (P.triangles i)
        (preimage F (refVertex c s upper b0 b1 0))
        (preimage F (refVertex c s upper b0 b1 1))
        (preimage F (refVertex c s upper b0 b1 2)))
    (hc : c ≠ 0) (hs : s ≠ 0) : False := by
  let upper : Fin 8 → Bool := fun i => Classical.choose (hall i)
  have hupper : ∀ i, ∃ b0 b1, HasVertices (P.triangles i)
      (preimage F (refVertex c s (upper i) b0 b1 0))
      (preimage F (refVertex c s (upper i) b0 b1 1))
      (preimage F (refVertex c s (upper i) b0 b1 2)) :=
    fun i => Classical.choose_spec (hall i)
  let b0f : Fin 8 → Bool := fun i => Classical.choose (hupper i)
  have hb0 : ∀ i, ∃ b1, HasVertices (P.triangles i)
      (preimage F (refVertex c s (upper i) (b0f i) b1 0))
      (preimage F (refVertex c s (upper i) (b0f i) b1 1))
      (preimage F (refVertex c s (upper i) (b0f i) b1 2)) :=
    fun i => Classical.choose_spec (hupper i)
  let b1f : Fin 8 → Bool := fun i => Classical.choose (hb0 i)
  have hv : ∀ i, HasVertices (P.triangles i)
      (preimage F (refVertex c s (upper i) (b0f i) (b1f i) 0))
      (preimage F (refVertex c s (upper i) (b0f i) (b1f i) 1))
      (preimage F (refVertex c s (upper i) (b0f i) (b1f i) 2)) :=
    fun i => Classical.choose_spec (hb0 i)
  let pat : Fin 8 → Bool × Bool × Bool := fun i => (upper i, b0f i, b1f i)
  have hinj : Function.Injective pat := by
    intro i j hij
    have hui : upper i = upper j := by simpa [pat] using congrArg Prod.fst hij
    have h0i : b0f i = b0f j := by
      have h := congrArg Prod.snd hij
      simpa [pat] using congrArg Prod.fst h
    have h1i : b1f i = b1f j := by
      have h := congrArg Prod.snd hij
      simpa [pat] using congrArg Prod.snd h
    by_contra hne
    let Ti := P.triangles i
    let sm : Vec3 := fun t => Ti.v 0 t + Ti.v 1 t + Ti.v 2 t
    have hdot1 : ∀ k, dot (Ti.v k) sm = 1 := by
      intro k
      have hexpand : dot (Ti.v k) sm =
          dot (Ti.v k) (Ti.v 0) + dot (Ti.v k) (Ti.v 1) + dot (Ti.v k) (Ti.v 2) := by
        simp only [sm, dot]; ring
      rcases k with ⟨n, hn⟩
      interval_cases n
      · have hk0 : (⟨0, hn⟩ : Fin 3) = 0 := Fin.ext (by simp)
        rw [hk0] at hexpand ⊢
        rw [hexpand, Ti.unit_vertices 0,
          orth_off (P.equilateral i) (by decide : (0 : Fin 3) ≠ 1),
          orth_off (P.equilateral i) (by decide : (0 : Fin 3) ≠ 2)]
        norm_num
      · have hk1 : (⟨1, hn⟩ : Fin 3) = 1 := Fin.ext (by simp)
        rw [hk1] at hexpand ⊢
        rw [hexpand, orth_off (P.equilateral i) (by decide : (1 : Fin 3) ≠ 0),
          Ti.unit_vertices 1,
          orth_off (P.equilateral i) (by decide : (1 : Fin 3) ≠ 2)]
        norm_num
      · have hk2 : (⟨2, hn⟩ : Fin 3) = 2 := Fin.ext (by simp)
        rw [hk2] at hexpand ⊢
        rw [hexpand, orth_off (P.equilateral i) (by decide : (2 : Fin 3) ≠ 0),
          orth_off (P.equilateral i) (by decide : (2 : Fin 3) ≠ 1),
          Ti.unit_vertices 2]
        norm_num
    have hone : ∀ q : Fin 3,
        dot (preimage F (refVertex c s (upper i) (b0f i) (b1f i) q)) sm = 1 := by
      intro q
      rcases q with ⟨n, hn⟩
      interval_cases n
      · have hq : (⟨0, hn⟩ : Fin 3) = 0 := Fin.ext (by simp)
        obtain ⟨k, hk⟩ := (hv i).2.1
        rw [hq, ← hk]; exact hdot1 k
      · have hq : (⟨1, hn⟩ : Fin 3) = 1 := Fin.ext (by simp)
        obtain ⟨k, hk⟩ := (hv i).2.2.1
        rw [hq, ← hk]; exact hdot1 k
      · have hq : (⟨2, hn⟩ : Fin 3) = 2 := Fin.ext (by simp)
        obtain ⟨k, hk⟩ := (hv i).2.2.2
        rw [hq, ← hk]; exact hdot1 k
    have hsm : sm ∈ openCone Ti := by
      rw [mem_openCone_iff (P.equilateral i)]
      intro k
      have h1 := hdot1 k
      linarith
    have hsmj : sm ∈ openCone (P.triangles j) := by
      rw [mem_openCone_iff (P.equilateral j)]
      intro k
      have hvj := hv j
      rw [← hui, ← h0i, ← h1i] at hvj
      rcases hvj.1 k with hk | hk | hk
      · rw [hk]; have h1 := hone 0; linarith
      · rw [hk]; have h1 := hone 1; linarith
      · rw [hk]; have h1 := hone 2; linarith
    exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hne) hsm hsmj
  let img : Finset (Bool × Bool × Bool) := Finset.univ.image pat
  have himg : img.card = 8 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    decide
  have huniv : img = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ img)
    rw [himg, Finset.card_univ]
    decide
  have hmem : ∀ p : Bool × Bool × Bool, ∃ i, pat i = p := by
    intro p
    have hp : p ∈ img := by rw [huniv]; exact Finset.mem_univ p
    simpa [img] using hp
  have hstd : ∃ i, HasVertices (P.triangles i)
      (preimage F (basisVec 0)) (preimage F (basisVec 1)) (preimage F (basisVec 2)) := by
    obtain ⟨i, hi⟩ := hmem (true, true, true)
    refine ⟨i, ?_⟩
    have hvi := hv i
    have hu : upper i = true := by simpa [pat] using congrArg Prod.fst hi
    have h0 : b0f i = true := by
      have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.fst h
    have h1 : b1f i = true := by
      have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.snd h
    simpa [hu, h0, h1, ref_std c s] using hvi
  have hlow : ∃ i, HasVertices (P.triangles i)
      (preimage F ![c, s, 0]) (preimage F ![s, -c, 0]) (preimage F (negBasis 2)) := by
    obtain ⟨i, hi⟩ := hmem (false, true, false)
    refine ⟨i, ?_⟩
    have hvi := hv i
    have hu : upper i = false := by simpa [pat] using congrArg Prod.fst hi
    have h0 : b0f i = true := by
      have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.fst h
    have h1 : b1f i = false := by
      have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.snd h
    simpa [hu, h0, h1, ref_lower_tf c s] using hvi
  obtain ⟨iU, hU⟩ := hstd
  obtain ⟨iL, hL⟩ := hlow
  obtain ⟨kL, hkL⟩ := hL.2.1
  rcases lt_trichotomy 0 c with hc0 | hc0 | hc0
  · rcases lt_trichotomy 0 s with hs0 | hs0 | hs0
    · obtain ⟨k0, hk0⟩ := hU.2.1
      obtain ⟨k1, hk1⟩ := hU.2.2.1
      have hkne : k0 ≠ k1 := by
        intro h
        have h1 : (P.triangles iU).v k0 = preimage F (basisVec 1) := by simpa [h] using hk1
        have hpre : preimage F (basisVec 0) = preimage F (basisVec 1) := hk0.symm.trans h1
        have : basisVec 0 = basisVec 1 := by simpa [pull_preimage] using congrArg (pullVertex F) hpre
        have hc0' := congr_fun this 0
        simp [basisVec] at hc0'
      have hedge : OnOpenEdge (pullTri F (P.triangles iU)) ![c, s, 0] := by
        refine ⟨k0, k1, hkne, c, s, hc0, hs0, hcs, ?_⟩
        intro t
        have h0 : (pullTri F (P.triangles iU)).v k0 = basisVec 0 := by
          simpa [pullTri, pull_preimage] using congrArg (pullVertex F) hk0
        have h1 : (pullTri F (P.triangles iU)).v k1 = basisVec 1 := by
          simpa [pullTri, pull_preimage] using congrArg (pullVertex F) hk1
        fin_cases t <;> simp [h0, h1, basisVec, Matrix.vecHead, Matrix.vecTail]
      exact hcc iL iU kL (by simpa [hkL] using onOpenEdge_of_pull F hedge)
    · exact absurd hs0.symm hs
    · let a : ℝ := -s
      have ha : 0 < a := by unfold a; linarith
      have hsq : c ^ 2 + a ^ 2 = 1 := by simp only [a, neg_sq, hcs]
      have hse : ∃ i, HasVertices (P.triangles i)
          (preimage F (basisVec 0)) (preimage F (basisVec 2)) (preimage F (negBasis 1)) := by
        obtain ⟨i, hi⟩ := hmem (true, true, false)
        refine ⟨i, ?_⟩
        have hvi := hv i
        have hu : upper i = true := by simpa [pat] using congrArg Prod.fst hi
        have h0 : b0f i = true := by
          have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.fst h
        have h1 : b1f i = false := by
          have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.snd h
        simpa [hu, h0, h1, ref_se c s] using hvi
      obtain ⟨iS, hS⟩ := hse
      obtain ⟨k0, hk0⟩ := hS.2.1
      obtain ⟨k1, hk1⟩ := hS.2.2.2
      have hkne : k0 ≠ k1 := by
        intro h
        have h1 : (P.triangles iS).v k0 = preimage F (negBasis 1) := by simpa [h] using hk1
        have hpre : preimage F (basisVec 0) = preimage F (negBasis 1) := hk0.symm.trans h1
        have : basisVec 0 = negBasis 1 := by simpa [pull_preimage] using congrArg (pullVertex F) hpre
        have hc0' := congr_fun this 0
        simp [basisVec, negBasis] at hc0'
      have hedge : OnOpenEdge (pullTri F (P.triangles iS)) ![c, s, 0] := by
        refine ⟨k0, k1, hkne, c, a, hc0, ha, hsq, ?_⟩
        intro t
        have h0 : (pullTri F (P.triangles iS)).v k0 = basisVec 0 := by
          simpa [pullTri, pull_preimage] using congrArg (pullVertex F) hk0
        have h1 : (pullTri F (P.triangles iS)).v k1 = negBasis 1 := by
          simpa [pullTri, pull_preimage] using congrArg (pullVertex F) hk1
        fin_cases t <;>
          simp [h0, h1, a, basisVec, negBasis, Matrix.vecHead, Matrix.vecTail]
      exact hcc iL iS kL (by simpa [hkL] using onOpenEdge_of_pull F hedge)
  · exact absurd hc0.symm hc
  · rcases lt_trichotomy 0 s with hs0 | hs0 | hs0
    · let a : ℝ := -c
      have ha : 0 < a := by unfold a; linarith
      have hsq : a ^ 2 + s ^ 2 = 1 := by simp only [a, neg_sq, hcs]
      have hwest : ∃ i, HasVertices (P.triangles i)
          (preimage F (negBasis 0)) (preimage F (basisVec 2)) (preimage F (basisVec 1)) := by
        obtain ⟨i, hi⟩ := hmem (true, false, true)
        refine ⟨i, ?_⟩
        have hvi := hv i
        have hu : upper i = true := by simpa [pat] using congrArg Prod.fst hi
        have h0 : b0f i = false := by
          have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.fst h
        have h1 : b1f i = true := by
          have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.snd h
        simpa [hu, h0, h1, ref_west c s] using hvi
      obtain ⟨iW, hW⟩ := hwest
      obtain ⟨k0, hk0⟩ := hW.2.1
      obtain ⟨k1, hk1⟩ := hW.2.2.2
      have hkne : k0 ≠ k1 := by
        intro h
        have h1 : (P.triangles iW).v k0 = preimage F (basisVec 1) := by simpa [h] using hk1
        have hpre : preimage F (negBasis 0) = preimage F (basisVec 1) := hk0.symm.trans h1
        have : negBasis 0 = basisVec 1 := by simpa [pull_preimage] using congrArg (pullVertex F) hpre
        have hc0' := congr_fun this 1
        simp [basisVec, negBasis] at hc0'
      have hedge : OnOpenEdge (pullTri F (P.triangles iW)) ![c, s, 0] := by
        refine ⟨k0, k1, hkne, a, s, ha, hs0, hsq, ?_⟩
        intro t
        have h0 : (pullTri F (P.triangles iW)).v k0 = negBasis 0 := by
          simpa [pullTri, pull_preimage] using congrArg (pullVertex F) hk0
        have h1 : (pullTri F (P.triangles iW)).v k1 = basisVec 1 := by
          simpa [pullTri, pull_preimage] using congrArg (pullVertex F) hk1
        fin_cases t <;>
          simp [h0, h1, a, basisVec, negBasis, Matrix.vecHead, Matrix.vecTail]
      exact hcc iL iW kL (by simpa [hkL] using onOpenEdge_of_pull F hedge)
    · exact absurd hs0.symm hs
    · let a : ℝ := -c
      let b : ℝ := -s
      have ha : 0 < a := by unfold a; linarith
      have hb : 0 < b := by unfold b; linarith
      have hsq : a ^ 2 + b ^ 2 = 1 := by simp only [a, b, neg_sq, hcs]
      have hsw : ∃ i, HasVertices (P.triangles i)
          (preimage F (negBasis 0)) (preimage F (negBasis 1)) (preimage F (basisVec 2)) := by
        obtain ⟨i, hi⟩ := hmem (true, false, false)
        refine ⟨i, ?_⟩
        have hvi := hv i
        have hu : upper i = true := by simpa [pat] using congrArg Prod.fst hi
        have h0 : b0f i = false := by
          have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.fst h
        have h1 : b1f i = false := by
          have h := congrArg Prod.snd hi; simpa [pat] using congrArg Prod.snd h
        simpa [hu, h0, h1, ref_sw c s] using hvi
      obtain ⟨iW, hW⟩ := hsw
      obtain ⟨k0, hk0⟩ := hW.2.1
      obtain ⟨k1, hk1⟩ := hW.2.2.1
      have hkne : k0 ≠ k1 := by
        intro h
        have h1 : (P.triangles iW).v k0 = preimage F (negBasis 1) := by simpa [h] using hk1
        have hpre : preimage F (negBasis 0) = preimage F (negBasis 1) := hk0.symm.trans h1
        have : negBasis 0 = negBasis 1 := by simpa [pull_preimage] using congrArg (pullVertex F) hpre
        have hc0' := congr_fun this 0
        simp [negBasis, basisVec] at hc0'
      have hedge : OnOpenEdge (pullTri F (P.triangles iW)) ![c, s, 0] := by
        refine ⟨k0, k1, hkne, a, b, ha, hb, hsq, ?_⟩
        intro t
        have h0 : (pullTri F (P.triangles iW)).v k0 = negBasis 0 := by
          simpa [pullTri, pull_preimage] using congrArg (pullVertex F) hk0
        have h1 : (pullTri F (P.triangles iW)).v k1 = negBasis 1 := by
          simpa [pullTri, pull_preimage] using congrArg (pullVertex F) hk1
        fin_cases t <;>
          simp [h0, h1, a, b, basisVec, negBasis, Matrix.vecHead, Matrix.vecTail]
      exact hcc iL iW kL (by simpa [hkL] using onOpenEdge_of_pull F hedge)

lemma ref_upper_oct {c s : ℝ} {b0 b1 : Bool} {T : SphericalTriangle}
    (h : HasVertices T (refVertex c s true b0 b1 0) (refVertex c s true b0 b1 1)
      (refVertex c s true b0 b1 2)) :
    HasVertices T (octV b0 b1 true 0) (octV b0 b1 true 1) (octV b0 b1 true 2) := by
  simpa [refVertex] using h

lemma ref_lower_oct_c1 {b0 b1 : Bool} {T : SphericalTriangle}
    (h : HasVertices T (refVertex 1 0 false b0 b1 0) (refVertex 1 0 false b0 b1 1)
      (refVertex 1 0 false b0 b1 2)) :
    ∃ b0' b1' b2', HasVertices T (octV b0' b1' b2' 0) (octV b0' b1' b2' 1)
      (octV b0' b1' b2' 2) := by
  cases b0 <;> cases b1
  · exact ⟨false, false, false, by
      simpa [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] using h⟩
  · exact ⟨false, true, false, by
      simpa [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] using h⟩
  · exact ⟨true, false, false, by
      simpa [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] using h⟩
  · exact ⟨true, true, false, by
      simpa [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] using h⟩

lemma ref_lower_oct_cm1 {b0 b1 : Bool} {T : SphericalTriangle}
    (h : HasVertices T (refVertex (-1) 0 false b0 b1 0) (refVertex (-1) 0 false b0 b1 1)
      (refVertex (-1) 0 false b0 b1 2)) :
    ∃ b0' b1' b2', HasVertices T (octV b0' b1' b2' 0) (octV b0' b1' b2' 1)
      (octV b0' b1' b2' 2) := by
  cases b0 <;> cases b1
  · exact ⟨true, true, false, by
      simpa [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] using h⟩
  · exact ⟨true, false, false, by
      simpa [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] using h⟩
  · exact ⟨false, true, false, by
      simpa [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] using h⟩
  · exact ⟨false, false, false, by
      simpa [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail] using h⟩

lemma ref_lower_oct_s1 {b0 b1 : Bool} {T : SphericalTriangle}
    (h : HasVertices T (refVertex 0 1 false b0 b1 0) (refVertex 0 1 false b0 b1 1)
      (refVertex 0 1 false b0 b1 2)) :
    ∃ b0' b1' b2', HasVertices T (octV b0' b1' b2' 0) (octV b0' b1' b2' 1)
      (octV b0' b1' b2' 2) := by
  cases b0 <;> cases b1
  · have e0 : octV true false false 0 = refVertex 0 1 false false false 2 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e1 : octV true false false 1 = refVertex 0 1 false false false 0 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e2 : octV true false false 2 = refVertex 0 1 false false false 1 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    exact ⟨true, false, false, hasVertices_perm h
      (Or.inr (Or.inr e0)) (Or.inl e1) (Or.inr (Or.inl e2))
      (Or.inr (Or.inl e1.symm)) (Or.inr (Or.inr e2.symm)) (Or.inl e0.symm)⟩
  · have e0 : octV false false false 0 = refVertex 0 1 false false true 1 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e1 : octV false false false 1 = refVertex 0 1 false false true 2 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e2 : octV false false false 2 = refVertex 0 1 false false true 0 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    exact ⟨false, false, false, hasVertices_perm h
      (Or.inr (Or.inl e0)) (Or.inr (Or.inr e1)) (Or.inl e2)
      (Or.inr (Or.inr e2.symm)) (Or.inl e0.symm) (Or.inr (Or.inl e1.symm))⟩
  · have e0 : octV true true false 0 = refVertex 0 1 false true false 1 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e1 : octV true true false 1 = refVertex 0 1 false true false 2 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e2 : octV true true false 2 = refVertex 0 1 false true false 0 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    exact ⟨true, true, false, hasVertices_perm h
      (Or.inr (Or.inl e0)) (Or.inr (Or.inr e1)) (Or.inl e2)
      (Or.inr (Or.inr e2.symm)) (Or.inl e0.symm) (Or.inr (Or.inl e1.symm))⟩
  · have e0 : octV false true false 0 = refVertex 0 1 false true true 2 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e1 : octV false true false 1 = refVertex 0 1 false true true 0 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e2 : octV false true false 2 = refVertex 0 1 false true true 1 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    exact ⟨false, true, false, hasVertices_perm h
      (Or.inr (Or.inr e0)) (Or.inl e1) (Or.inr (Or.inl e2))
      (Or.inr (Or.inl e1.symm)) (Or.inr (Or.inr e2.symm)) (Or.inl e0.symm)⟩

lemma ref_lower_oct_sm1 {b0 b1 : Bool} {T : SphericalTriangle}
    (h : HasVertices T (refVertex 0 (-1) false b0 b1 0) (refVertex 0 (-1) false b0 b1 1)
      (refVertex 0 (-1) false b0 b1 2)) :
    ∃ b0' b1' b2', HasVertices T (octV b0' b1' b2' 0) (octV b0' b1' b2' 1)
      (octV b0' b1' b2' 2) := by
  cases b0 <;> cases b1
  · have e0 : octV false true false 0 = refVertex 0 (-1) false false false 2 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e1 : octV false true false 1 = refVertex 0 (-1) false false false 0 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e2 : octV false true false 2 = refVertex 0 (-1) false false false 1 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    exact ⟨false, true, false, hasVertices_perm h
      (Or.inr (Or.inr e0)) (Or.inl e1) (Or.inr (Or.inl e2))
      (Or.inr (Or.inl e1.symm)) (Or.inr (Or.inr e2.symm)) (Or.inl e0.symm)⟩
  · have e0 : octV true true false 0 = refVertex 0 (-1) false false true 1 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e1 : octV true true false 1 = refVertex 0 (-1) false false true 2 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e2 : octV true true false 2 = refVertex 0 (-1) false false true 0 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    exact ⟨true, true, false, hasVertices_perm h
      (Or.inr (Or.inl e0)) (Or.inr (Or.inr e1)) (Or.inl e2)
      (Or.inr (Or.inr e2.symm)) (Or.inl e0.symm) (Or.inr (Or.inl e1.symm))⟩
  · have e0 : octV false false false 0 = refVertex 0 (-1) false true false 1 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e1 : octV false false false 1 = refVertex 0 (-1) false true false 2 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e2 : octV false false false 2 = refVertex 0 (-1) false true false 0 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    exact ⟨false, false, false, hasVertices_perm h
      (Or.inr (Or.inl e0)) (Or.inr (Or.inr e1)) (Or.inl e2)
      (Or.inr (Or.inr e2.symm)) (Or.inl e0.symm) (Or.inr (Or.inl e1.symm))⟩
  · have e0 : octV true false false 0 = refVertex 0 (-1) false true true 2 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e1 : octV true false false 1 = refVertex 0 (-1) false true true 0 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    have e2 : octV true false false 2 = refVertex 0 (-1) false true true 1 := by
      simp [refVertex, octV, sg, negBasis, basisVec, Matrix.vecHead, Matrix.vecTail]
    exact ⟨true, false, false, hasVertices_perm h
      (Or.inr (Or.inr e0)) (Or.inl e1) (Or.inr (Or.inl e2))
      (Or.inr (Or.inl e1.symm)) (Or.inr (Or.inr e2.symm)) (Or.inl e0.symm)⟩

theorem n8_corner_to_corner_octahedron (P : EightTrianglePacking 0)
    (hcc : CornerToCorner P) :
    ∃ F : ONBFrame, ∀ i, ∃ b0 b1 b2 : Bool,
      HasVertices (P.triangles i)
        (preimage F (octV b0 b1 b2 0))
        (preimage F (octV b0 b1 b2 1))
        (preimage F (octV b0 b1 b2 2)) := by
  obtain ⟨F, c, s, hcs, hall⟩ := n8_classification P
  have haxis : c = 0 ∨ s = 0 := by
    by_contra h
    push_neg at h
    exact twist_not_corner P hcc F hcs hall h.1 h.2
  refine ⟨F, ?_⟩
  intro i
  obtain ⟨upper, b0, b1, hv⟩ := hall i
  cases upper
  · rcases haxis with hc | hs
    · have hs1 : s ^ 2 = 1 := by nlinarith [hcs, hc]
      rcases (sq_eq_one_iff).mp hs1 with hs' | hs'
      · have hpull := hasVertices_pull F hv
        have hv' : HasVertices (pullTri F (P.triangles i))
            (refVertex 0 1 false b0 b1 0) (refVertex 0 1 false b0 b1 1)
            (refVertex 0 1 false b0 b1 2) := by
          simpa [pullTri, pull_preimage, hc, hs'] using hpull
        obtain ⟨b0', b1', b2', hoct⟩ := ref_lower_oct_s1 hv'
        exact ⟨b0', b1', b2', hasVertices_of_pull F hoct⟩
      · have hpull := hasVertices_pull F hv
        have hv' : HasVertices (pullTri F (P.triangles i))
            (refVertex 0 (-1) false b0 b1 0) (refVertex 0 (-1) false b0 b1 1)
            (refVertex 0 (-1) false b0 b1 2) := by
          simpa [pullTri, pull_preimage, hc, hs'] using hpull
        obtain ⟨b0', b1', b2', hoct⟩ := ref_lower_oct_sm1 hv'
        exact ⟨b0', b1', b2', hasVertices_of_pull F hoct⟩
    · have hc1 : c ^ 2 = 1 := by nlinarith [hcs, hs]
      rcases (sq_eq_one_iff).mp hc1 with hc' | hc'
      · have hpull := hasVertices_pull F hv
        have hv' : HasVertices (pullTri F (P.triangles i))
            (refVertex 1 0 false b0 b1 0) (refVertex 1 0 false b0 b1 1)
            (refVertex 1 0 false b0 b1 2) := by
          simpa [pullTri, pull_preimage, hc', hs] using hpull
        obtain ⟨b0', b1', b2', hoct⟩ := ref_lower_oct_c1 hv'
        exact ⟨b0', b1', b2', hasVertices_of_pull F hoct⟩
      · have hpull := hasVertices_pull F hv
        have hv' : HasVertices (pullTri F (P.triangles i))
            (refVertex (-1) 0 false b0 b1 0) (refVertex (-1) 0 false b0 b1 1)
            (refVertex (-1) 0 false b0 b1 2) := by
          simpa [pullTri, pull_preimage, hc', hs] using hpull
        obtain ⟨b0', b1', b2', hoct⟩ := ref_lower_oct_cm1 hv'
        exact ⟨b0', b1', b2', hasVertices_of_pull F hoct⟩
  · have hpull := hasVertices_pull F hv
    have hv' : HasVertices (pullTri F (P.triangles i))
        (refVertex c s true b0 b1 0) (refVertex c s true b0 b1 1)
        (refVertex c s true b0 b1 2) := by
      simpa [pullTri, pull_preimage] using hpull
    exact ⟨b0, b1, true, hasVertices_of_pull F (ref_upper_oct hv')⟩

end N8

end

end SphereTriangles
