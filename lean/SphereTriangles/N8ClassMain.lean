/-
Classification of an optimal eight-triangle packing as a twisted octahedron.
-/
import SphereTriangles.N8Done

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

/-- Upper coordinate octants, or lower coordinate octants rotated about `e₂`. -/
def refVertex (c s : ℝ) (upper : Bool) (b0 b1 : Bool) : Fin 3 → Vec3 :=
  if upper then octV b0 b1 true
  else fun k =>
    ![c * (octV b0 b1 false k) 0 - s * (octV b0 b1 false k) 1,
      s * (octV b0 b1 false k) 0 + c * (octV b0 b1 false k) 1,
      (octV b0 b1 false k) 2]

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
    rw [Finset.card_insert_of_not_mem ha, Finset.card_insert_of_not_mem hb,
      Finset.card_insert_of_not_mem hc, Finset.card_insert_of_not_mem hd,
      Finset.card_insert_of_not_mem he, Finset.card_singleton]
  have hfil : Finset.univ.filter (fun i : Fin 8 =>
        i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e ∧ i ≠ f) =
      Finset.univ \ ({a, b, c, d, e, f} : Finset (Fin 8)) := by
    ext i
    simp [Finset.mem_sdiff]
  have hdiff : (Finset.univ \ ({a, b, c, d, e, f} : Finset (Fin 8))).card =
      Finset.univ.card - ({a, b, c, d, e, f} : Finset (Fin 8)).card :=
    Finset.card_sdiff (Finset.subset_univ _)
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
    rw [Finset.card_insert_of_not_mem h1, Finset.card_insert_of_not_mem h2, Finset.card_singleton]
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
  simpa [negBasis, preimage_basis F] using preimage_neg F (basisVec 1)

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
    rw [Finset.card_insert_of_not_mem ha, Finset.card_insert_of_not_mem hb,
      Finset.card_insert_of_not_mem hc, Finset.card_insert_of_not_mem hd,
      Finset.card_insert_of_not_mem he, Finset.card_insert_of_not_mem hf,
      Finset.card_insert_of_not_mem hg, Finset.card_singleton]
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

end N8

end

end SphereTriangles
