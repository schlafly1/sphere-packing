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


end N8

end

end SphereTriangles
