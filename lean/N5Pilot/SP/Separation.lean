/-
Separation of interior-disjoint triangles and the centre-distance bound t ≥ 2r.

The first part (open cones, `exists_separating_unit_normal`) is copied from sphere-packing main 2325e8b,
lean/SphereTriangles/SeparationBound.lean (imports renamed; `dot_self_nonneg'` taken from `N5Pinning`).
New here: `sumdot_sq_ge` (a unit normal with all three vertices of an equilateral (-1/8) triangle on one closed side
meets the vertex sum with `(n · Σv)² ≥ 27/28`) and `vsum_dot_le` (two interior-disjoint such triangles have
`Σv₁ · Σv₂ ≤ 9/28`, i.e. centre cosine `≤ 1/7 = cos 2r` with `r = arccos (2/√7)` the inradius).
-/
import N5Pilot.SP.N5Pinning
import Mathlib.Analysis.LocallyConvex.Separation

namespace SphereTriangles

open SphericalTriangle

noncomputable section

/-- Open convex cone over a spherical triangle. -/
def openCone (T : SphericalTriangle) : Set Vec3 :=
  {x | ∀ k : Fin 3, 0 < dot (T.edgeNormal k) x}

lemma dot_smul_right' (t : ℝ) (u x : Vec3) : dot u (t • x) = t * dot u x := by
  unfold dot; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma dot_add_right' (u x y : Vec3) : dot u (x + y) = dot u x + dot u y := by
  unfold dot; simp only [Pi.add_apply]; ring

lemma dot_smul_left' (t : ℝ) (u x : Vec3) : dot (t • u) x = t * dot u x := by
  unfold dot; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma continuous_dot_left (n : Vec3) : Continuous fun x : Vec3 => dot n x := by
  unfold dot; fun_prop

lemma openCone_isOpen (T : SphericalTriangle) : IsOpen (openCone T) := by
  have : openCone T = ⋂ k : Fin 3, {x | 0 < dot (T.edgeNormal k) x} := by
    ext x; simp [openCone]
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_dot_left _)

lemma openCone_convex (T : SphericalTriangle) : Convex ℝ (openCone T) := by
  intro x hx y hy a b ha hb hab k
  rw [dot_add_right', dot_smul_right', dot_smul_right']
  have hp := hx k
  have hq := hy k
  have hm : 0 < min (dot (T.edgeNormal k) x) (dot (T.edgeNormal k) y) := lt_min hp hq
  nlinarith [mul_nonneg ha (sub_nonneg.2 (min_le_left (dot (T.edgeNormal k) x)
      (dot (T.edgeNormal k) y))),
    mul_nonneg hb (sub_nonneg.2 (min_le_right (dot (T.edgeNormal k) x)
      (dot (T.edgeNormal k) y)))]

lemma openCone_smul (T : SphericalTriangle) {x : Vec3} (hx : x ∈ openCone T) {t : ℝ}
    (ht : 0 < t) : t • x ∈ openCone T := by
  intro k; rw [dot_smul_right']; exact mul_pos ht (hx k)

/-- Rescaling a cone point to the unit sphere lands in the open interior. -/
lemma openCone_normalize (T : SphericalTriangle) {x : Vec3} (hx : x ∈ openCone T) :
    (Real.sqrt (dot x x))⁻¹ • x ∈ T.openInterior := by
  have hx0 : dot x x ≠ 0 := by
    intro h0
    have hz : x = 0 := by
      unfold dot at h0
      have h0' : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h1' : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h2' : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      ext i; fin_cases i <;> simp [h0', h1', h2']
    have := hx 0
    simp [hz, dot] at this
  have hpos : 0 < dot x x := lt_of_le_of_ne (dot_self_nonneg' x) (Ne.symm hx0)
  have hr : 0 < Real.sqrt (dot x x) := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt (dot x x) ^ 2 = dot x x := Real.sq_sqrt hpos.le
  refine ⟨?_, ?_⟩
  · show dot _ _ = 1
    rw [dot_smul_left', dot_smul_right']
    field_simp
    linarith [hsq]  -- PORT: newer field_simp leaves `dot x x = √(dot x x) ^ 2`
  · intro k
    rw [dot_smul_right']
    exact mul_pos (inv_pos.2 hr) (hx k)

lemma openCone_disjoint {T₁ T₂ : SphericalTriangle} (h : DisjointInteriors T₁ T₂) :
    Disjoint (openCone T₁) (openCone T₂) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  exact Set.disjoint_left.1 h (openCone_normalize T₁ h1) (openCone_normalize T₂ h2)

/-- Edge normals pair with vertices as `det` or `0`; in particular nonnegatively. -/
lemma edgeNormal_dot_vertex_nonneg (T : SphericalTriangle) (m k : Fin 3) :
    0 ≤ dot (T.edgeNormal m) (T.v k) := by
  have hD := T.pos_oriented
  unfold det3 at hD
  fin_cases m <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, edgeNormal_zero, edgeNormal_one,
      edgeNormal_two] <;>
    · unfold dot cross at *
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] at *
      first
        | (apply le_of_eq; ring1)
        | linarith [hD]

lemma edgeNormal_dot_vertexSum_pos (T : SphericalTriangle) (m : Fin 3) :
    0 < dot (T.edgeNormal m) (T.v 0 + T.v 1 + T.v 2) := by
  have hD := T.pos_oriented
  unfold det3 at hD
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, edgeNormal_zero, edgeNormal_one,
      edgeNormal_two] <;>
    · unfold dot cross at *
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Pi.add_apply] at *
      nlinarith

lemma vertex_add_smul_mem_openCone (T : SphericalTriangle) (k : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    T.v k + ε • (T.v 0 + T.v 1 + T.v 2) ∈ openCone T := by
  intro m
  rw [dot_add_right', dot_smul_right']
  have := edgeNormal_dot_vertex_nonneg T m k
  have := edgeNormal_dot_vertexSum_pos T m
  nlinarith

/-- A continuous linear functional on ℝ³ is a dot product. -/
lemma clm_eq_dot (f : Vec3 →L[ℝ] ℝ) (x : Vec3) :
    f x = dot (fun i => f (Pi.single i 1)) x := by
  have hx : x = x 0 • (Pi.single 0 1 : Vec3) + x 1 • (Pi.single 1 1 : Vec3) +
      x 2 • (Pi.single 2 1 : Vec3) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul]
  unfold dot; ring

/-- If `g(v) + ε s ≤ 0` for every `ε > 0` then `g(v) ≤ 0`. -/
lemma le_zero_of_forall_eps {a s : ℝ} (h : ∀ ε : ℝ, 0 < ε → a + ε * s ≤ 0) : a ≤ 0 := by
  by_contra ha
  push_neg at ha
  have hpos : 0 < a / (2 * (|s| + 1)) := by positivity
  have := h _ hpos
  have hs : -|s| ≤ s := neg_abs_le s
  have h1 : a / (2 * (|s| + 1)) * s ≥ -(a / (2 * (|s| + 1)) * |s|) := by nlinarith
  have h2 : a / (2 * (|s| + 1)) * |s| ≤ a / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg s]
  linarith

/-- **Great-circle separation**: triangles with disjoint open interiors are separated by
    a plane through the origin with unit normal `u`. -/
theorem exists_separating_unit_normal {T₁ T₂ : SphericalTriangle}
    (h : DisjointInteriors T₁ T₂) :
    ∃ u : Vec3, dot u u = 1 ∧ (∀ k : Fin 3, 0 ≤ dot u (T₁.v k)) ∧
      (∀ k : Fin 3, dot u (T₂.v k) ≤ 0) := by
  obtain ⟨f, c, hf1, hf2⟩ := geometric_hahn_banach_open_open (openCone_convex T₁)
    (openCone_isOpen T₁) (openCone_convex T₂) (openCone_isOpen T₂) (openCone_disjoint h)
  -- f ≤ 0 on cone 1, f ≥ 0 on cone 2 (cones are scale invariant)
  have hA : ∀ a ∈ openCone T₁, f a ≤ 0 := by
    intro a ha; by_contra hpos; push_neg at hpos
    have hm := hf1 _ (openCone_smul T₁ ha (t := (|c| + 1) / f a) (by positivity))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos)] at hm
    linarith [le_abs_self c]
  have hB : ∀ b ∈ openCone T₂, 0 ≤ f b := by
    intro b hb; by_contra hneg; push_neg at hneg
    have hm := hf2 _ (openCone_smul T₂ hb (t := (|c| + 1) / (-f b)) (by
      have : 0 < -f b := by linarith
      positivity))
    have hfb : f b ≠ 0 := by linarith
    have key : (|c| + 1) / -f b * f b = -(|c| + 1) := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hfb]
    rw [map_smul, smul_eq_mul, key] at hm
    linarith [neg_abs_le c]
  have hV1 : ∀ k, f (T₁.v k) ≤ 0 := fun k =>
    le_zero_of_forall_eps fun ε hε => by
      have := hA _ (vertex_add_smul_mem_openCone T₁ k hε)
      rwa [map_add, map_smul, smul_eq_mul] at this
  have hV2 : ∀ k, 0 ≤ f (T₂.v k) := fun k => by
    have := le_zero_of_forall_eps (a := -f (T₂.v k)) (s := -f (T₂.v 0 + T₂.v 1 + T₂.v 2))
      fun ε hε => by
        have := hB _ (vertex_add_smul_mem_openCone T₂ k hε)
        rw [map_add, map_smul, smul_eq_mul] at this
        linarith
    linarith
  set w : Vec3 := fun i => f (Pi.single i 1) with hw
  have hw0 : 0 < dot w w := by
    rcases lt_or_eq_of_le (dot_self_nonneg' w) with hlt | heq
    · exact hlt
    · exfalso
      have hz : ∀ x, f x = 0 := by
        intro x
        rw [clm_eq_dot]
        unfold dot at heq ⊢
        have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
        have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
        have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
        rw [← hw]; simp [h0, h1, h2]
      have ha := hf1 _ (vertex_add_smul_mem_openCone T₁ 0 one_pos)
      have hb := hf2 _ (vertex_add_smul_mem_openCone T₂ 0 one_pos)
      rw [hz] at ha hb; linarith
  set r := Real.sqrt (dot w w)
  have hr : 0 < r := Real.sqrt_pos.2 hw0
  have hsq : r ^ 2 = dot w w := Real.sq_sqrt hw0.le
  refine ⟨(-r⁻¹) • w, ?_, ?_, ?_⟩
  · rw [dot_smul_left', dot_smul_right']; field_simp; linarith
  · intro k
    rw [dot_smul_left', ← clm_eq_dot]
    have := hV1 k
    have : 0 < r⁻¹ := inv_pos.2 hr
    nlinarith
  · intro k
    rw [dot_smul_left', ← clm_eq_dot]
    have := hV2 k
    have : 0 < r⁻¹ := inv_pos.2 hr
    nlinarith


/-! ### New: the centre-distance bound -/

lemma gram_n (n a b c : Vec3) :
    det3 a b c ^ 2 * dot n n =
      dot n a ^ 2 * (dot b b * dot c c - dot b c ^ 2) + dot n b ^ 2 * (dot c c * dot a a - dot c a ^ 2)
      + dot n c ^ 2 * (dot a a * dot b b - dot a b ^ 2)
      + 2 * dot n a * dot n b * (dot b c * dot c a - dot a b * dot c c)
      + 2 * dot n b * dot n c * (dot c a * dot a b - dot b c * dot a a)
      + 2 * dot n c * dot n a * (dot a b * dot b c - dot c a * dot b b) := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma det3_sq_dots (a b c : Vec3) :
    det3 a b c ^ 2 = dot a a * dot b b * dot c c + 2 * dot a b * dot b c * dot c a
      - dot a a * dot b c ^ 2 - dot b b * dot c a ^ 2 - dot c c * dot a b ^ 2 := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- the vertex sum -/
def vs (T : SphericalTriangle) : Vec3 := T.v 0 + T.v 1 + T.v 2

lemma dot_vs (n : Vec3) (T : SphericalTriangle) : dot n (vs T) = dot n (T.v 0) + dot n (T.v 1) + dot n (T.v 2) := by
  unfold vs; rw [dot_add_right', dot_add_right']

lemma vs_sq {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos (-1 / 8)) : dot (vs T) (vs T) = 9 / 4 := by
  obtain ⟨h01, h12, h20⟩ := hT
  have u0 := T.unit_vertices 0; have u1 := T.unit_vertices 1; have u2 := T.unit_vertices 2
  unfold vs dot at *
  simp only [Pi.add_apply] at *
  nlinarith [h01, h12, h20, u0, u1, u2]

/-- a unit normal with the three vertices on its closed positive side: `(n · Σv)² ≥ 27/28` -/
theorem sumdot_sq_ge {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos (-1 / 8)) {n : Vec3}
    (hn : dot n n = 1) (h : ∀ k : Fin 3, 0 ≤ dot n (T.v k)) :
    27 / 28 ≤ dot n (vs T) ^ 2 ∧ 0 ≤ dot n (vs T) := by
  obtain ⟨h01, h12, h20⟩ := hT
  have u0 := T.unit_vertices 0; have u1 := T.unit_vertices 1; have u2 := T.unit_vertices 2
  have hg := gram_n n (T.v 0) (T.v 1) (T.v 2)
  have hd := det3_sq_dots (T.v 0) (T.v 1) (T.v 2)
  rw [hd, hn, u0, u1, u2, h01, h12, h20] at hg
  rw [dot_vs]
  have b0 := h 0; have b1 := h 1; have b2 := h 2
  set x := dot n (T.v 0); set y := dot n (T.v 1); set z := dot n (T.v 2)
  constructor
  · nlinarith [mul_nonneg b0 b1, mul_nonneg b1 b2, mul_nonneg b2 b0]
  · linarith

lemma dot_neg_left (n x : Vec3) : dot ((-1 : ℝ) • n) x = - dot n x := by rw [dot_smul_left']; ring

/-- **Centre separation.** Two interior-disjoint equilateral (-1/8) triangles have vertex sums with
`Σv₁ · Σv₂ ≤ 9/28`, i.e. unit centres `c = (2/3) Σv` with `c₁ · c₂ ≤ 1/7`. -/
theorem vs_dot_le {T₁ T₂ : SphericalTriangle} (h1 : T₁.IsEquilateralWithEdgeCos (-1 / 8))
    (h2 : T₂.IsEquilateralWithEdgeCos (-1 / 8)) (hd : DisjointInteriors T₁ T₂) :
    dot (vs T₁) (vs T₂) ≤ 9 / 28 := by
  obtain ⟨u, hu, hp, hm⟩ := exists_separating_unit_normal hd
  obtain ⟨a2, a0⟩ := sumdot_sq_ge h1 hu hp
  have hu' : dot ((-1 : ℝ) • u) ((-1 : ℝ) • u) = 1 := by rw [dot_neg_left, dot_smul_right']; linarith
  obtain ⟨b2, b0⟩ := sumdot_sq_ge h2 hu' (fun k => by rw [dot_neg_left]; linarith [hm k])
  rw [dot_neg_left] at b2 b0
  have s1 := vs_sq h1; have s2 := vs_sq h2
  set a := dot u (vs T₁); set b := dot u (vs T₂)
  have key : 0 ≤ dot (vs T₁) (vs T₁) + dot (vs T₂) (vs T₂) - 2 * dot (vs T₁) (vs T₂)
      - 2 * (a - b) * (a - b) + (a - b) ^ 2 * dot u u := by
    have e : dot (vs T₁) (vs T₁) + dot (vs T₂) (vs T₂) - 2 * dot (vs T₁) (vs T₂)
        - 2 * (a - b) * (a - b) + (a - b) ^ 2 * dot u u =
        (vs T₁ 0 - vs T₂ 0 - (a - b) * u 0) ^ 2 + (vs T₁ 1 - vs T₂ 1 - (a - b) * u 1) ^ 2
          + (vs T₁ 2 - vs T₂ 2 - (a - b) * u 2) ^ 2 := by
      simp only [a, b]; unfold dot; ring
    rw [e]; positivity
  rw [s1, s2, hu] at key
  have hab : 27 / 28 ≤ a * (-b) := by nlinarith [mul_nonneg a0 b0]
  nlinarith

end

end SphereTriangles

#print axioms SphereTriangles.vs_dot_le
