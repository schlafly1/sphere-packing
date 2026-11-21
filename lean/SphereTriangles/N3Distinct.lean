/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Class I and Class II optimal N = 3 packings are not congruent.

  `classI_not_map_classII`: there is no map `Q : ℝ³ → ℝ³` at all (in particular no isometry)
  and relabelling `r` sending every vertex of Class I triangle `i` to a vertex of Class II
  triangle `i + r`. Invariant: all three Class I triangles share the vertex V₀, but the
  Class II triangles F₀⁺ and F₂⁻ have no common vertex.
-/
module

public import SphereTriangles.N3Classify
public meta import SphereTriangles.N3Classify


@[expose] public section

namespace SphereTriangles

lemma F0_F2minus_disjoint (k k' : Fin 3) : F0_plus.v k ≠ F2_minus.v k' := by
  intro h
  have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2
  have hs := sq3_pos
  match k, k' with
  | 0, 0 => simp [f00, m0, v_Tet0, v_W0] at e0; linarith
  | 0, 1 => simp [f00, m1, v_Tet0, v_W1] at e1; linarith
  | 0, 2 => simp [f00, m2, v_Tet0, v_W2] at e2; linarith
  | 1, 0 => simp [f01, m0, v_Tet1, v_W0] at e0; linarith
  | 1, 1 => simp [f01, m1, v_Tet1, v_W1] at e0; linarith
  | 1, 2 => simp [f01, m2, v_Tet1, v_W2] at e2; linarith
  | 2, 0 => simp [f02, m0, v_Tet2, v_W0] at e1; linarith
  | 2, 1 => simp [f02, m1, v_Tet2, v_W1] at e0; linarith
  | 2, 2 => simp [f02, m2, v_Tet2, v_W2] at e2; linarith

/-- **Class I ≇ Class II.** -/
theorem classI_not_map_classII :
    ¬ ∃ (Q : Vec3 → Vec3) (r : Fin 3), ∀ i k, ∃ k',
      Q ((n3TetrahedralPacking.triangles i).v k) = (n3FlippedLunePacking.triangles (i + r)).v k' := by
  rintro ⟨Q, r, h⟩
  have common : ∀ i, (n3TetrahedralPacking.triangles i).v 0 = v_Tet0 := by
    intro i; match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  obtain ⟨a, ha⟩ := h (0 - r) 0
  obtain ⟨b, hb⟩ := h (2 - r) 0
  rw [common, sub_add_cancel, tII0] at ha
  rw [common, sub_add_cancel, tII2] at hb
  exact F0_F2minus_disjoint a b (ha.symm.trans hb)

/-- Hence in `n3_classification` applied to Class II itself, the model is Class II. -/
theorem classII_classifies_as_II :
    ∀ (Q : Vec3 → Vec3) (r : Fin 3),
      ¬ ∀ i k, (∃ k', (n3FlippedLunePacking.triangles (i + r)).v k =
          Q ((n3TetrahedralPacking.triangles i).v k')) ∧
        (∃ k', Q ((n3TetrahedralPacking.triangles i).v k) =
          (n3FlippedLunePacking.triangles (i + r)).v k') :=
  fun Q r h => classI_not_map_classII ⟨Q, r, fun i k => (h i k).2⟩

/-- Class I and Class II vertex sets are not images of each other under any map of `ℝ³`
and any cyclic relabeling of the faces. -/
theorem classI_vertices_not_classII :
    ¬ ∃ (Q : Vec3 → Vec3) (r : Fin 3), ∀ i k, ∃ k',
      Q (classIVerts i k) = classIIVerts (i + r) k' := by
  intro h
  obtain ⟨Q, r, hQ⟩ := h
  apply classI_not_map_classII
  refine ⟨Q, r, ?_⟩
  intro i k
  have hI : (n3TetrahedralPacking.triangles i).v = classIVerts i := by
    fin_cases i <;> rfl
  have hII : ∀ j, (n3FlippedLunePacking.triangles j).v = classIIVerts j := by
    intro j; fin_cases j <;> rfl
  simpa [hI, hII (i + r)] using hQ i k

end SphereTriangles
