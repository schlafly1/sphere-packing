/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.SP.Basic
/-! Cyclic vertex relabeling of a spherical triangle: same vertex set, same orientation, same open interior.
Hence relabeling the triangles of a packing gives a packing. -/
namespace SphereTriangles

lemma det3_cyc (u v w : Vec3) : det3 v w u = det3 u v w := by
  unfold det3 dot cross; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

namespace SphericalTriangle

/-- vertex `p` of `T.rot k` is vertex `p + k` of `T`. -/
def rot (T : SphericalTriangle) (k : Fin 3) : SphericalTriangle where
  v p := T.v (p + k)
  unit_vertices p := T.unit_vertices _
  pos_oriented := by
    have h := T.pos_oriented
    fin_cases k
    · simpa using h
    · have e := det3_cyc (T.v 0) (T.v 1) (T.v 2)
      show det3 (T.v 1) (T.v 2) (T.v 0) > 0
      linarith
    · have e := det3_cyc (T.v 2) (T.v 0) (T.v 1)
      have e2 := det3_cyc (T.v 0) (T.v 1) (T.v 2)
      show det3 (T.v 2) (T.v 0) (T.v 1) > 0
      linarith

@[simp] lemma rot_v (T : SphericalTriangle) (k p : Fin 3) : (T.rot k).v p = T.v (p + k) := rfl

lemma rot_edgeNormal (T : SphericalTriangle) (k j : Fin 3) : (T.rot k).edgeNormal j = T.edgeNormal (j + k) := by
  fin_cases k <;> fin_cases j <;> rfl

lemma rot_openInterior (T : SphericalTriangle) (k : Fin 3) : (T.rot k).openInterior = T.openInterior := by
  ext x
  simp only [openInterior, Set.mem_setOf_eq, rot_edgeNormal]
  constructor
  · rintro ⟨hu, h⟩; refine ⟨hu, fun j => ?_⟩; have := h (j - k); rwa [sub_add_cancel] at this
  · rintro ⟨hu, h⟩; exact ⟨hu, fun j => h (j + k)⟩

lemma rot_equilateral {T : SphericalTriangle} {c : ℝ} (h : T.IsEquilateralWithEdgeCos c) (k : Fin 3) :
    (T.rot k).IsEquilateralWithEdgeCos c := by
  obtain ⟨h01, h12, h20⟩ := h
  have s : ∀ u v : Vec3, dot u v = dot v u := fun u v => by unfold dot; ring
  fin_cases k
  · exact ⟨h01, h12, h20⟩
  · exact ⟨h12, h20, h01⟩
  · exact ⟨h20, h01, h12⟩

end SphericalTriangle

/-- relabel the vertices of every triangle of a packing cyclically -/
def FiveTrianglePacking.relabel {c : ℝ} (P : FiveTrianglePacking c) (ks : Fin 5 → Fin 3) : FiveTrianglePacking c where
  triangles i := (P.triangles i).rot (ks i)
  equilateral i := SphericalTriangle.rot_equilateral (P.equilateral i) (ks i)
  pairwise_disjoint i j hij := by
    unfold DisjointInteriors
    rw [SphericalTriangle.rot_openInterior, SphericalTriangle.rot_openInterior]
    exact P.pairwise_disjoint i j hij

#print axioms FiveTrianglePacking.relabel
end SphereTriangles
