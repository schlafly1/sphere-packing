/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Orthogonal pullback of an octant triangle along a positive orthonormal frame.
-/
module

public import SphereTriangles.N8Classification
public meta import SphereTriangles.N8Classification


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

/-- A positively oriented orthonormal basis of `ℝ³`. -/
structure ONBFrame where
  q0 : Vec3
  q1 : Vec3
  q2 : Vec3
  h00 : dot q0 q0 = 1
  h11 : dot q1 q1 = 1
  h22 : dot q2 q2 = 1
  h01 : dot q0 q1 = 0
  h02 : dot q0 q2 = 0
  h12 : dot q1 q2 = 0
  hdet : det3 q0 q1 q2 = 1

def ONBFrame.ofOctant {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) : ONBFrame where
  q0 := T.v 0
  q1 := T.v 1
  q2 := T.v 2
  h00 := T.unit_vertices 0
  h11 := T.unit_vertices 1
  h22 := T.unit_vertices 2
  h01 := by simpa using hT.1
  h02 := by rw [dot_comm]; simpa using hT.2.2
  h12 := by simpa using hT.2.1
  hdet := octant_det_eq_one hT

def pullVertex (F : ONBFrame) (v : Vec3) : Vec3 :=
  ![dot F.q0 v, dot F.q1 v, dot F.q2 v]

lemma pullVertex_dot (F : ONBFrame) (u v : Vec3) :
    dot (pullVertex F u) (pullVertex F v) = dot u v := by
  simpa [pullVertex, dot, Matrix.vecHead, Matrix.vecTail] using
    parseval_onb F.q0 F.q1 F.q2 u v F.h00 F.h11 F.h22 F.h01 F.h02 F.h12

def vertexColumns (a b c : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match j with
    | 0 => a i
    | 1 => b i
    | 2 => c i

lemma det_vertexColumns (a b c : Vec3) : (vertexColumns a b c).det = det3 a b c := by
  rw [Matrix.det_fin_three]
  simp [vertexColumns, det3, dot, cross, Matrix.of_apply, Matrix.vecHead, Matrix.vecTail]
  ring

lemma frameMatrix_det (r0 r1 r2 : Vec3) : (frameMatrix r0 r1 r2).det = det3 r0 r1 r2 := by
  rw [Matrix.det_fin_three]
  simp [frameMatrix, det3, dot, cross, Matrix.of_apply, Matrix.vecHead, Matrix.vecTail]
  ring

lemma pull_columns (F : ONBFrame) (a b c : Vec3) :
    vertexColumns (pullVertex F a) (pullVertex F b) (pullVertex F c) =
      frameMatrix F.q0 F.q1 F.q2 * vertexColumns a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vertexColumns, pullVertex, frameMatrix, Matrix.mul_apply, Fin.sum_univ_three, dot,
      Matrix.of_apply, Matrix.vecHead, Matrix.vecTail]

lemma pull_det (F : ONBFrame) (a b c : Vec3) :
    det3 (pullVertex F a) (pullVertex F b) (pullVertex F c) =
      det3 F.q0 F.q1 F.q2 * det3 a b c := by
  have h := congrArg Matrix.det (pull_columns F a b c)
  rw [Matrix.det_mul, frameMatrix_det, det_vertexColumns, det_vertexColumns] at h
  exact h

def fin3_0 : Fin 3 := Fin.mk 0 (Nat.zero_lt_succ 2)
def fin3_1 : Fin 3 := Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
def fin3_2 : Fin 3 := Fin.mk 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))

def preimage (F : ONBFrame) (x : Vec3) : Vec3 :=
  fun j => x fin3_0 * F.q0 j + x fin3_1 * F.q1 j + x fin3_2 * F.q2 j

@[simp] lemma preimage_idx0 : fin3_0 = 0 := by decide
@[simp] lemma preimage_idx1 : fin3_1 = 1 := by decide
@[simp] lemma preimage_idx2 : fin3_2 = 2 := by decide

lemma dot_preimage (F : ONBFrame) (v x : Vec3) :
    dot v (preimage F x) = dot (pullVertex F v) x := by
  have h0 : (pullVertex F v) 0 = dot F.q0 v := by simp [pullVertex, Matrix.vecHead, Matrix.vecTail]
  have h1 : (pullVertex F v) 1 = dot F.q1 v := by simp [pullVertex, Matrix.vecHead, Matrix.vecTail]
  have h2 : (pullVertex F v) 2 = dot F.q2 v := by simp [pullVertex, Matrix.vecHead, Matrix.vecTail]
  simp only [preimage, dot, h0, h1, h2, preimage_idx0, preimage_idx1, preimage_idx2]
  ring

lemma dot_combo_q (F : ONBFrame) (k : Fin 3) (x : Vec3) :
    dot (match k with | 0 => F.q0 | 1 => F.q1 | 2 => F.q2) (preimage F x) = x k := by
  have h00 := F.h00; have h11 := F.h11; have h22 := F.h22
  have h01 := F.h01; have h02 := F.h02; have h12 := F.h12
  unfold dot at h00 h11 h22 h01 h02 h12
  rcases k with ⟨v, hv⟩
  interval_cases v
  · have hk : (⟨0, hv⟩ : Fin 3) = 0 := Fin.ext (by simp)
    simp only [hk, preimage, dot, preimage_idx0, preimage_idx1, preimage_idx2]
    linear_combination x 0 * h00 + x 1 * h01 + x 2 * h02
  · have hk : (⟨1, hv⟩ : Fin 3) = 1 := Fin.ext (by simp)
    simp only [hk, preimage, dot, preimage_idx0, preimage_idx1, preimage_idx2]
    linear_combination x 0 * h01 + x 1 * h11 + x 2 * h12
  · have hk : (⟨2, hv⟩ : Fin 3) = 2 := Fin.ext (by simp)
    simp only [hk, preimage, dot, preimage_idx0, preimage_idx1, preimage_idx2]
    linear_combination x 0 * h02 + x 1 * h12 + x 2 * h22

lemma pull_preimage (F : ONBFrame) (x : Vec3) : pullVertex F (preimage F x) = x := by
  ext i
  fin_cases i
  · simpa [pullVertex, Matrix.vecHead, Matrix.vecTail] using dot_combo_q F 0 x
  · simpa [pullVertex, Matrix.vecHead, Matrix.vecTail] using dot_combo_q F 1 x
  · simpa [pullVertex, Matrix.vecHead, Matrix.vecTail] using dot_combo_q F 2 x

lemma preimage_norm (F : ONBFrame) (x : Vec3) : dot (preimage F x) (preimage F x) = dot x x := by
  have h := pullVertex_dot F (preimage F x) (preimage F x)
  simpa [pull_preimage] using h.symm

noncomputable def pullTri (F : ONBFrame) (T : SphericalTriangle) : SphericalTriangle where
  v k := pullVertex F (T.v k)
  unit_vertices k := by rw [pullVertex_dot, T.unit_vertices k]
  pos_oriented := by rw [pull_det, F.hdet, one_mul]; exact T.pos_oriented

lemma pullTri_equilateral (F : ONBFrame) {c : ℝ} {T : SphericalTriangle}
    (hT : T.IsEquilateralWithEdgeCos c) :
    (pullTri F T).IsEquilateralWithEdgeCos c := by
  obtain ⟨ha, hb, hc⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · simpa [pullTri, pullVertex_dot] using ha
  · simpa [pullTri, pullVertex_dot] using hb
  · simpa [pullTri, pullVertex_dot] using hc

lemma pullTri_interior_preimage (F : ONBFrame) {T : SphericalTriangle}
    (hT : T.IsEquilateralWithEdgeCos 0) {x : Vec3} (hx : x ∈ (pullTri F T).openInterior) :
    preimage F x ∈ T.openInterior := by
  refine ⟨?_, ?_⟩
  · change dot (preimage F x) (preimage F x) = 1
    rw [preimage_norm F x]
    exact hx.1
  · intro k
    rw [edgeNormal_eq_vertex hT k, dot_preimage]
    have hpk : (pullTri F T).edgeNormal k = (pullTri F T).v k :=
      edgeNormal_eq_vertex (pullTri_equilateral F hT) k
    have hxk := hx.2 k
    rw [hpk] at hxk
    simpa [pullTri] using hxk

lemma pullTri_disjoint (F : ONBFrame) {T₁ T₂ : SphericalTriangle}
    (h₁ : T₁.IsEquilateralWithEdgeCos 0) (h₂ : T₂.IsEquilateralWithEdgeCos 0)
    (hdis : DisjointInteriors T₁ T₂) :
    DisjointInteriors (pullTri F T₁) (pullTri F T₂) := by
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.1 hdis
    (pullTri_interior_preimage F h₁ hx₁) (pullTri_interior_preimage F h₂ hx₂)

def stdOctant : SphericalTriangle where
  v := basisVec
  unit_vertices := by
    intro k; fin_cases k <;> simp [basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  pos_oriented := by simp [basisVec, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]

lemma stdOctant_equilateral : stdOctant.IsEquilateralWithEdgeCos 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [stdOctant, basisVec, dot, Matrix.vecHead, Matrix.vecTail]

lemma pull_octant_vertex {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) (k : Fin 3) :
    (pullTri (ONBFrame.ofOctant hT) T).v k = basisVec k := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [pullTri, pullVertex, ONBFrame.ofOctant, basisVec, dot, Matrix.vecHead, Matrix.vecTail] <;>
      first
        | simpa [dot] using T.unit_vertices 0
        | simpa [dot] using T.unit_vertices 1
        | simpa [dot] using T.unit_vertices 2
        | simpa [dot] using orth_off hT (by decide : (0 : Fin 3) ≠ 1)
        | simpa [dot] using orth_off hT (by decide : (0 : Fin 3) ≠ 2)
        | simpa [dot] using orth_off hT (by decide : (1 : Fin 3) ≠ 0)
        | simpa [dot] using orth_off hT (by decide : (1 : Fin 3) ≠ 2)
        | simpa [dot] using orth_off hT (by decide : (2 : Fin 3) ≠ 0)
        | simpa [dot] using orth_off hT (by decide : (2 : Fin 3) ≠ 1)

end N8

end

end SphereTriangles
