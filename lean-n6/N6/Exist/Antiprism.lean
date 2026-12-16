/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b6: the D3 antiprism q*(6) is a packing of six triangles with edge cosine cosEdgeStar.

Exact contacts (the part of b3 used here): along the D3 frames every touching incidence is
* E1 at the root (pairs 01, 02, 12, 34, 35, 45: a vertex on an edge), or
* identically 0 (pairs 03, 14, 25: the shared edge is fixed by the half-turn C₂), or
* -2 (w·a) E2 / ρ at the root (pairs 04, 15, 23: rotZ(120°) C₂ is the half-turn about w = rotZ(60°) u),
so it vanishes because E1 = E2 = 0 at starParam. All other incidences are strictly negative and
the three far pairs (05, 13, 24) are strictly separated by a plane (interval checks in AtomsSound).
-/
import N6.Exist.AtomsSound

namespace N6.Exist

open Real SphereTriangles Matrix

/-! ### The reference triangle at θ* -/

noncomputable def Vs (p : Fin 3) : Vec3 := refAt srs crs p
noncomputable def As (p : Fin 3) : Vec3 := Rs *ᵥ Vs p
noncomputable def Cs : Matrix (Fin 3) (Fin 3) ℝ := C2u u0s u1s

theorem cos_thetaStar : -1 < Real.cos thetaStar ∧ Real.cos thetaStar < 0 := by
  have h1 := thetaStar_mem.1
  have hp := Real.pi_lt_d2
  have hp' := Real.pi_gt_d2
  constructor
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := thetaStar) (y := π) (by linarith) le_rfl
      thetaStar_lt_pi
    rwa [Real.cos_pi] at this
  · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [thetaStar_lt_pi])

theorem cosEdgeStar_bounds : -1 / 2 < cosEdgeStar ∧ cosEdgeStar < 0 := by
  obtain ⟨h1, h2⟩ := cos_thetaStar
  have hd : 0 < 1 - Real.cos thetaStar := by linarith
  unfold cosEdgeStar edgeCosOfAngle
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · exact div_neg_of_neg_of_pos h2 hd

theorem cosEdgeStar_bounds' : -1 / 2 < edgeCosOfAngle thetaStar ∧ edgeCosOfAngle thetaStar < 0 :=
  cosEdgeStar_bounds

theorem srs_sq : srs ^ 2 = (1 - cosEdgeStar) * 2 / 3 :=
  Real.sq_sqrt (by linarith [cosEdgeStar_bounds'.2])

theorem srs_pos : 0 < srs := Real.sqrt_pos.2 (by linarith [cosEdgeStar_bounds'.2])

theorem crs_sq : crs ^ 2 = 1 - srs ^ 2 :=
  Real.sq_sqrt (by rw [srs_sq]; linarith [cosEdgeStar_bounds.1])

theorem crs_pos : 0 < crs := Real.sqrt_pos.2 (by rw [srs_sq]; linarith [cosEdgeStar_bounds.1])

theorem Vs_dot (p q : Fin 3) : dot (Vs p) (Vs q) = if p = q then 1 else cosEdgeStar := by
  have hs := srs_sq
  have hc := crs_sq
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases p <;> fin_cases q <;> simp [Vs, refAt, dot]
  all_goals first
    | lc hc
    | lc hc - (3/2) * hs
    | lc hc + (srs^2/4) * h3
    | lc hc - (srs^2/4) * h3 - (3/2) * hs

theorem Vs_det : 0 < det3 (Vs 0) (Vs 1) (Vs 2) := by
  have : det3 (Vs 0) (Vs 1) (Vs 2) = 3 * (√3 / 2) * srs ^ 2 * crs := by
    simp [Vs, refAt, det3, dot, cross]; ring
  rw [this]
  have := srs_pos; have := crs_pos
  have : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  positivity

/-! ### The C₂ axis -/

theorem u0s_pos : 0 < u0s := by
  have h := (RealFP.Roots.inBoxes_iff.1 atomsS_inBoxes).2 11 (by simp [atomBox])
  simp [atomsS, atomList, atomBox] at h
  linarith [h.1]

local notation "nS" => cross (As 2) (As 0)
local notation "ρS" => √(nS 0 ^ 2 + nS 1 ^ 2)

theorem c2n : Rs *ᵥ cross (Vs 2) (Vs 0) = nS := ((isRot_R0 _ _).cross _ _).symm

theorem u0s_eq : u0s = nS 1 / ρS := by
  have h : u0s = (Rs *ᵥ cross (Vs 2) (Vs 0)) 1 /
      √((Rs *ᵥ cross (Vs 2) (Vs 0)) 0 ^ 2 + (Rs *ᵥ cross (Vs 2) (Vs 0)) 1 ^ 2) := rfl
  rwa [c2n] at h

theorem u1s_eq : u1s = -nS 0 / ρS := by
  have h : u1s = -(Rs *ᵥ cross (Vs 2) (Vs 0)) 0 /
      √((Rs *ᵥ cross (Vs 2) (Vs 0)) 0 ^ 2 + (Rs *ᵥ cross (Vs 2) (Vs 0)) 1 ^ 2) := rfl
  rwa [c2n] at h

theorem ρS_ne : ρS ≠ 0 := by
  intro h
  have := u0s_eq
  rw [h, div_zero] at this
  linarith [u0s_pos]

theorem hu : u0s ^ 2 + u1s ^ 2 = 1 := by
  have hρ := ρS_ne
  have h2 : ρS ^ 2 = nS 0 ^ 2 + nS 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [u0s_eq, u1s_eq, div_pow, div_pow, neg_sq, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hρ), h2]
  ring

theorem isRot_C : IsRot Cs := isRot_C2u hu
theorem isRot_r1 : IsRot r1 := isRot_rotZ _
theorem isRot_r2 : IsRot r2 := isRot_rotZ _
theorem isRot_Rs : IsRot Rs := isRot_R0 _ _

theorem C2u_transpose (a b : ℝ) : (C2u a b)ᵀ = C2u a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C2u] <;> ring

theorem CC : Cs * Cs = 1 := by
  have := isRot_C.1; rwa [Cs, C2u_transpose] at this

theorem r2_eq : r2 = rotZ (-(2 * π / 3)) := by
  rw [r2, show 4 * π / 3 = -(2 * π / 3) + 2 * π by ring, rotZ_add_two_pi]

theorem r1r2 : r1 * r2 = 1 := by
  rw [r1, r2, rotZ_add, show 2 * π / 3 + 4 * π / 3 = 2 * π by ring, rotZ_two_pi]
theorem r2r1 : r2 * r1 = 1 := by
  rw [r1, r2, rotZ_add, show 4 * π / 3 + 2 * π / 3 = 2 * π by ring, rotZ_two_pi]
theorem r1r1 : r1 * r1 = r2 := by
  rw [r1, r2, rotZ_add]; congr 1; ring
theorem r2r2 : r2 * r2 = r1 := by
  rw [r1, r2, rotZ_add, show 4 * π / 3 + 4 * π / 3 = 2 * π / 3 + 2 * π by ring, rotZ_add_two_pi]

theorem r1C : r1 * Cs = Cs * r2 := by
  have h : Cs * r2 * Cs = r1 := by
    rw [Cs, r2, C2u_rotZ_C2u hu, r1, show -(4 * π / 3) = 2 * π / 3 + 2 * π * (-1) by ring]
    rw [show 2 * π / 3 + 2 * π * (-1) = (2 * π / 3 + 2 * π * (-1)) + 2 * π - 2 * π by ring]
    rw [show (2 * π / 3 + 2 * π * (-1)) + 2 * π - 2 * π = (2 * π / 3 + 2 * π * (-1)) by ring]
    have := rotZ_add_two_pi (2 * π / 3 + 2 * π * (-1))
    rw [show 2 * π / 3 + 2 * π * (-1) + 2 * π = 2 * π / 3 by ring] at this
    exact this.symm
  rw [← h, Matrix.mul_assoc, CC, Matrix.mul_one]

theorem r2C : r2 * Cs = Cs * r1 := by
  have h : Cs * r1 * Cs = r2 := by rw [Cs, r1, C2u_rotZ_C2u hu, r2_eq]
  rw [← h, Matrix.mul_assoc, CC, Matrix.mul_one]

/-! ### Frames as Y·R₀ -/

noncomputable def Ymat : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => 1 | 1 => r1 | 2 => r2 | 3 => Cs | 4 => r1 * Cs | 5 => r2 * Cs

theorem avY (k : Fin 6) (p : Fin 3) : antiprismVerts k p = Ymat k *ᵥ As p := by
  rw [antiprismVerts_eq]
  fin_cases k <;> simp [frameAt, Ymat, As, Vs, Cs, mulVec_mulVec]

theorem isRot_frame (k : Fin 6) : IsRot (frameAt Rs u0s u1s k) := by
  fin_cases k <;> simp only [frameAt]
  · exact isRot_Rs
  · exact isRot_r1.mul isRot_Rs
  · exact isRot_r2.mul isRot_Rs
  · exact isRot_C.mul isRot_Rs
  · exact (isRot_r1.mul isRot_C).mul isRot_Rs
  · exact (isRot_r2.mul isRot_C).mul isRot_Rs

theorem av_eq (k : Fin 6) (p : Fin 3) : antiprismVerts k p = frameAt Rs u0s u1s k *ᵥ Vs p :=
  antiprismVerts_eq k p

/-! ### Exact contacts -/

theorem E1s : dot (cross (As 1) (As 2)) (r2 *ᵥ As 1) = 0 := by
  have h := starParam_spec.2.1
  rw [E1] at h
  rw [r2_eq]; exact h

theorem zeroE1 (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : IsRot X) :
    dot (cross (X *ᵥ As 1) (X *ᵥ As 2)) (X *ᵥ (r2 *ᵥ As 1)) = 0 := by
  rw [hX.cross, hX.dot]; exact E1s

theorem zeroC (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : IsRot X) (q : Fin 3) (hq : q = 0 ∨ q = 2) :
    dot (cross (X *ᵥ As 2) (X *ᵥ As 0)) (X *ᵥ (Cs *ᵥ As q)) = 0 := by
  rw [hX.cross, hX.dot, Cs, dot_C2u]
  have hρ := ρS_ne
  have h1 : u0s * nS 0 + u1s * nS 1 = 0 := by
    rw [u0s_eq, u1s_eq]; field_simp; ring
  have h2 : dot nS (As q) = 0 := by
    rcases hq with rfl | rfl <;> simp [dot, cross] <;> ring
  rw [h1, h2]; ring

theorem zeroE2 (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : IsRot X) (q : Fin 3) (hq : q = 0 ∨ q = 1) :
    dot (cross (X *ᵥ As 0) (X *ᵥ As 1)) (X *ᵥ ((r1 * Cs) *ᵥ As q)) = 0 := by
  rw [hX.cross, hX.dot, Cs, r1, rotZ120_C2u hu, dot_C2u]
  have hρ := ρS_ne
  have hE : E2 starParam.1 starParam.2.1 starParam.2.2 = 0 := starParam_spec.2.2.1
  have hE' : cross (As 0) (As 1) 0 * (-nS 1 / 2 - nS 0 * √3 / 2) +
      cross (As 0) (As 1) 1 * (nS 0 / 2 + -nS 1 * √3 / 2) = 0 := hE
  have h1 : (u0s / 2 - √3 / 2 * u1s) * cross (As 0) (As 1) 0 +
      (√3 / 2 * u0s + u1s / 2) * cross (As 0) (As 1) 1 =
      -(cross (As 0) (As 1) 0 * (-nS 1 / 2 - nS 0 * √3 / 2) +
        cross (As 0) (As 1) 1 * (nS 0 / 2 + -nS 1 * √3 / 2)) / ρS := by
    rw [u0s_eq, u1s_eq]; field_simp; ring
  have h2 : dot (cross (As 0) (As 1)) (As q) = 0 := by
    rcases hq with rfl | rfl <;> simp [dot, cross] <;> ring
  rw [h1, hE', h2]; ring

/-! ### The six triangles -/

noncomputable def tri (k : Fin 6) : SphericalTriangle where
  v := antiprismVerts k
  unit_vertices p := by
    rw [av_eq, (isRot_frame k).dot, Vs_dot]; simp
  pos_oriented := by
    simp only [av_eq]; rw [(isRot_frame k).det3]; exact Vs_det

theorem tri_equi (k : Fin 6) : (tri k).IsEquilateralWithEdgeCos cosEdgeStar := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [tri, av_eq] <;> rw [(isRot_frame k).dot, Vs_dot] <;> simp

/-! ### Pairwise disjointness -/

local macro "negc" : tactic =>
  `(tactic| first
    | exact (inc_neg (by decide)).le
    | (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]; exact (inc_neg (by decide)).le))

theorem d10 : DisjointInteriors (tri 1) (tri 0) := by
  refine disjoint_of_edge_separates _ _ 0 (fun q => ?_)
  show dot (cross (antiprismVerts 1 1) (antiprismVerts 1 2)) (antiprismVerts 0 q) ≤ 0
  fin_cases q
  · negc
  · have h := zeroE1 r1 isRot_r1
    rw [mulVec_mulVec, r1r2] at h
    rw [avY, avY, avY]; exact h.le
  · negc

theorem d02 : DisjointInteriors (tri 0) (tri 2) := by
  refine disjoint_of_edge_separates _ _ 0 (fun q => ?_)
  show dot (cross (antiprismVerts 0 1) (antiprismVerts 0 2)) (antiprismVerts 2 q) ≤ 0
  fin_cases q
  · negc
  · have h := zeroE1 1 IsRot.one
    rw [avY, avY, avY]; simp only [Ymat, one_mulVec] at h ⊢; exact h.le
  · negc

theorem d21 : DisjointInteriors (tri 2) (tri 1) := by
  refine disjoint_of_edge_separates _ _ 0 (fun q => ?_)
  show dot (cross (antiprismVerts 2 1) (antiprismVerts 2 2)) (antiprismVerts 1 q) ≤ 0
  fin_cases q
  · negc
  · have h := zeroE1 r2 isRot_r2
    rw [mulVec_mulVec, r2r2] at h
    rw [avY, avY, avY]; exact h.le
  · negc

theorem d34 : DisjointInteriors (tri 3) (tri 4) := by
  refine disjoint_of_edge_separates _ _ 0 (fun q => ?_)
  show dot (cross (antiprismVerts 3 1) (antiprismVerts 3 2)) (antiprismVerts 4 q) ≤ 0
  fin_cases q
  · negc
  · have h := zeroE1 Cs isRot_C
    rw [mulVec_mulVec, ← r1C] at h
    rw [avY, avY, avY]; exact h.le
  · negc

theorem d53 : DisjointInteriors (tri 5) (tri 3) := by
  refine disjoint_of_edge_separates _ _ 0 (fun q => ?_)
  show dot (cross (antiprismVerts 5 1) (antiprismVerts 5 2)) (antiprismVerts 3 q) ≤ 0
  fin_cases q
  · negc
  · have h := zeroE1 (Cs * r1) (isRot_C.mul isRot_r1)
    rw [mulVec_mulVec, Matrix.mul_assoc, r1r2, Matrix.mul_one, ← r2C] at h
    rw [avY, avY, avY]; exact h.le
  · negc

theorem d45 : DisjointInteriors (tri 4) (tri 5) := by
  refine disjoint_of_edge_separates _ _ 0 (fun q => ?_)
  show dot (cross (antiprismVerts 4 1) (antiprismVerts 4 2)) (antiprismVerts 5 q) ≤ 0
  fin_cases q
  · negc
  · have h := zeroE1 (Cs * r2) (isRot_C.mul isRot_r2)
    rw [mulVec_mulVec, Matrix.mul_assoc, r2r2, ← r2C, ← r1C] at h
    rw [avY, avY, avY]; exact h.le
  · negc

theorem dC (A B : Fin 6) (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : IsRot X) (hA : Ymat A = X)
    (hB : Ymat B = X * Cs) (h1 : dot (cross (antiprismVerts A 2) (antiprismVerts A 0))
      (antiprismVerts B 1) < 0) : DisjointInteriors (tri A) (tri B) := by
  refine disjoint_of_edge_separates _ _ 1 (fun q => ?_)
  show dot (cross (antiprismVerts A 2) (antiprismVerts A 0)) (antiprismVerts B q) ≤ 0
  fin_cases q
  · have h := zeroC X hX 0 (Or.inl rfl)
    rw [mulVec_mulVec] at h
    rw [avY, avY, avY, hA, hB]; exact h.le
  · exact h1.le
  · have h := zeroC X hX 2 (Or.inr rfl)
    rw [mulVec_mulVec] at h
    rw [avY, avY, avY, hA, hB]; exact h.le

theorem dE2 (A B : Fin 6) (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : IsRot X) (hA : Ymat A = X)
    (hB : Ymat B = X * (r1 * Cs)) (h2 : dot (cross (antiprismVerts A 0) (antiprismVerts A 1))
      (antiprismVerts B 2) < 0) : DisjointInteriors (tri A) (tri B) := by
  refine disjoint_of_edge_separates _ _ 2 (fun q => ?_)
  show dot (cross (antiprismVerts A 0) (antiprismVerts A 1)) (antiprismVerts B q) ≤ 0
  fin_cases q
  · have h := zeroE2 X hX 0 (Or.inl rfl)
    rw [mulVec_mulVec] at h
    rw [avY, avY, avY, hA, hB]; exact h.le
  · have h := zeroE2 X hX 1 (Or.inr rfl)
    rw [mulVec_mulVec] at h
    rw [avY, avY, avY, hA, hB]; exact h.le
  · exact h2.le

theorem d03 : DisjointInteriors (tri 0) (tri 3) :=
  dC 0 3 1 IsRot.one rfl (by simp [Ymat]) (inc_neg (by decide))
theorem d14 : DisjointInteriors (tri 1) (tri 4) :=
  dC 1 4 r1 isRot_r1 rfl rfl (inc_neg (by decide))
theorem d25 : DisjointInteriors (tri 2) (tri 5) :=
  dC 2 5 r2 isRot_r2 rfl rfl (inc_neg (by decide))
theorem d04 : DisjointInteriors (tri 0) (tri 4) :=
  dE2 0 4 1 IsRot.one rfl (by simp [Ymat]) (inc_neg (by decide))
theorem d15 : DisjointInteriors (tri 1) (tri 5) :=
  dE2 1 5 r1 isRot_r1 rfl (by rw [← Matrix.mul_assoc, r1r1]; rfl) (inc_neg (by decide))
theorem d23 : DisjointInteriors (tri 2) (tri 3) :=
  dE2 2 3 r2 isRot_r2 rfl (by rw [← Matrix.mul_assoc, r2r1, Matrix.one_mul]; rfl)
    (inc_neg (by decide))

theorem dFar (A B : Fin 6) (h : (A, B) ∈ farPairs) : DisjointInteriors (tri A) (tri B) :=
  disjoint_of_plane_separates (tri A) (tri B) _ (fun q => (plane_sep h q).1)
    (fun q => (plane_sep h q).2.le)

theorem disj_lt (i j : Fin 6) (h : i < j) : DisjointInteriors (tri i) (tri j) := by
  fin_cases i <;> fin_cases j <;> simp at h
  · exact d10.symm
  · exact d02
  · exact d03
  · exact d04
  · exact dFar 0 5 (by decide)
  · exact d21.symm
  · exact dFar 1 3 (by decide)
  · exact d14
  · exact d15
  · exact d23
  · exact dFar 2 4 (by decide)
  · exact d25
  · exact d34
  · exact d53.symm
  · exact d45

/-- **b6.** The D₃ antiprism `antiprismVerts` is a packing of six congruent triangles with
edge cosine `cosEdgeStar`. -/
theorem antiprism_packing :
    ∃ P : TrianglePacking 6 cosEdgeStar, ∀ i k, (P.triangles i).v k = antiprismVerts i k := by
  refine ⟨⟨tri, tri_equi, fun i j hij => ?_⟩, fun _ _ => rfl⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact disj_lt i j h
  · exact (disj_lt j i h).symm

end N6.Exist
