/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a4 (i): the pair frame. For triangles T_i = F_i·Rz(σ_i)·tri and T_j = F_j·Rz(σ_j)·tri (F rotations),
with u = F_iᵀ c_j and u' = F_jᵀ c_i (c = F e_z) and bearings β = arg(u_0 + i u_1),
β' = arg(u'_0 + i u'_1): the rotation G = Rz(-β)·F_iᵀ carries T_i to Rz(σ_i - β)·tri and T_j to
Ry(w)·Rz(σ_j - β' + π)·tri, w = arccos u_2, when u_0² + u_1² > 0. Representatives mod 2π/3 only
relabel the vertices cyclically, which leaves the open interior unchanged.
-/
import N6.Tab.ObA
import N6.Global.Euler
import RealFPGridXSound.Tab

namespace N6.Tab

open Real SphereTriangles Matrix N6.Global

theorem rotZ_transpose (a : ℝ) : (rotZ a)ᵀ = rotZ (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ]

theorem rotZ_ez (a : ℝ) : rotZ a *ᵥ ez = ez := by
  ext i; fin_cases i <;> simp [rotZ, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mulVec_ez' (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (M *ᵥ ez) i = M i 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ez]

theorem tmulVec_ez' (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (Mᵀ *ᵥ ez) i = M 2 i := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ez]

/-- A rotation whose third column and third row are (s, 0, c), s ≠ 0. -/
theorem rot_eq {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRot M) {s c : ℝ} (hs : s ≠ 0)
    (hsc : s ^ 2 + c ^ 2 = 1) (h02 : M 0 2 = s) (h12 : M 1 2 = 0) (h22 : M 2 2 = c)
    (h20 : M 2 0 = s) (h21 : M 2 1 = 0) : M = !![-c, 0, s; 0, -1, 0; s, 0, c] := by
  have e : ∀ i j, (Mᵀ * M) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [hM.1]
  have e' : ∀ i j, (M * Mᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [hM.2.1]
  have d := hM.2.2
  rw [Matrix.det_fin_three] at d
  have c02 := e 0 2; have c12 := e 1 2; have r12 := e' 1 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply] at c02 c12 r12
  simp at c02 c12 r12
  simp only [h02, h12, h22, h20, h21] at c02 c12 r12 d
  have a00 : M 0 0 = -c := by
    apply mul_left_cancel₀ hs; linarith
  have a01 : M 0 1 = 0 := by
    have : M 0 1 * s = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hs
  have a10 : M 1 0 = 0 := by
    have : M 1 0 * s = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hs
  rw [a00, a01, a10] at d
  have a11 : M 1 1 = -1 := by nlinarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [a00, a01, a10, a11, h02, h12, h22, h20, h21]

theorem bearing (X Y : ℝ) :
    Real.sqrt (X ^ 2 + Y ^ 2) * cos (Complex.arg (X + Y * Complex.I)) = X ∧
      Real.sqrt (X ^ 2 + Y ^ 2) * sin (Complex.arg (X + Y * Complex.I)) = Y := by
  have h1 := Complex.norm_mul_cos_arg ((X : ℂ) + (Y : ℂ) * Complex.I)
  have h2 := Complex.norm_mul_sin_arg ((X : ℂ) + (Y : ℂ) * Complex.I)
  rw [Complex.norm_add_mul_I] at h1 h2
  simp at h1 h2
  exact ⟨h1, h2⟩

theorem unit_F {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsRot F) (y : Vec3) (hy : dot y y = 1) :
    (F *ᵥ y) 0 ^ 2 + (F *ᵥ y) 1 ^ 2 + (F *ᵥ y) 2 ^ 2 = 1 := by
  have := hF.dot y y; rw [hy] at this; simp only [dot] at this; nlinarith [this]

theorem dot_ez_ez : dot ez ez = 1 := by simp [dot, ez]

/-- The rotated bearing vector: Rz(-β)·u = (ρ, 0, u_2). -/
theorem rotZ_bearing (u : Vec3) :
    rotZ (-Complex.arg (u 0 + u 1 * Complex.I)) *ᵥ u =
      ![Real.sqrt (u 0 ^ 2 + u 1 ^ 2), 0, u 2] := by
  obtain ⟨h1, h2⟩ := bearing (u 0) (u 1)
  set β := Complex.arg (u 0 + u 1 * Complex.I)
  set ρ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
  have hρ : ρ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs := Real.sin_sq_add_cos_sq β
  ext i; fin_cases i <;> simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [← h1, ← h2]; linear_combination ρ * hcs
  · rw [← h1, ← h2]; ring

/-- **Pair frame**: G·F_j·Rz(β') = Ry(w)·Rz(π). -/
theorem frame_eq {Fi Fj : Matrix (Fin 3) (Fin 3) ℝ} (hi : IsRot Fi) (hj : IsRot Fj)
    (hρ : 0 < (Fiᵀ *ᵥ (Fj *ᵥ ez)) 0 ^ 2 + (Fiᵀ *ᵥ (Fj *ᵥ ez)) 1 ^ 2) :
    rotZ (-Complex.arg ((Fiᵀ *ᵥ (Fj *ᵥ ez)) 0 + (Fiᵀ *ᵥ (Fj *ᵥ ez)) 1 * Complex.I)) * Fiᵀ * Fj *
        rotZ (Complex.arg ((Fjᵀ *ᵥ (Fi *ᵥ ez)) 0 + (Fjᵀ *ᵥ (Fi *ᵥ ez)) 1 * Complex.I)) =
      rotY (arccos ((Fiᵀ *ᵥ (Fj *ᵥ ez)) 2)) * rotZ π := by
  set u := Fiᵀ *ᵥ (Fj *ᵥ ez) with hu
  set u' := Fjᵀ *ᵥ (Fi *ᵥ ez) with hu'
  set β := Complex.arg (u 0 + u 1 * Complex.I)
  set β' := Complex.arg (u' 0 + u' 1 * Complex.I)
  set M := rotZ (-β) * Fiᵀ * Fj * rotZ β' with hM
  have hiT := isRot_transpose hi
  have hjT := isRot_transpose hj
  have hMr : IsRot M := (((isRot_rotZ _).mul hiT).mul hj).mul (isRot_rotZ _)
  have uu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    rw [hu]; exact unit_F hiT _ (by rw [hj.dot]; exact dot_ez_ez)
  have uu' : u' 0 ^ 2 + u' 1 ^ 2 + u' 2 ^ 2 = 1 := by
    rw [hu']; exact unit_F hjT _ (by rw [hi.dot]; exact dot_ez_ez)
  have h22 : u' 2 = u 2 := by
    rw [hu, hu', tz_eq, tz_eq]; simp only [dot]; ring
  have hcol : M *ᵥ ez = ![Real.sqrt (u 0 ^ 2 + u 1 ^ 2), 0, u 2] := by
    rw [hM, ← Matrix.mulVec_mulVec, rotZ_ez, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← hu, rotZ_bearing]
  have hMT : Mᵀ = rotZ (-β') * Fjᵀ * Fi * rotZ β := by
    rw [hM]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, rotZ_transpose, neg_neg,
      Matrix.mul_assoc]
  have hrow : Mᵀ *ᵥ ez = ![Real.sqrt (u 0 ^ 2 + u 1 ^ 2), 0, u 2] := by
    rw [hMT, ← Matrix.mulVec_mulVec, rotZ_ez, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← hu', rotZ_bearing, h22]
    congr 2
    rw [h22] at uu'
    rw [show u' 0 ^ 2 + u' 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 by linarith]
  set s := Real.sqrt (u 0 ^ 2 + u 1 ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hρ
  have hs2 : s ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt hρ.le
  have hsc : s ^ 2 + u 2 ^ 2 = 1 := by linarith
  have e02 : M 0 2 = s := by have := congrFun hcol 0; rw [mulVec_ez'] at this; simpa using this
  have e12 : M 1 2 = 0 := by have := congrFun hcol 1; rw [mulVec_ez'] at this; simpa using this
  have e22 : M 2 2 = u 2 := by have := congrFun hcol 2; rw [mulVec_ez'] at this; simpa using this
  have e20 : M 2 0 = s := by have := congrFun hrow 0; rw [tmulVec_ez'] at this; simpa using this
  have e21 : M 2 1 = 0 := by have := congrFun hrow 1; rw [tmulVec_ez'] at this; simpa using this
  rw [rot_eq hMr hs0.ne' hsc e02 e12 e22 e20 e21]
  have hu2 : -1 ≤ u 2 ∧ u 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2 + 1), sq_nonneg (u 2 - 1)]
  have hcw : cos (arccos (u 2)) = u 2 := Real.cos_arccos hu2.1 hu2.2
  have hsw : sin (arccos (u 2)) = s := by
    rw [Real.sin_arccos, hs]; congr 1; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotY, rotZ, Matrix.mul_apply, Fin.sum_univ_three, hcw, hsw]

/-! ### Cyclic relabeling and rotations of interiors -/

theorem interior_shift (T T' : SphericalTriangle) (r : Fin 3) (h : ∀ p, T'.v p = T.v (p + r)) :
    T'.openInterior = T.openInterior := by
  have hn : ∀ k, T'.edgeNormal k = T.edgeNormal (k + r) := by
    intro k
    rw [edgeNormal_eq, edgeNormal_eq, h, h]
    congr 2 <;> abel
  ext x
  simp only [SphericalTriangle.openInterior, Set.mem_ofPred_eq, hn]
  constructor
  · rintro ⟨hx, hk⟩; exact ⟨hx, fun k => by simpa using hk (k - r)⟩
  · rintro ⟨hx, hk⟩; exact ⟨hx, fun k => hk (k + r)⟩

theorem interior_congr (T T' : SphericalTriangle) (h : ∀ p, T'.v p = T.v p) :
    T'.openInterior = T.openInterior :=
  interior_shift T T' 0 (fun p => by simpa using h p)

theorem not_disjoint_rot {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsRot G) (A B : SphericalTriangle)
    (h : ¬ DisjointInteriors (rotT G hG A) (rotT G hG B)) : ¬ DisjointInteriors A B := by
  intro hd; apply h
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hA hB
  exact Set.disjoint_left.1 hd (rotT_mem hG A hA) (rotT_mem hG B hB)

/-- Core of the transport, with the frame identity as a hypothesis. -/
theorem pair_transport_core {Fi Fj : Matrix (Fin 3) (Fin 3) ℝ} (hi : IsRot Fi) (hj : IsRot Fj)
    (β β' w σi σj a b : ℝ) (K K' : ℤ)
    (hF : rotZ (-β) * Fiᵀ * Fj * rotZ β' = rotY w * rotZ π)
    (ha : a = σi - β + K * (2 * π / 3)) (hb : b = σj - β' + K' * (2 * π / 3))
    (h : ¬ DisjointInteriors (PA a) (PB b w)) :
    ¬ DisjointInteriors (rotT (Fi * rotZ σi) (hi.mul (isRot_rotZ σi)) (triT cT hcT))
      (rotT (Fj * rotZ σj) (hj.mul (isRot_rotZ σj)) (triT cT hcT)) := by
  have hG : IsRot (rotZ (-β) * Fiᵀ) := (isRot_rotZ _).mul (isRot_transpose hi)
  apply not_disjoint_rot hG
  obtain ⟨r, hr⟩ := rotZ_int_triC cT K
  obtain ⟨r', hr'⟩ := rotZ_int_triC cT K'
  have hA : (rotT (rotZ (-β) * Fiᵀ) hG
      (rotT (Fi * rotZ σi) (hi.mul (isRot_rotZ σi)) (triT cT hcT))).openInterior = (PA a).openInterior := by
    symm
    apply interior_shift _ _ r
    intro p
    show MA a *ᵥ triC cT p = (rotZ (-β) * Fiᵀ) *ᵥ ((Fi * rotZ σi) *ᵥ triC cT (p + r))
    have e3 : rotZ (-β) * Fiᵀ * (Fi * rotZ σi) = rotZ (σi - β) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fiᵀ, hi.1, Matrix.one_mul, rotZ_add,
        show -β + σi = σi - β by ring]
    rw [MA, ha, ← rotZ_add, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_mulVec, e3]
  have hB : (rotT (rotZ (-β) * Fiᵀ) hG
      (rotT (Fj * rotZ σj) (hj.mul (isRot_rotZ σj)) (triT cT hcT))).openInterior = (PB b w).openInterior := by
    symm
    apply interior_shift _ _ r'
    intro p
    show MB b w *ᵥ triC cT p = (rotZ (-β) * Fiᵀ) *ᵥ ((Fj * rotZ σj) *ᵥ triC cT (p + r'))
    have e1 : rotZ (-β) * Fiᵀ * (Fj * rotZ σj) = rotY w * rotZ π * rotZ (σj - β') := by
      rw [← hF]; simp only [Matrix.mul_assoc, rotZ_add]
      rw [show β' + (σj - β') = σj by ring]
    have e2 : rotZ (b + π) = rotZ (σj - β' + π) * rotZ (K' * (2 * π / 3)) := by
      rw [rotZ_add, hb]; congr 1; ring
    have e3 : rotY w * rotZ (σj - β' + π) = rotY w * rotZ π * rotZ (σj - β') := by
      rw [Matrix.mul_assoc, rotZ_add, show π + (σj - β') = σj - β' + π by ring]
    rw [Matrix.mulVec_mulVec, e1, MB, e2, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hr', e3]
  intro hd; apply h
  rw [DisjointInteriors, ← hA, ← hB]; exact hd

theorem per23 : RealFP.Grid.per 2 3 = 2 * π / 3 := by
  unfold RealFP.Grid.per; push_cast; ring

/-- **a4 pair transport**: overlap of the pair-frame triangles at representatives a, b (mod 2π/3)
gives overlap of T_i = F_i·Rz(σ_i)·tri and T_j = F_j·Rz(σ_j)·tri. -/
theorem pair_transport {Fi Fj : Matrix (Fin 3) (Fin 3) ℝ} (hi : IsRot Fi) (hj : IsRot Fj)
    (σi σj a b : ℝ) (K K' : ℤ)
    (hρ : 0 < (Fiᵀ *ᵥ (Fj *ᵥ ez)) 0 ^ 2 + (Fiᵀ *ᵥ (Fj *ᵥ ez)) 1 ^ 2)
    (ha : a = σi - Complex.arg ((Fiᵀ *ᵥ (Fj *ᵥ ez)) 0 + (Fiᵀ *ᵥ (Fj *ᵥ ez)) 1 * Complex.I) +
      K * RealFP.Grid.per 2 3)
    (hb : b = σj - Complex.arg ((Fjᵀ *ᵥ (Fi *ᵥ ez)) 0 + (Fjᵀ *ᵥ (Fi *ᵥ ez)) 1 * Complex.I) +
      K' * RealFP.Grid.per 2 3)
    (h : ¬ DisjointInteriors (PA a) (PB b (arccos ((Fiᵀ *ᵥ (Fj *ᵥ ez)) 2)))) :
    ¬ DisjointInteriors (rotT (Fi * rotZ σi) (hi.mul (isRot_rotZ σi)) (triT cT hcT))
      (rotT (Fj * rotZ σj) (hj.mul (isRot_rotZ σj)) (triT cT hcT)) := by
  rw [per23] at ha hb
  exact pair_transport_core hi hj _ _ _ σi σj a b K K' (frame_eq hi hj hρ) ha hb h

end N6.Tab
