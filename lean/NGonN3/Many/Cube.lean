/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Attainment of the five- and six-`n`-gon bounds for `4 ∣ n`: `n`-gons of circumradius
`arctan(1 / cos(π/n))` inscribed in the faces of the cube (six faces, or five of them).
-/
module

public import NGonN3.Many.Attain
public meta import NGonN3.Many.Attain

@[expose] public section

namespace NGonN3

noncomputable section

open Real

variable {n : ℕ}

/-- The six face centers of the cube: `e_z, -e_z, e_x, -e_x, e_y, -e_y`. -/
def cubeC : Fin 6 → Vec3 :=
  ![![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]

/-- A frame from three explicit columns. -/
def mkFrame (a b c : Vec3) (h1 : dot a a = 1) (h2 : dot b b = 1) (h3 : dot c c = 1)
    (h4 : dot a b = 0) (h5 : dot b c = 0) (h6 : dot a c = 0) (h7 : det3 a b c = 1) : Frame :=
  ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7⟩

/-- The rotations carrying `e_z` to the six face centers (`cubeF 0` is the identity). -/
def cubeF : Fin 6 → Frame :=
  ![frameId,
    mkFrame ![1, 0, 0] ![0, -1, 0] ![0, 0, -1] (by simp [dot]) (by simp [dot]) (by simp [dot])
      (by simp [dot]) (by simp [dot]) (by simp [dot]) (by simp [det3, dot, cross]),
    mkFrame ![0, 1, 0] ![0, 0, 1] ![1, 0, 0] (by simp [dot]) (by simp [dot]) (by simp [dot])
      (by simp [dot]) (by simp [dot]) (by simp [dot]) (by simp [det3, dot, cross]),
    mkFrame ![0, 1, 0] ![0, 0, -1] ![-1, 0, 0] (by simp [dot]) (by simp [dot]) (by simp [dot])
      (by simp [dot]) (by simp [dot]) (by simp [dot]) (by simp [det3, dot, cross]),
    mkFrame ![0, 0, 1] ![1, 0, 0] ![0, 1, 0] (by simp [dot]) (by simp [dot]) (by simp [dot])
      (by simp [dot]) (by simp [dot]) (by simp [dot]) (by simp [det3, dot, cross]),
    mkFrame ![0, 0, 1] ![-1, 0, 0] ![0, -1, 0] (by simp [dot]) (by simp [dot]) (by simp [dot])
      (by simp [dot]) (by simp [dot]) (by simp [dot]) (by simp [det3, dot, cross])]

/-- The permutation of the face centers induced by `cubeF i`. -/
def cubeSig : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 2, 3, 5, 4], ![2, 3, 4, 5, 0, 1], ![3, 2, 4, 5, 1, 0],
    ![4, 5, 0, 1, 2, 3], ![5, 4, 0, 1, 3, 2]]

/-- Its inverse. -/
def cubeTau : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 2, 3, 5, 4], ![4, 5, 0, 1, 2, 3], ![5, 4, 1, 0, 2, 3],
    ![2, 3, 4, 5, 0, 1], ![2, 3, 5, 4, 1, 0]]

lemma cubeSig_tau (i j : Fin 6) : cubeSig i (cubeTau i j) = j := by
  fin_cases i <;> fin_cases j <;> decide

lemma cubeSig_zero (i : Fin 6) : cubeSig i 0 = i := by fin_cases i <;> decide

lemma cubeF_act (i j : Fin 6) : (cubeF i).act (cubeC j) = cubeC (cubeSig i j) := by
  fin_cases i <;> fin_cases j <;> funext k <;> fin_cases k <;>
    simp [cubeF, cubeC, cubeSig, mkFrame, frameId, Frame.act, comb]

/-- The six-`n`-gon optimal circumradius `arctan(1 / cos(π/n))`. -/
def R6 (n : ℕ) : ℝ := Real.arctan (1 / Real.cos (π / n))

lemma R6_trig (hn : 3 ≤ n) : 0 < cos (R6 n) ∧ sin (R6 n) * cn n = cos (R6 n) := by
  have hc : 0 < cos (R6 n) := Real.cos_arctan_pos _
  refine ⟨hc, ?_⟩
  have ht : Real.tan (R6 n) = 1 / cn n := Real.tan_arctan _
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' (cn_pos hn).ne'] at ht
  linarith

/-- The `n`-gon in face `0` (center `e_z`). -/
def cubeP0 (n : ℕ) : RegularNGon n (R6 n) := ⟨rotZ (-(π / n))⟩

lemma cubeP0_cell (hn : 3 ≤ n) (h4 : 4 ∣ n) : InCell cubeC 0 (cubeP0 n) := by
  obtain ⟨m, hm⟩ := h4
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hnm : n = 4 * m := hm
  obtain ⟨hc, hrel⟩ := R6_trig hn
  have hl := lam_pos hn (R := R6 n)
    (Real.arctan_pos.mpr (by have := cn_pos hn; unfold cn at this; positivity))
    (Real.arctan_lt_pi_div_two _)
  have hμ : 0 < lam n (R6 n) * cos (R6 n) := by positivity
  have e1 : 2 * π * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π / 2 := by push_cast; ring
  have e2 : 2 * π * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π := by push_cast; ring
  have e3 : 2 * π * ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π / 2 + π := by push_cast; ring
  -- contact normals toward `e_x, e_y, -e_x, -e_y`
  have hx2 : ∀ x ∈ (cubeP0 n).openInterior, 0 < dot (cubeC 0 - cubeC 2) x := by
    intro x hx
    refine pos_of_normal (k := ((0 * m : ℕ) : ℤ)) hμ ?_ hx
    rw [cubeP0, normal_rotZ, theta_mul (by omega) hnm hm0, mul_smul]
    congr 1; funext i; fin_cases i <;> simp [cubeC, hrel]
  have hx4 : ∀ x ∈ (cubeP0 n).openInterior, 0 < dot (cubeC 0 - cubeC 4) x := by
    intro x hx
    refine pos_of_normal (k := ((1 * m : ℕ) : ℤ)) hμ ?_ hx
    rw [cubeP0, normal_rotZ, theta_mul (by omega) hnm hm0, e1, mul_smul]
    congr 1; funext i; fin_cases i <;> simp [cubeC, hrel]
  have hx3 : ∀ x ∈ (cubeP0 n).openInterior, 0 < dot (cubeC 0 - cubeC 3) x := by
    intro x hx
    refine pos_of_normal (k := ((2 * m : ℕ) : ℤ)) hμ ?_ hx
    rw [cubeP0, normal_rotZ, theta_mul (by omega) hnm hm0, e2, mul_smul]
    congr 1; funext i; fin_cases i <;> simp [cubeC, hrel]
  have hx5 : ∀ x ∈ (cubeP0 n).openInterior, 0 < dot (cubeC 0 - cubeC 5) x := by
    intro x hx
    refine pos_of_normal (k := ((3 * m : ℕ) : ℤ)) hμ ?_ hx
    rw [cubeP0, normal_rotZ, theta_mul (by omega) hnm hm0, e3, cos_add_pi, sin_add_pi,
      cos_pi_div_two, sin_pi_div_two, mul_smul]
    congr 1; funext i; fin_cases i <;> simp [cubeC, hrel]
  intro j hj x hx
  fin_cases j
  · exact absurd rfl hj
  · -- the opposite face: `2 e_z = (e_z - e_x) + (e_z + e_x)`
    have h2 := hx2 x hx; have h3 := hx3 x hx
    have : dot (cubeC 0 - cubeC 1) x = dot (cubeC 0 - cubeC 2) x + dot (cubeC 0 - cubeC 3) x := by
      simp [cubeC, dot]; ring
    simp only [Fin.isValue, Fin.mk_one] at this ⊢
    linarith
  · exact hx2 x hx
  · exact hx3 x hx
  · exact hx4 x hx
  · exact hx5 x hx

/-- The six cube-face `n`-gons. -/
def cubePoly (n : ℕ) (i : Fin 6) : RegularNGon n (R6 n) := (cubeP0 n).rotate (cubeF i)

lemma cubePoly_cell (hn : 3 ≤ n) (h4 : 4 ∣ n) (i : Fin 6) : InCell cubeC i (cubePoly n i) := by
  have := (cubeP0_cell hn h4).rotate (cubeF i) (cubeSig i) (cubeTau i) (cubeSig_tau i)
    (cubeF_act i)
  rwa [cubeSig_zero] at this

/-- **Six `n`-gons, `4 ∣ n`: attainment.** -/
theorem six_ngon_attained (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    Nonempty (NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) :=
  ⟨⟨cubePoly n, disjoint_of_cells cubeC (cubePoly n) (cubePoly_cell hn h4)⟩⟩

/-- **Five `n`-gons, `4 ∣ n`: attainment** (five faces of the cube). -/
theorem five_ngon_attained (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    Nonempty (NGonPacking n 5 (Real.arctan (1 / Real.cos (π / n)))) :=
  ⟨⟨fun i => cubePoly n (Fin.castSucc i), fun _ _ hij =>
    disjoint_of_cells cubeC (cubePoly n) (cubePoly_cell hn h4) _ _
      (fun h => hij (Fin.castSucc_injective _ h))⟩⟩

end

end NGonN3
