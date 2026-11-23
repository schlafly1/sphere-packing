/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Attainment of the four-, five- and six-`n`-gon bounds.

* `3 ∣ n`: four `n`-gons of circumradius `arctan(√2 / cos(π/n))` inscribed in the four faces of
  the regular tetrahedron (each `n`-gon has three edges on the edges of its face).
* `4 ∣ n`: six (or five) `n`-gons of circumradius `arctan(1 / cos(π/n))` inscribed in the faces
  of the cube (each `n`-gon has four edges on the edges of its face).

Disjointness: every `n`-gon lies in the Voronoi cell of its center among the face centers
(`InCell`); the open cells of distinct centers are disjoint.
-/
module

public import NGonN3.Many.Cap
public meta import NGonN3.Many.Cap

@[expose] public section

namespace NGonN3

noncomputable section

open Real

variable {n : ℕ} {R : ℝ}

/-- `P` lies in the open Voronoi cell of `t i` among the points `t j`. -/
def InCell {N : ℕ} (t : Fin N → Vec3) (i : Fin N) (P : RegularNGon n R) : Prop :=
  ∀ j, j ≠ i → ∀ x ∈ P.openInterior, 0 < dot (t i - t j) x

lemma disjoint_of_cells {N : ℕ} (t : Fin N → Vec3) (poly : Fin N → RegularNGon n R)
    (h : ∀ i, InCell t i (poly i)) : ∀ i j, i ≠ j → DisjointInteriors (poly i) (poly j) := by
  intro i j hij
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hi hj
  have h1 := h i j hij.symm x hi
  have h2 := h j i hij x hj
  rw [dot_sub_left] at h1 h2
  linarith

lemma pos_of_normal {P : RegularNGon n R} {k : ℤ} {μ : ℝ} {w : Vec3} (hμ : 0 < μ)
    (h : P.normal k = μ • w) {x : Vec3} (hx : x ∈ P.openInterior) : 0 < dot w x := by
  have := hx.2 k
  rw [h, dot_smul_left] at this
  exact pos_of_mul_pos_right this hμ.le

/-- Rotating an `n`-gon in a cell by a rotation that permutes the points. -/
lemma InCell.rotate {N : ℕ} {t : Fin N → Vec3} {P : RegularNGon n R} {i : Fin N}
    (hP : InCell t i P) (G : Frame) (σ τ : Fin N → Fin N) (hστ : ∀ j, σ (τ j) = j)
    (hact : ∀ j, G.act (t j) = t (σ j)) : InCell t (σ i) (P.rotate G) := by
  intro j' hj' x hx
  set y := G.inv.act x
  have hxy : x = G.act y := (G.act_inv_act x).symm
  clear_value y
  subst hxy
  have hy : y ∈ P.openInterior := by
    refine ⟨?_, fun k => ?_⟩
    · have := hx.1; simp only [UnitSphere, Set.mem_ofPred_eq, Frame.act_dot] at this ⊢; exact this
    · have := hx.2 k; rwa [RegularNGon.normal_rotate, Frame.act_dot] at this
  have hj : τ j' ≠ i := by
    intro h; apply hj'; rw [← h, hστ]
  have := hP (τ j') hj y hy
  rw [← hστ j', ← hact, ← hact, ← Frame.act_sub, Frame.act_dot]
  exact this

/-- The edge normals of `⟨rotZ (-π/n)⟩`, in terms of `θ_k`. -/
lemma rotZ_neg_act_nvec (n : ℕ) (R : ℝ) (k : ℤ) :
    (rotZ (-(π / n))).act (nvec n R k) =
      ![-(cos R * cos (theta n k)), -(cos R * sin (theta n k)), sin R * cn n] := by
  have h := sin_sq_add_cos_sq (π / n)
  funext i
  induction i using fin3_cases' <;>
    simp only [Frame.act, comb, rotZ, nvec, phi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, cos_add, sin_add, cos_neg,
      sin_neg]
  · linear_combination (-(cos R * cos (theta n k))) * h
  · linear_combination (-(cos R * sin (theta n k))) * h
  · ring

lemma normal_rotZ (n : ℕ) (R : ℝ) (k : ℤ) :
    (⟨rotZ (-(π / n))⟩ : RegularNGon n R).normal k =
      lam n R • ![-(cos R * cos (theta n k)), -(cos R * sin (theta n k)), sin R * cn n] := by
  rw [RegularNGon.normal_eq, rotZ_neg_act_nvec]

lemma theta_mul {n m d : ℕ} (hn : n ≠ 0) (hnm : n = d * m) (hm : m ≠ 0) (j : ℕ) :
    theta n ((j * m : ℕ) : ℤ) = 2 * π * j / d := by
  have hd : d ≠ 0 := by rintro rfl; simp at hnm; omega
  unfold theta; rw [hnm]; push_cast
  field_simp

/-! ### The tetrahedron -/

/-- The four face centers of the regular tetrahedron with one center at the north pole. -/
def tetC : Fin 4 → Vec3 :=
  ![![0, 0, 1], ![2 * √2 / 3, 0, -1 / 3], ![-(√2 / 3), √2 * √3 / 3, -1 / 3],
    ![-(√2 / 3), -(√2 * √3 / 3), -1 / 3]]

lemma s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma tetC_dot (i j : Fin 4) : dot (tetC i) (tetC j) = if i = j then 1 else -1 / 3 := by
  have h2 := s2; have h3 := s3
  fin_cases i <;> fin_cases j <;> simp [tetC, dot] <;> ring_nf <;> rw [h2] <;>
    try rw [h3]
  all_goals norm_num

lemma tetC_sum : tetC 0 + tetC 1 + tetC 2 + tetC 3 = 0 := by
  funext i; fin_cases i <;> simp [tetC] <;> ring

/-- The half-turn about `a + b` swaps `a ↔ b` and `c ↔ d` (tetrahedral Gram matrix). -/
lemma halfTurn_tetra {a b c d : Vec3} (haa : dot a a = 1) (hbb : dot b b = 1)
    (hab : dot a b = -1 / 3) (hac : dot a c = -1 / 3) (hbc : dot b c = -1 / 3)
    (had : dot a d = -1 / 3) (hbd : dot b d = -1 / 3) (hs : a + b + c + d = 0) :
    halfTurn (a + b) (3 / 2) a = b ∧ halfTurn (a + b) (3 / 2) b = a ∧
      halfTurn (a + b) (3 / 2) c = d ∧ halfTurn (a + b) (3 / 2) d = c := by
  have hd : d = -(a + b + c) := by rw [← sub_eq_zero, sub_neg_eq_add]; rw [← hs]; abel
  have hba : dot b a = -1 / 3 := by rw [dot_comm]; exact hab
  unfold halfTurn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dot_add_left, haa, hba]; funext i; simp; ring
  · rw [dot_add_left, hab, hbb]; funext i; simp; ring
  · rw [dot_add_left, hac, hbc, hd]; funext i; simp; ring
  · rw [dot_add_left, had, hbd]; rw [hd]; funext i; simp; ring

lemma tet_hc (l : Fin 4) (hl : l ≠ 0) : 3 / 2 * dot (tetC 0 + tetC l) (tetC 0 + tetC l) = 2 := by
  rw [dot_add_left, dot_add_right, dot_add_right, tetC_dot, tetC_dot, tetC_dot, tetC_dot]
  simp [hl, Ne.symm hl]; norm_num

/-- The half-turn about the midpoint of the edge between faces `0` and `l`. -/
def tetH (l : Fin 4) (hl : l ≠ 0) : Frame := halfFrame (tetC 0 + tetC l) (3 / 2) (tet_hc l hl)

/-- The double transposition induced by `tetH l`. -/
def tetSig : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

lemma tetSig_inv (l j : Fin 4) : tetSig l (tetSig l j) = j := by
  fin_cases l <;> fin_cases j <;> decide

lemma tetH_act (l : Fin 4) (hl : l ≠ 0) (j : Fin 4) : (tetH l hl).act (tetC j) = tetC (tetSig l j) := by
  unfold tetH; rw [halfFrame_act]
  have g := tetC_dot
  have hs := tetC_sum
  fin_cases l
  · exact absurd rfl hl
  · obtain ⟨h1, h2, h3, h4⟩ := halfTurn_tetra (a := tetC 0) (b := tetC 1) (c := tetC 2) (d := tetC 3)
      (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g])
      (by simp [g]) hs
    fin_cases j <;> simpa [tetSig]
  · obtain ⟨h1, h2, h3, h4⟩ := halfTurn_tetra (a := tetC 0) (b := tetC 2) (c := tetC 1) (d := tetC 3)
      (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g])
      (by simp [g]) (by rw [← hs]; abel)
    fin_cases j <;> simpa [tetSig]
  · obtain ⟨h1, h2, h3, h4⟩ := halfTurn_tetra (a := tetC 0) (b := tetC 3) (c := tetC 1) (d := tetC 2)
      (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g])
      (by simp [g]) (by rw [← hs]; abel)
    fin_cases j <;> simpa [tetSig]

/-- The four-`n`-gon optimal circumradius `arctan(√2 / cos(π/n))`. -/
def R4 (n : ℕ) : ℝ := Real.arctan (√2 / Real.cos (π / n))

lemma R4_trig (hn : 3 ≤ n) : 0 < cos (R4 n) ∧ sin (R4 n) * cn n = √2 * cos (R4 n) := by
  have hc : 0 < cos (R4 n) := Real.cos_arctan_pos _
  refine ⟨hc, ?_⟩
  have ht : Real.tan (R4 n) = √2 / cn n := Real.tan_arctan _
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' (cn_pos hn).ne'] at ht
  linarith

/-- The `n`-gon in face `0`. -/
def tetP0 (n : ℕ) : RegularNGon n (R4 n) := ⟨rotZ (-(π / n))⟩

lemma tetP0_cell (hn : 3 ≤ n) (h3 : 3 ∣ n) : InCell tetC 0 (tetP0 n) := by
  obtain ⟨m, hm⟩ := h3
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hnm : n = 3 * m := hm
  obtain ⟨hc, hrel⟩ := R4_trig hn
  have hl := lam_pos hn (R := R4 n) (Real.arctan_pos.mpr (by have := cn_pos hn; unfold cn at this; positivity))
    (Real.arctan_lt_pi_div_two _)
  have h2 := s2
  have hcos23 : cos (2 * π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -1 / 2 := by
    rw [show 2 * π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π - π / 3 by push_cast; ring, cos_pi_sub, cos_pi_div_three]; ring
  have hsin23 : sin (2 * π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = √3 / 2 := by
    rw [show 2 * π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π - π / 3 by push_cast; ring, sin_pi_sub, sin_pi_div_three]
  have hcos43 : cos (2 * π * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -1 / 2 := by
    rw [show 2 * π * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π / 3 + π by push_cast; ring, cos_add_pi, cos_pi_div_three]; ring
  have hsin43 : sin (2 * π * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(√3 / 2) := by
    rw [show 2 * π * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π / 3 + π by push_cast; ring, sin_add_pi, sin_pi_div_three]
  have hμ : 0 < lam n (R4 n) * (3 / 4 * √2 * cos (R4 n)) := by positivity
  intro j hj x hx
  fin_cases j
  · exact absurd rfl hj
  · -- edge `0`
    refine pos_of_normal (k := ((0 * m : ℕ) : ℤ)) hμ ?_ hx
    rw [tetP0, normal_rotZ, theta_mul (by omega) hnm hm0, mul_smul]
    congr 1
    funext i; fin_cases i <;> simp [tetC, hrel] <;> ring_nf <;> rw [h2] <;> ring
  · refine pos_of_normal (k := ((1 * m : ℕ) : ℤ)) hμ ?_ hx
    rw [tetP0, normal_rotZ, theta_mul (by omega) hnm hm0, hcos23, hsin23, mul_smul]
    congr 1
    funext i; fin_cases i <;> simp [tetC, hrel] <;> ring_nf <;> rw [h2] <;> ring
  · refine pos_of_normal (k := ((2 * m : ℕ) : ℤ)) hμ ?_ hx
    rw [tetP0, normal_rotZ, theta_mul (by omega) hnm hm0, hcos43, hsin43, mul_smul]
    congr 1
    funext i; fin_cases i <;> simp [tetC, hrel] <;> ring_nf <;> rw [h2] <;> ring

/-- The four tetrahedron-face `n`-gons. -/
def tetPoly (n : ℕ) (l : Fin 4) : RegularNGon n (R4 n) :=
  if hl : l = 0 then tetP0 n else (tetP0 n).rotate (tetH l hl)

lemma tetPoly_cell (hn : 3 ≤ n) (h3 : 3 ∣ n) (l : Fin 4) : InCell tetC l (tetPoly n l) := by
  by_cases hl : l = 0
  · subst hl; simpa [tetPoly] using tetP0_cell hn h3
  · have := (tetP0_cell hn h3).rotate (tetH l hl) (tetSig l) (tetSig l) (tetSig_inv l)
      (tetH_act l hl)
    have h0 : tetSig l 0 = l := by fin_cases l <;> first | exact absurd rfl hl | rfl
    rw [h0] at this
    simpa [tetPoly, hl] using this

lemma tetPoly_center (l : Fin 4) : (tetPoly n l).center = tetC l := by
  have h0 : (tetP0 n).center = tetC 0 := by
    funext i; induction i using fin3_cases' <;> simp [tetP0, RegularNGon.center, rotZ, tetC]
  by_cases hl : l = 0
  · subst hl; simpa [tetPoly] using h0
  · simp only [tetPoly, hl, dite_false, RegularNGon.center_rotate, h0, tetH_act]
    fin_cases l <;> first | exact absurd rfl hl | rfl

/-- The tetrahedral packing. -/
def tetPacking (hn : 3 ≤ n) (h3 : 3 ∣ n) : NGonPacking n 4 (R4 n) :=
  ⟨tetPoly n, disjoint_of_cells tetC (tetPoly n) (tetPoly_cell hn h3)⟩

/-- **Four `n`-gons, `3 ∣ n`: attainment.** -/
theorem four_ngon_attained (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    Nonempty (NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) :=
  ⟨tetPacking hn h3⟩

end

end NGonN3
