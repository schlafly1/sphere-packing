/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Uniqueness of the optimal four-`n`-gon packing (`3 ∣ n`) and six-`n`-gon packing (`4 ∣ n`).

The centers of an optimal packing form a regular tetrahedron (resp. `±` an orthonormal frame), so
some rotation carries the centers of the model packing onto them; every `n`-gon attains the
center bound with a neighbor, so tangency fixes its orientation (`congruent_of_tangent`).
-/
module

public import NGonN3.Many.Centers
public meta import NGonN3.Many.Centers
public import NGonN3.Many.Tangent
public meta import NGonN3.Many.Tangent

@[expose] public section

namespace NGonN3

noncomputable section

open Real

variable {n : ℕ}

/-- Vectors with the same inner products against a basis are equal. -/
lemma eq_of_dots {a b c x y : Vec3} (hdet : det3 a b c ≠ 0) (ha : dot x a = dot y a)
    (hb : dot x b = dot y b) (hc : dot x c = dot y c) : x = y := by
  set v := x - y
  have hva : dot v a = 0 := by simp only [v, dot_sub_left]; linarith
  have hvb : dot v b = 0 := by simp only [v, dot_sub_left]; linarith
  have hvc : dot v c = 0 := by simp only [v, dot_sub_left]; linarith
  have h := congrArg (fun z => dot z v) (cramer a b c v)
  simp only [dot_smul_left, dot_add_left] at h
  rw [dot_comm a v, dot_comm b v, dot_comm c v, hva, hvb, hvc] at h
  simp only [mul_zero, add_zero] at h
  have hvv : dot v v = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hdet
    · exact h'
  exact sub_eq_zero.mp (eq_zero_of_dot_self_eq_zero v hvv)

/-- A permutation from a covering by an injective family. -/
lemma exists_perm_of_mem {N : ℕ} (c t : Fin N → Vec3) (G : Frame) (hinj : Function.Injective c)
    (hmem : ∀ i, ∃ j, c i = G.act (t j)) : ∃ σ : Equiv.Perm (Fin N), ∀ i, c i = G.act (t (σ i)) := by
  choose f hf using hmem
  have finj : Function.Injective f := by
    intro i i' h; apply hinj; rw [hf i, hf i', h]
  exact ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩, fun i => hf i⟩

/-! ### The tetrahedron -/

/-- A unit vector at inner product `-1/3` from two vertices of a regular tetrahedron is one of the
other two. -/
lemma tetra_third {b : Fin 4 → Vec3} (hb : ∀ i j, dot (b i) (b j) = if i = j then 1 else -1 / 3)
    {w : Vec3} (hw : dot w w = 1) (h0 : dot w (b 0) = -1 / 3) (h1 : dot w (b 1) = -1 / 3) :
    w = b 2 ∨ w = b 3 := by
  have g : ∀ i j, i ≠ j → dot (b i) (b j) = -1 / 3 := fun i j h => by rw [hb]; simp [h]
  have u : ∀ i, dot (b i) (b i) = 1 := fun i => by rw [hb]; simp
  have hdet : det3 (b 0) (b 1) (b 2) ≠ 0 := by
    have := det3_sq_gram (b 0) (b 1) (b 2)
    rw [u, u, u, g 0 1 (by decide), g 1 2 (by decide), g 0 2 (by decide)] at this
    intro h; rw [h] at this; norm_num at this
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    apply eq_zero_of_dot_self_eq_zero
    simp only [dot_add_left, dot_add_right]
    rw [u, u, u, u, g 0 1 (by decide), g 0 2 (by decide), g 0 3 (by decide), g 1 0 (by decide),
      g 1 2 (by decide), g 1 3 (by decide), g 2 0 (by decide), g 2 1 (by decide),
      g 2 3 (by decide), g 3 0 (by decide), g 3 1 (by decide), g 3 2 (by decide)]
    norm_num
  have hb3 : b 3 = -(b 0 + b 1 + b 2) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hsum
  set a := dot w (b 2)
  have h3 : dot w (b 3) = 2 / 3 - a := by
    rw [hb3, dot_neg_right, dot_add_right, dot_add_right, h0, h1]; ring
  -- tight frame: `w = (3/4) Σ ⟨w, b_j⟩ b_j`
  have htight : w = (3 / 4 : ℝ) • ((-1 / 3 : ℝ) • b 0 + (-1 / 3 : ℝ) • b 1 + a • b 2 +
      (2 / 3 - a) • b 3) := by
    apply eq_of_dots hdet
    · simp only [dot_smul_left, dot_add_left]
      rw [h0, u, g 1 0 (by decide), g 2 0 (by decide), g 3 0 (by decide)]; ring
    · simp only [dot_smul_left, dot_add_left]
      rw [h1, u, g 0 1 (by decide), g 2 1 (by decide), g 3 1 (by decide)]; ring
    · simp only [dot_smul_left, dot_add_left]
      rw [u, g 0 2 (by decide), g 1 2 (by decide), g 3 2 (by decide)]; ring
  have hq : (a - 1) * (3 * a + 1) = 0 := by
    have e : dot ((3 / 4 : ℝ) • ((-1 / 3 : ℝ) • b 0 + (-1 / 3 : ℝ) • b 1 + a • b 2 +
        (2 / 3 - a) • b 3)) w = 1 := by rw [← htight]; exact hw
    simp only [dot_smul_left, dot_add_left] at e
    rw [dot_comm (b 0) w, dot_comm (b 1) w, dot_comm (b 2) w, dot_comm (b 3) w, h0, h1, h3] at e
    linarith
  rcases mul_eq_zero.mp hq with ha | ha
  · left
    have ha1 : a = 1 := by linarith
    have : dot (w - b 2) (w - b 2) = 0 := by
      simp only [dot_sub_left, dot_sub_right]
      rw [hw, u, dot_comm (b 2) w]; change 1 - a - (a - 1) = 0; rw [ha1]; ring
    exact sub_eq_zero.mp (eq_zero_of_dot_self_eq_zero _ this)
  · right
    apply eq_of_dots hdet
    · rw [h0, g 3 0 (by decide)]
    · rw [h1, g 3 1 (by decide)]
    · rw [g 3 2 (by decide)]; change a = _; linarith

/-- Optimal four-`n`-gon packings are congruent to the tetrahedral one. -/
theorem four_congruent_tet (hn : 3 ≤ n) (h3 : 3 ∣ n) (P : NGonPacking n 4 (R4 n)) :
    P.Congruent (tetPacking hn h3) := by
  have hR0 := R4_pos (n := n) hn
  have hR1 : R4 n < π / 2 := Real.arctan_lt_pi_div_two _
  have hd := four_ngon_optimal_centers hn P
  set c : Fin 4 → Vec3 := fun i => (P.poly i).center with hcdef
  have hu : ∀ i, dot (c i) (c i) = 1 := fun i => (P.poly i).center_unit
  have hg : ∀ i j, dot (c i) (c j) = if i = j then 1 else -1 / 3 := by
    intro i j; split_ifs with h
    · subst h; exact hu i
    · exact hd i j h
  -- a rotation carrying `tetC 0, tetC 1` to `c 0, c 1`
  have ht := tetC_dot
  obtain ⟨G, hG0, hG1⟩ := exists_frame_map (tetC 0) (tetC 1) (c 0) (c 1)
    (by rw [hu, ht]; simp) (by rw [hu, ht]; simp) (by rw [hg, ht])
    (by rw [ht]; simp) (by rw [ht, ht, ht]; norm_num)
  set b : Fin 4 → Vec3 := fun j => G.act (tetC j)
  have hb : ∀ i j, dot (b i) (b j) = if i = j then 1 else -1 / 3 := by
    intro i j; simp only [b, Frame.act_dot, ht]
  have hinj : Function.Injective c := by
    intro i j h
    by_contra hij
    have := hd i j hij
    change dot (c i) (c j) = _ at this
    rw [h, hu] at this; norm_num at this
  have hmem : ∀ i, ∃ j, c i = G.act (tetC j) := by
    intro i
    fin_cases i
    · exact ⟨0, hG0.symm⟩
    · exact ⟨1, hG1.symm⟩
    · show ∃ j, c 2 = G.act (tetC j)
      rcases tetra_third hb (hu 2) (by
          show dot (c 2) (G.act (tetC 0)) = _; rw [hG0, hg]; simp)
        (by show dot (c 2) (G.act (tetC 1)) = _; rw [hG1, hg]; simp) with h | h
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    · show ∃ j, c 3 = G.act (tetC j)
      rcases tetra_third hb (hu 3) (by
          show dot (c 3) (G.act (tetC 0)) = _; rw [hG0, hg]; simp)
        (by show dot (c 3) (G.act (tetC 1)) = _; rw [hG1, hg]; simp) with h | h
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_mem c tetC G hinj hmem
  refine congruent_of_tangent hn hR0 hR1 P (tetPacking hn h3) G σ ?_ ?_
  · intro i
    show c i = _
    rw [hσ i]; simp [tetPacking, tetPoly_center]
  · intro i
    obtain ⟨hc, hrel⟩ := R4_trig (n := n) hn
    have hgc : gcap n (R4 n) = 3 * cos (R4 n) ^ 2 := by
      unfold gcap; have h2 := s2
      have : (sin (R4 n) * cn n) ^ 2 = (√2 * cos (R4 n)) ^ 2 := by rw [hrel]
      rw [mul_pow, mul_pow, h2] at this; linarith
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, Ne.symm h⟩
    refine ⟨j, hj, ?_⟩
    change (1 + dot (c i) (c j)) * _ = _
    rw [show dot (c i) (c j) = -1 / 3 from hd i j hj.symm, hgc]; ring

/-- **Four `n`-gons, `3 ∣ n`: uniqueness.** Any two optimal packings are congruent. -/
theorem four_ngon_unique (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (P Q : NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) : P.Congruent Q :=
  (four_congruent_tet hn h3 P).trans (four_congruent_tet hn h3 Q).symm

/-! ### The cube -/

lemma cubePoly_center (j : Fin 6) : (cubePoly n j).center = cubeC j := by
  have h0 : (cubeP0 n).center = cubeC 0 := by
    funext i; induction i using fin3_cases' <;> simp [cubeP0, RegularNGon.center, rotZ, cubeC]
  rw [cubePoly, RegularNGon.center_rotate, h0, cubeF_act, cubeSig_zero]

/-- The cube packing. -/
def cubePacking (hn : 3 ≤ n) (h4 : 4 ∣ n) : NGonPacking n 6 (R6 n) :=
  ⟨cubePoly n, disjoint_of_cells cubeC (cubePoly n) (cubePoly_cell hn h4)⟩

/-- A unit vector with `y₀, y₂ ∈ {0, ±1}` is one of the six `±e`. -/
lemma signed_axis {y : Vec3} (hy : dot y y = 1) (h0 : y 0 = 0 ∨ y 0 = 1 ∨ y 0 = -1)
    (h2 : y 2 = 0 ∨ y 2 = 1 ∨ y 2 = -1) : ∃ j, y = cubeC j := by
  simp only [dot] at hy
  have sq0 := mul_self_nonneg (y 0); have sq1 := mul_self_nonneg (y 1)
  have sq2 := mul_self_nonneg (y 2)
  have z : ∀ t : ℝ, t * t = 0 → t = 0 := fun t ht => mul_self_eq_zero.mp ht
  have pm : ∀ t : ℝ, t * t = 1 → t = 1 ∨ t = -1 := fun t ht => by
    have : (t - 1) * (t + 1) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have v : ∀ a b c : ℝ, y 0 = a → y 1 = b → y 2 = c → y = ![a, b, c] := by
    intro a b c ha hb hc; funext i; induction i using fin3_cases' <;> simp [ha, hb, hc]
  rcases h2 with h2 | h2 | h2
  · rw [h2] at hy
    rcases h0 with h0 | h0 | h0
    · rw [h0] at hy
      rcases pm (y 1) (by linarith) with h1 | h1
      · exact ⟨4, by rw [v 0 1 0 h0 h1 h2]; simp [cubeC]⟩
      · exact ⟨5, by rw [v 0 (-1) 0 h0 h1 h2]; simp [cubeC]⟩
    · rw [h0] at hy
      have h1 := z (y 1) (by linarith)
      exact ⟨2, by rw [v 1 0 0 h0 h1 h2]; simp [cubeC]⟩
    · rw [h0] at hy
      have h1 := z (y 1) (by linarith)
      exact ⟨3, by rw [v (-1) 0 0 h0 h1 h2]; simp [cubeC]⟩
  · rw [h2] at hy
    have h0' := z (y 0) (by linarith); have h1 := z (y 1) (by linarith)
    exact ⟨0, by rw [v 0 0 1 h0' h1 h2]; simp [cubeC]⟩
  · rw [h2] at hy
    have h0' := z (y 0) (by linarith); have h1 := z (y 1) (by linarith)
    exact ⟨1, by rw [v 0 0 (-1) h0' h1 h2]; simp [cubeC]⟩

lemma two_others : ∀ i : Fin 6, ∃ j₁ j₂, j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂ := by decide

/-- Optimal six-`n`-gon packings are congruent to the cube packing. -/
theorem six_congruent_cube (hn : 3 ≤ n) (h4 : 4 ∣ n) (P : NGonPacking n 6 (R6 n)) :
    P.Congruent (cubePacking hn h4) := by
  have hR0 := R6_pos (n := n) hn
  have hR1 : R6 n < π / 2 := Real.arctan_lt_pi_div_two _
  have hd := six_ngon_optimal_centers hn P
  set c : Fin 6 → Vec3 := fun i => (P.poly i).center with hcdef
  have hd' : ∀ i j, i ≠ j → dot (c i) (c j) = 0 ∨ dot (c i) (c j) = -1 := hd
  have hu : ∀ i, dot (c i) (c i) = 1 := fun i => (P.poly i).center_unit
  have h3 : ∀ a i, dot (c a) (c i) = 0 ∨ dot (c a) (c i) = 1 ∨ dot (c a) (c i) = -1 := by
    intro a i
    by_cases h : a = i
    · subst h; exact Or.inr (Or.inl (hu a))
    · rcases hd' a i h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  have hinj : Function.Injective c := by
    intro i j h
    by_contra hij
    rcases hd' i j hij with h' | h' <;> rw [h, hu] at h' <;> norm_num at h'
  have hperp : ∀ i, ∃ j, j ≠ i ∧ dot (c i) (c j) = 0 := by
    intro i
    by_contra hall
    push Not at hall
    have hneg : ∀ j, j ≠ i → c j = -c i := by
      intro j hj
      have hm : dot (c i) (c j) = -1 := (hd' i j (Ne.symm hj)).resolve_left (hall j hj)
      have : dot (c j + c i) (c j + c i) = 0 := by
        simp only [dot_add_left, dot_add_right]
        rw [hu, hu, dot_comm (c j) (c i), hm]; ring
      exact eq_neg_of_add_eq_zero_left (eq_zero_of_dot_self_eq_zero _ this)
    obtain ⟨j₁, j₂, h1, h2, h12⟩ := two_others i
    exact h12 (hinj ((hneg j₁ h1).trans (hneg j₂ h2).symm))
  obtain ⟨i₁, hi₁, hperp₁⟩ := hperp 0
  have hcc : dot (cross (c 0) (c i₁)) (cross (c 0) (c i₁)) = 1 := by
    rw [cross_dot_self, hu, hu, hperp₁]; ring
  set G := frameOf2 (c i₁) (cross (c 0) (c i₁)) (hu i₁) hcc (dot_cross_self_right _ _)
  have hGa : G.a = c i₁ := rfl
  have hGc : G.c = c 0 := by
    show cross (c i₁) (cross (c 0) (c i₁)) = c 0
    rw [cross_cross_right, hu, dot_comm, hperp₁, one_smul, zero_smul, sub_zero]
  have hmem : ∀ i, ∃ j, c i = G.act (cubeC j) := by
    intro i
    set y := G.tr (c i) with hy
    have hcy : c i = G.act y := (G.act_tr (c i)).symm
    have hyy : dot y y = 1 := by rw [hy, G.tr_dot]; exact hu i
    have hy0 : y 0 = dot (c i₁) (c i) := by
      rw [hy, ← hGa]; simp only [Frame.tr, Matrix.cons_val_zero]
    have hy2 : y 2 = dot (c 0) (c i) := by
      rw [hy, ← hGc]; simp only [Frame.tr, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    obtain ⟨j, hj⟩ := signed_axis hyy (hy0 ▸ h3 i₁ i) (hy2 ▸ h3 0 i)
    exact ⟨j, by rw [hcy, hj]⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_mem c cubeC G hinj hmem
  refine congruent_of_tangent hn hR0 hR1 P (cubePacking hn h4) G σ ?_ ?_
  · intro i
    show c i = _
    rw [hσ i]; simp [cubePacking, cubePoly_center]
  · intro i
    obtain ⟨hc, hrel⟩ := R6_trig (n := n) hn
    have hgc : gcap n (R6 n) = 2 * cos (R6 n) ^ 2 := by
      unfold gcap
      have : (sin (R6 n) * cn n) ^ 2 = cos (R6 n) ^ 2 := by rw [hrel]
      rw [mul_pow] at this; linarith
    obtain ⟨j, hj, h0⟩ := hperp i
    refine ⟨j, hj, ?_⟩
    change (1 + dot (c i) (c j)) * _ = _
    rw [h0, hgc]; ring

/-- **Six `n`-gons, `4 ∣ n`: uniqueness.** Any two optimal packings are congruent. -/
theorem six_ngon_unique (hn : 3 ≤ n) (h4 : 4 ∣ n)
    (P Q : NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) : P.Congruent Q :=
  (six_congruent_cube hn h4 P).trans (six_congruent_cube hn h4 Q).symm

end

end NGonN3
