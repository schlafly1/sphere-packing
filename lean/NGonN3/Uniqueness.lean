/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Uniqueness of the optimal packings at `R = R*(n)`.

* `optimal_is_model`: every packing at `R*` is the image of a model packing `modelPacking f`
  (one `n`-gon per lune, in corner `f i`), by the equality case of the dual-cone inequality and
  rigidity.
* Even `n`: both corners coincide up to a relabeling of the vertices (`model_even_congr`), so the
  optimal packing is unique (`n3_even_unique`); it is the prism (`n3_even_centers`).
* Odd `n`: the eight corner patterns fall into exactly two congruence classes, `A = (F,F,F)` and
  `B = (T,F,F)` (`n3_odd_classes`, `n3_odd_A_not_congr_B`), distinguished by the center inner
  products `(3z² - 1)/2` vs `-(1 + z²)/2`, `z ≠ 0` (`n3_odd_center_dots`).
-/
module

public import NGonN3.Construction
public meta import NGonN3.Construction

@[expose] public section

namespace NGonN3

noncomputable section

open Real RegularNGon

variable {n : ℕ}

/-! ### Every optimal packing is a model packing -/

/-- **Every optimal packing is (an image of) a lune packing.** -/
theorem optimal_is_model (hn : 3 ≤ n) (pk : ThreeNGonPacking n (Rstar n)) :
    ∃ (f : Fin 3 → Bool) (G : Frame) (s : Fin 3 → ℤ),
      pk.IsImage (modelPacking hn f) G (Equiv.refl _) s := by
  obtain ⟨u₀₁, u₁₂, u₂₀, h1, h2, h3, a0, a1, b1, b2, c2, c0, d01, d12, d20, hsum⟩ :=
    n3_equality_separators hn pk
  have hg := gg_pos hn
  set r := sqrt (gg n) with hr
  have hr2 : r * r = gg n := mul_self_sqrt hg.le
  obtain ⟨G, hGp, hGq⟩ := exists_frame_map (pp n) (qq n) (r • u₀₁) (-(r • u₂₀))
    (by rw [dot_smul_left, dot_smul_right, h1, pp_pp, ← hr2]; ring)
    (by rw [dot_neg_left, dot_neg_right, neg_neg, dot_smul_left, dot_smul_right, h3, qq_qq, ← hr2]
        ring)
    (by rw [dot_neg_right, dot_smul_left, dot_smul_right, dot_comm, d20, pp_qq hn, ← hr2]; ring)
    (by rw [pp_pp]; exact hg)
    (by rw [pp_pp, qq_qq, pp_qq hn]; nlinarith)
  let W : Fin 3 → Vec3 := ![u₀₁, u₁₂, u₂₀]
  have hGU : ∀ i, G.act (Uv n i) = r • W i := by
    intro i; fin_cases i
    · exact hGp
    · show G.act (qq n - pp n) = r • u₁₂
      have : u₁₂ = -u₂₀ - u₀₁ := by
        calc u₁₂ = (u₀₁ + u₁₂ + u₂₀) - u₂₀ - u₀₁ := by abel
          _ = -u₂₀ - u₀₁ := by rw [hsum]; abel
      rw [Frame.act_sub, hGq, hGp, this, smul_sub, smul_neg]
    · show G.act (-qq n) = r • u₂₀
      rw [Frame.act_neg, hGq, neg_neg]
  have hdat : ∀ i, (∀ k, 0 ≤ dot (W i) ((pk.poly i).vertex k)) ∧
      (∀ k, dot (W (i - 1)) ((pk.poly i).vertex k) ≤ 0) ∧ dot (W i) (W (i - 1)) = -1 / 2 ∧
      dot (W i) (W i) = 1 ∧ dot (W (i - 1)) (W (i - 1)) = 1 := by
    intro i; fin_cases i
    · exact ⟨a0, c0, by rw [dot_comm]; exact d20, h1, h3⟩
    · exact ⟨b1, a1, by rw [dot_comm]; exact d01, h2, h1⟩
    · exact ⟨c2, b2, by rw [dot_comm]; exact d12, h3, h2⟩
  have hce : ∀ i, ∃ (k : ℤ) (b : Bool),
      (pk.poly i).normal k = nrm n (Rstar n) • cond b (-W (i - 1)) (W i) ∧
      (pk.poly i).normal (k + (n / 2 : ℕ)) = nrm n (Rstar n) • cond b (W i) (-W (i - 1)) := by
    intro i
    obtain ⟨hp, hneg, hd, hu1, hu2⟩ := hdat i
    obtain ⟨k, hk | hk⟩ := cone_equality hn (pk.poly i) (W i) (-W (i - 1)) hp
      (neg_mem_dualCone _ hneg) hu1 (unit_neg hu2) (by rw [dot_neg_right, hd]; norm_num)
    · exact ⟨k, false, hk.1.symm, hk.2.symm⟩
    · exact ⟨k, true, hk.1.symm, hk.2.symm⟩
  choose k b hk using hce
  have key : ∀ (i : Fin 3) (c : Bool),
      nrm n (Rstar n) • cond c (-W (i - 1)) (W i) =
        G.act (lam n (Rstar n) • cond c (-Uv n (i - 1)) (Uv n i)) ∧
      nrm n (Rstar n) • cond c (W i) (-W (i - 1)) =
        G.act (lam n (Rstar n) • cond c (Uv n i) (-Uv n (i - 1))) := by
    intro i c
    cases c
    · constructor
      · show _ • W i = G.act (_ • Uv n i)
        rw [Frame.act_smul, hGU, smul_smul]; rfl
      · show _ • (-W (i - 1)) = G.act (_ • (-Uv n (i - 1)))
        rw [Frame.act_smul, Frame.act_neg, hGU, smul_neg, smul_neg, smul_smul]; rfl
    · constructor
      · show _ • (-W (i - 1)) = G.act (_ • (-Uv n (i - 1)))
        rw [Frame.act_smul, Frame.act_neg, hGU, smul_neg, smul_neg, smul_smul]; rfl
      · show _ • W i = G.act (_ • Uv n i)
        rw [Frame.act_smul, hGU, smul_smul]; rfl
  refine ⟨b, G, k, ThreeNGonPacking.IsImage.of_normals hn ?_ ?_⟩
  · intro i
    show _ = G.act ((modelPoly hn i (b i)).normal 0)
    rw [modelPoly_normal0, (hk i).1, (key i (b i)).1]
  · intro i
    show _ = G.act ((modelPoly hn i (b i)).normal (n / 2 : ℕ))
    rw [modelPoly_normalm, (hk i).2, (key i (b i)).2]

theorem optimal_congruent_model (hn : 3 ≤ n) (pk : ThreeNGonPacking n (Rstar n)) :
    ∃ f : Fin 3 → Bool, pk.Congruent (modelPacking hn f) := by
  obtain ⟨f, G, s, h⟩ := optimal_is_model hn pk
  exact ⟨f, G, _, s, h⟩

/-! ### Relations between the models -/

/-- Rotating by `120°` permutes the lunes cyclically and keeps the corners. -/
lemma model_rot (hn : 3 ≤ n) (f g : Fin 3 → Bool) (hfg : ∀ j, g j = f (j + 1)) :
    (modelPacking hn f).Congruent (modelPacking hn g) := by
  have hc0 : ∀ (c : Bool) (j : Fin 3), (Rot hn).act (lam n (Rstar n) • cond c (-Uv n (j - 1)) (Uv n j))
      = lam n (Rstar n) • cond c (-Uv n j) (Uv n (j + 1)) := by
    intro c j; cases c <;>
      simp only [cond, Frame.act_smul, Frame.act_neg, Rot_U, sub_add_cancel]
  have hcm : ∀ (c : Bool) (j : Fin 3), (Rot hn).act (lam n (Rstar n) • cond c (Uv n j) (-Uv n (j - 1)))
      = lam n (Rstar n) • cond c (Uv n (j + 1)) (-Uv n j) := by
    intro c j; cases c <;>
      simp only [cond, Frame.act_smul, Frame.act_neg, Rot_U, sub_add_cancel]
  refine ⟨Rot hn, Equiv.subRight 1, 0, ThreeNGonPacking.IsImage.of_normals hn ?_ ?_⟩
  · intro i
    show (modelPoly hn i (f i)).normal 0 = (Rot hn).act ((modelPoly hn (i - 1) (g (i - 1))).normal 0)
    rw [hfg, sub_add_cancel, modelPoly_normal0, modelPoly_normal0, hc0, sub_add_cancel]
  · intro i
    show (modelPoly hn i (f i)).normal ((0 : ℤ) + ((n / 2 : ℕ) : ℤ)) =
      (Rot hn).act ((modelPoly hn (i - 1) (g (i - 1))).normal (n / 2 : ℕ))
    rw [zero_add, hfg, sub_add_cancel, modelPoly_normalm, modelPoly_normalm, hcm, sub_add_cancel]

lemma Hf_U (hn : 3 ≤ n) (j : Fin 3) : (Hf hn).act (Uv n j) = -Uv n (2 - j) := by
  fin_cases j
  · show (Hf hn).act (pp n) = -(-qq n); rw [Hf_pp, neg_neg]
  · show (Hf hn).act (qq n - pp n) = -(qq n - pp n); rw [Frame.act_sub, Hf_qq, Hf_pp, neg_sub]
  · show (Hf hn).act (-qq n) = -pp n; rw [Frame.act_neg, Hf_qq]

lemma fin3_idx1 (i : Fin 3) : 2 - -i = i - 1 := by fin_cases i <;> rfl
lemma fin3_idx2 (i : Fin 3) : 2 - (-i - 1) = i := by fin_cases i <;> rfl

/-- The half-turn about `p + q` reverses the lunes (`i ↦ -i`) and flips the corners. -/
lemma model_half (hn : 3 ≤ n) (f g : Fin 3 → Bool) (hfg : ∀ j, g j = !f (-j)) :
    (modelPacking hn f).Congruent (modelPacking hn g) := by
  have hc0 : ∀ (c : Bool) (i : Fin 3),
      (Hf hn).act (lam n (Rstar n) • cond (!c) (-Uv n (-i - 1)) (Uv n (-i)))
      = lam n (Rstar n) • cond c (-Uv n (i - 1)) (Uv n i) := by
    intro c i; cases c <;>
      simp only [Bool.not_false, Bool.not_true, cond, Frame.act_smul, Frame.act_neg, Hf_U, neg_neg,
        fin3_idx1, fin3_idx2]
  have hcm : ∀ (c : Bool) (i : Fin 3),
      (Hf hn).act (lam n (Rstar n) • cond (!c) (Uv n (-i)) (-Uv n (-i - 1)))
      = lam n (Rstar n) • cond c (Uv n i) (-Uv n (i - 1)) := by
    intro c i; cases c <;>
      simp only [Bool.not_false, Bool.not_true, cond, Frame.act_smul, Frame.act_neg, Hf_U, neg_neg,
        fin3_idx1, fin3_idx2]
  refine ⟨Hf hn, Equiv.neg _, 0, ThreeNGonPacking.IsImage.of_normals hn ?_ ?_⟩
  · intro i
    show (modelPoly hn i (f i)).normal 0 = (Hf hn).act ((modelPoly hn (-i) (g (-i))).normal 0)
    rw [hfg, neg_neg, modelPoly_normal0, modelPoly_normal0, hc0]
  · intro i
    show (modelPoly hn i (f i)).normal ((0 : ℤ) + ((n / 2 : ℕ) : ℤ)) =
      (Hf hn).act ((modelPoly hn (-i) (g (-i))).normal (n / 2 : ℕ))
    rw [zero_add, hfg, neg_neg, modelPoly_normalm, modelPoly_normalm, hcm]

/-- Class `A`: all three `n`-gons in the same corner of their lunes. -/
def modelA (hn : 3 ≤ n) : ThreeNGonPacking n (Rstar n) := modelPacking hn ![false, false, false]

/-- Class `B`: one `n`-gon flipped. -/
def modelB (hn : 3 ≤ n) : ThreeNGonPacking n (Rstar n) := modelPacking hn ![true, false, false]

lemma model_orbit3 (hn : 3 ≤ n) (a b c : Bool) :
    (modelPacking hn ![a, b, c]).Congruent (modelA hn) ∨
      (modelPacking hn ![a, b, c]).Congruent (modelB hn) := by
  unfold modelA modelB
  cases a <;> cases b <;> cases c
  · exact Or.inl (ThreeNGonPacking.Congruent.refl _)
  · exact Or.inr ((model_rot hn _ ![false, true, false] (by intro j; fin_cases j <;> rfl)).trans
      (model_rot hn _ _ (by intro j; fin_cases j <;> rfl)))
  · exact Or.inr (model_rot hn _ _ (by intro j; fin_cases j <;> rfl))
  · exact Or.inr (model_half hn _ _ (by intro j; fin_cases j <;> rfl))
  · exact Or.inr (ThreeNGonPacking.Congruent.refl _)
  · exact Or.inr ((model_rot hn _ ![false, true, true] (by intro j; fin_cases j <;> rfl)).trans
      (model_half hn _ _ (by intro j; fin_cases j <;> rfl)))
  · exact Or.inr ((model_half hn _ ![false, true, false] (by intro j; fin_cases j <;> rfl)).trans
      (model_rot hn _ _ (by intro j; fin_cases j <;> rfl)))
  · exact Or.inl (model_half hn _ _ (by intro j; fin_cases j <;> rfl))

lemma model_orbit (hn : 3 ≤ n) (f : Fin 3 → Bool) :
    (modelPacking hn f).Congruent (modelA hn) ∨ (modelPacking hn f).Congruent (modelB hn) := by
  have hf : f = ![f 0, f 1, f 2] := by funext j; fin_cases j <;> rfl
  have h := model_orbit3 hn (f 0) (f 1) (f 2)
  rwa [← hf] at h

/-- **Classification.** Every optimal packing is congruent to `A` or to `B`. -/
theorem n3_classes (hn : 3 ≤ n) (pk : ThreeNGonPacking n (Rstar n)) :
    pk.Congruent (modelA hn) ∨ pk.Congruent (modelB hn) := by
  obtain ⟨f, hf⟩ := optimal_congruent_model hn pk
  rcases model_orbit hn f with h | h
  · exact Or.inl (hf.trans h)
  · exact Or.inr (hf.trans h)

/-! ### Even `n`: uniqueness -/

/-- For even `n` the two corners of a lune give the same `n`-gon (relabeled by `⌊n/2⌋`). -/
lemma model_even_congr (hn : 3 ≤ n) (he : Even n) (f : Fin 3 → Bool) :
    (modelPacking hn f).Congruent (modelA hn) := by
  have hmm : ((n / 2 : ℕ) : ℤ) + ((n / 2 : ℕ) : ℤ) = 0 + n * 1 := by
    obtain ⟨t, ht⟩ := he; subst ht; omega
  refine ⟨frameId, Equiv.refl _, fun i => cond (f i) ((n / 2 : ℕ) : ℤ) (0 : ℤ),
    ThreeNGonPacking.IsImage.of_normals hn ?_ ?_⟩
  · intro i
    have hA : (modelA hn).poly i = modelPoly hn i false := by
      unfold modelA; rw [modelPacking_poly]; fin_cases i <;> rfl
    show (modelPoly hn i (f i)).normal (cond (f i) ((n / 2 : ℕ) : ℤ) (0 : ℤ)) = _
    rw [Equiv.refl_apply, hA, act_frameId]
    generalize f i = c
    cases c
    · rfl
    · show (modelPoly hn i true).normal (n / 2 : ℕ) = _
      rw [modelPoly_normalm, modelPoly_normal0]; rfl
  · intro i
    have hA : (modelA hn).poly i = modelPoly hn i false := by
      unfold modelA; rw [modelPacking_poly]; fin_cases i <;> rfl
    show (modelPoly hn i (f i)).normal (cond (f i) ((n / 2 : ℕ) : ℤ) (0 : ℤ) + ((n / 2 : ℕ) : ℤ)) = _
    rw [Equiv.refl_apply, hA, act_frameId]
    generalize f i = c
    cases c
    · show (modelPoly hn i false).normal ((0 : ℤ) + ((n / 2 : ℕ) : ℤ)) = _; rw [zero_add]
    · show (modelPoly hn i true).normal (((n / 2 : ℕ) : ℤ) + ((n / 2 : ℕ) : ℤ)) = _
      rw [hmm, normal_add_mul _ (by omega), modelPoly_normal0, modelPoly_normalm]; rfl

/-- **Uniqueness for even `n`.** Every optimal packing is congruent to the lune packing `A`. -/
theorem n3_even_unique (hn : 3 ≤ n) (he : Even n) (pk : ThreeNGonPacking n (Rstar n)) :
    pk.Congruent (modelA hn) := by
  obtain ⟨f, hf⟩ := optimal_congruent_model hn pk
  exact hf.trans (model_even_congr hn he f)

/-! ### Centers of the models -/

lemma modelPoly_center (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    (modelPoly hn i b).center = (rotPow hn i).act ((cond b (Hf hn) frameId).act ez) := by
  rw [center_eq_act]; exact Frame.act_comp _ _ _

lemma cen0F (hn : 3 ≤ n) : (modelPoly hn 0 false).center = ez := by
  rw [modelPoly_center]; show frameId.act (frameId.act ez) = ez; rw [act_frameId, act_frameId]

lemma cen0T (hn : 3 ≤ n) : (modelPoly hn 0 true).center = (Hf hn).act ez := by
  rw [modelPoly_center]; show frameId.act ((Hf hn).act ez) = _; rw [act_frameId]

lemma cen1F (hn : 3 ≤ n) : (modelPoly hn 1 false).center = (Rot hn).act ez := by
  rw [modelPoly_center]; show (Rot hn).act (frameId.act ez) = _; rw [act_frameId]

lemma cen2F (hn : 3 ≤ n) : (modelPoly hn 2 false).center = (Rot hn).act ((Rot hn).act ez) := by
  rw [modelPoly_center]; show ((Rot hn).comp (Rot hn)).act (frameId.act ez) = _
  rw [act_frameId, Frame.act_comp]

/-- `β = ⟨Bax, e_z⟩`. -/
def beta (n : ℕ) : ℝ := dot (Bax n) ez

/-- `σ = ⟨p, e_z⟩ = ⟨q, e_z⟩ = sin R* cos(π/n)`. -/
def sig (n : ℕ) : ℝ := sin (Rstar n) * cn n

lemma ez_ez : dot ez ez = 1 := by simp [dot, ez]

lemma dot_ez_Rot (hn : 3 ≤ n) (x : Vec3) :
    dot ez ((Rot hn).act x) = -1 / 2 * dot ez x + dot ez (cross (Bax n) x) + 2 * dot (Bax n) x * beta n := by
  rw [Rot_act, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_comm ez (Bax n)]
  unfold beta; ring

/-- `D_A = ⟨c, Rot c⟩ = -1/2 + 2β²`. -/
lemma DA_eq (hn : 3 ≤ n) : dot ez ((Rot hn).act ez) = -1 / 2 + 2 * beta n ^ 2 := by
  rw [dot_ez_Rot, ez_ez, dot_cross_self_right]; unfold beta; ring

lemma cross_pq_ez (hn : 3 ≤ n) : dot (cross (pp n) (qq n)) ez = gg n * beta n := by
  have hg := (gg_pos hn).ne'
  unfold beta Bax; rw [dot_smul_left]; field_simp

lemma sig_sq (hn : 3 ≤ n) : sig n ^ 2 = gg n * (3 / 4 - beta n ^ 2) := by
  have hg := (gg_pos hn).ne'
  have h := det3_sq_gram (pp n) (qq n) ez
  rw [det3, cross_pq_ez hn, pp_pp, qq_qq, ez_ez, pp_qq hn, qq_ez, pp_ez] at h
  have h2 : gg n * (sig n ^ 2 - gg n * (3 / 4 - beta n ^ 2)) = 0 := by
    unfold sig; linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hg
  · linarith

lemma wv_ez : dot (wv n) ez = 2 * sig n := by
  unfold wv sig; rw [dot_add_left, pp_ez, qq_ez]; ring

lemma wv_Bax : dot (wv n) (Bax n) = 0 := by
  unfold wv; rw [dot_add_left, dot_comm, Bax_pp, dot_comm, Bax_qq, add_zero]

lemma Bax_wv : dot (Bax n) (wv n) = 0 := by rw [dot_comm]; exact wv_Bax

lemma cross_smul_right' (s : ℝ) (a b : Vec3) : cross a (s • b) = s • cross a b := by
  funext i; induction i using fin3_cases' <;> simp [cross] <;> ring

lemma cross_Bax_ez : cross (Bax n) ez = ((gg n)⁻¹ * sig n) • (qq n - pp n) := by
  unfold Bax; rw [cross_smul_left, cross_cross_left, pp_ez, qq_ez]
  funext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; unfold sig; ring

lemma cross_Bax_wv (hn : 3 ≤ n) : cross (Bax n) (wv n) = (3 / 2 : ℝ) • (qq n - pp n) := by
  unfold wv; rw [cross_add_right, cross_Bax_pp hn, cross_Bax_qq hn]
  funext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring

lemma wv_qp (hn : 3 ≤ n) : dot (wv n) (qq n - pp n) = 0 := by
  unfold wv; rw [dot_add_left, dot_sub_right, dot_sub_right, pp_qq hn, pp_pp, qq_qq, qq_pp hn]; ring

lemma ez_qp : dot ez (qq n - pp n) = 0 := by
  rw [dot_sub_right, dot_comm ez, dot_comm ez, pp_ez, qq_ez, sub_self]

lemma Hf_ez (hn : 3 ≤ n) : (Hf hn).act ez = (cH n * (2 * sig n)) • wv n - ez := by
  rw [Hf_act, wv_ez]

lemma Xsig (hn : 3 ≤ n) : cH n * (2 * sig n) * sig n = 1 - 4 / 3 * beta n ^ 2 := by
  have hg := (gg_pos hn).ne'
  have hq : sig n ^ 2 / gg n = 3 / 4 - beta n ^ 2 := by rw [sig_sq hn]; field_simp
  unfold cH
  rw [show 2 / (3 * gg n) * (2 * sig n) * sig n = 4 / 3 * (sig n ^ 2 / gg n) by field_simp; ring, hq]
  ring

lemma wv_Rot_ez (hn : 3 ≤ n) : dot (wv n) ((Rot hn).act ez) = -sig n := by
  rw [Rot_act, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, cross_Bax_ez,
    dot_smul_right, wv_qp hn, wv_Bax, wv_ez]; ring

/-- `D_B = ⟨Hf c, Rot c⟩ = -1/2 - (2/3)β²`. -/
lemma DB_eq (hn : 3 ≤ n) : dot ((Hf hn).act ez) ((Rot hn).act ez) = -1 / 2 - 2 / 3 * beta n ^ 2 := by
  rw [Hf_ez, dot_sub_left, dot_smul_left, wv_Rot_ez hn, DA_eq hn]
  linear_combination (-1 : ℝ) * Xsig hn

lemma dot_ez_RotHez (hn : 3 ≤ n) :
    dot ez ((Rot hn).act ((Hf hn).act ez)) = -1 / 2 - 2 / 3 * beta n ^ 2 := by
  rw [dot_ez_Rot, Hf_ez, dot_sub_right, dot_smul_right, dot_comm ez (wv n), wv_ez, ez_ez,
    cross_sub_right, cross_smul_right', cross_Bax_wv hn, cross_Bax_ez, dot_sub_right,
    dot_smul_right, dot_smul_right, dot_smul_right, ez_qp, dot_sub_right, dot_smul_right, Bax_wv,
    show dot (Bax n) ez = beta n from rfl]
  linear_combination (-1 : ℝ) * Xsig hn

lemma DB2_eq (hn : 3 ≤ n) :
    dot ((Rot hn).act ((Rot hn).act ez)) ((Hf hn).act ez) = -1 / 2 - 2 / 3 * beta n ^ 2 := by
  rw [← Frame.act_dot (Rot hn), Rot3, dot_ez_RotHez hn]

/-! ### The axis component `β` -/

lemma nvec_cross_ez (n : ℕ) (R : ℝ) (a b : ℤ) :
    dot (cross (nvec n R a) (nvec n R b)) ez = cos R ^ 2 * sin (phi n b - phi n a) := by
  rw [sin_sub]; simp [dot, cross, nvec, ez]; ring

lemma gg_beta (hn : 3 ≤ n) :
    gg n * beta n = cos (Rstar n) ^ 2 * sin (2 * π * ((n / 2 : ℕ) : ℝ) / n) := by
  rw [← cross_pq_ez hn]; unfold pp qq; rw [nvec_cross_ez]
  congr 2; unfold phi theta; simp only [Int.cast_natCast, Int.cast_zero]; ring

/-- Odd `n`: the centers are off the plane of the meridian normals, `β ≠ 0`. -/
lemma beta_ne_zero (hn : 3 ≤ n) (ho : Odd n) : beta n ≠ 0 := by
  intro h
  have e := gg_beta hn
  rw [h, mul_zero] at e
  have hc := (trig_pos (Rstar_pos hn) (Rstar_lt (n := n))).2
  have hs : 0 < sin (2 * π * ((n / 2 : ℕ) : ℝ) / n) := by
    obtain ⟨t, rfl⟩ := ho
    have ht : (2 * t + 1) / 2 = t := by omega
    rw [ht]
    have hpos : (0 : ℝ) < 2 * t + 1 := by positivity
    rw [show 2 * π * (t : ℝ) / ((2 * t + 1 : ℕ) : ℝ) = π - π / ((2 * t + 1 : ℕ) : ℝ) by
      push_cast; field_simp; ring, sin_pi_sub]
    exact sn_pos hn
  have : 0 < cos (Rstar n) ^ 2 * sin (2 * π * ((n / 2 : ℕ) : ℝ) / n) := by positivity
  linarith

/-- Even `n`: the centers lie in the plane orthogonal to the axis, `β = 0`. -/
lemma beta_eq_zero (hn : 3 ≤ n) (he : Even n) : beta n = 0 := by
  have e := gg_beta hn
  have hs : sin (2 * π * ((n / 2 : ℕ) : ℝ) / n) = 0 := by
    obtain ⟨t, rfl⟩ := he
    have ht : (t + t) / 2 = t := by omega
    rw [ht]
    have htp : (t : ℝ) ≠ 0 := by
      have : 0 < t := by omega
      positivity
    rw [show 2 * π * (t : ℝ) / ((t + t : ℕ) : ℝ) = π by push_cast; field_simp; ring, sin_pi]
  rw [hs, mul_zero] at e
  rcases mul_eq_zero.mp e with h | h
  · exact absurd h (gg_pos hn).ne'
  · exact h

/-! ### Center inner products of the two classes -/

lemma A_centers (hn : 3 ≤ n) :
    ((modelA hn).poly 0).center = ez ∧ ((modelA hn).poly 1).center = (Rot hn).act ez ∧
      ((modelA hn).poly 2).center = (Rot hn).act ((Rot hn).act ez) :=
  ⟨cen0F hn, cen1F hn, cen2F hn⟩

lemma B_centers (hn : 3 ≤ n) :
    ((modelB hn).poly 0).center = (Hf hn).act ez ∧ ((modelB hn).poly 1).center = (Rot hn).act ez ∧
      ((modelB hn).poly 2).center = (Rot hn).act ((Rot hn).act ez) :=
  ⟨cen0T hn, cen1F hn, cen2F hn⟩

lemma DA12 (hn : 3 ≤ n) :
    dot ((Rot hn).act ez) ((Rot hn).act ((Rot hn).act ez)) = -1 / 2 + 2 * beta n ^ 2 := by
  rw [Frame.act_dot, DA_eq hn]

lemma DA20 (hn : 3 ≤ n) : dot ((Rot hn).act ((Rot hn).act ez)) ez = -1 / 2 + 2 * beta n ^ 2 := by
  calc dot ((Rot hn).act ((Rot hn).act ez)) ez
      = dot ((Rot hn).act ((Rot hn).act ez)) ((Rot hn).act ((Rot hn).act ((Rot hn).act ez))) := by
        rw [Rot3]
    _ = -1 / 2 + 2 * beta n ^ 2 := by rw [Frame.act_dot, Frame.act_dot, DA_eq hn]

/-- In class `A` all three pairs of centers have inner product `-1/2 + 2β²`. -/
theorem A_center_dot (hn : 3 ≤ n) (i j : Fin 3) (hij : i ≠ j) :
    dot ((modelA hn).poly i).center ((modelA hn).poly j).center = -1 / 2 + 2 * beta n ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := A_centers hn
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2]
       first
        | exact DA_eq hn | exact DA12 hn | exact DA20 hn
        | (rw [dot_comm]; exact DA_eq hn) | (rw [dot_comm]; exact DA12 hn)
        | (rw [dot_comm]; exact DA20 hn))

/-- In class `B` the center inner products are `(D_B, D_A, D_B)` for the pairs `01, 12, 20`. -/
theorem B_center_dots (hn : 3 ≤ n) :
    dot ((modelB hn).poly 0).center ((modelB hn).poly 1).center = -1 / 2 - 2 / 3 * beta n ^ 2 ∧
      dot ((modelB hn).poly 1).center ((modelB hn).poly 2).center = -1 / 2 + 2 * beta n ^ 2 ∧
      dot ((modelB hn).poly 2).center ((modelB hn).poly 0).center = -1 / 2 - 2 / 3 * beta n ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := B_centers hn
  rw [e0, e1, e2]
  exact ⟨DB_eq hn, DA12 hn, DB2_eq hn⟩

lemma kc_ne (hn : 3 ≤ n) : kc n (Rstar n) ≠ 0 := (kc_pos hn (Rstar_pos hn) Rstar_lt).ne'

/-- **Odd `n`: the two classes are not congruent.** -/
theorem n3_odd_B_not_congr_A (hn : 3 ≤ n) (ho : Odd n) : ¬ (modelB hn).Congruent (modelA hn) := by
  rintro ⟨G, σ, s, h⟩
  have e := h.center_dot (kc_ne hn) 0 1
  rw [A_center_dot hn _ _ (σ.injective.ne (by decide)), (B_center_dots hn).1] at e
  have hb := beta_ne_zero hn ho
  have : beta n ^ 2 = 0 := by linarith
  exact hb (pow_eq_zero_iff (by norm_num) |>.mp this)

theorem n3_odd_A_not_congr_B (hn : 3 ≤ n) (ho : Odd n) : ¬ (modelA hn).Congruent (modelB hn) :=
  fun h => n3_odd_B_not_congr_A hn ho h.symm

/-- **Odd `n`: center inner products.** With `z = 2β/√3 ≠ 0`, the centers of class `A` have
pairwise inner products `(3z² - 1)/2`, while class `B` has `-(1 + z²)/2, (3z² - 1)/2, -(1 + z²)/2`. -/
theorem n3_odd_center_dots (hn : 3 ≤ n) (ho : Odd n) :
    ∃ z : ℝ, z ≠ 0 ∧
      (∀ i j : Fin 3, i ≠ j →
        dot ((modelA hn).poly i).center ((modelA hn).poly j).center = (3 * z ^ 2 - 1) / 2) ∧
      dot ((modelB hn).poly 0).center ((modelB hn).poly 1).center = -(1 + z ^ 2) / 2 ∧
      dot ((modelB hn).poly 1).center ((modelB hn).poly 2).center = (3 * z ^ 2 - 1) / 2 ∧
      dot ((modelB hn).poly 2).center ((modelB hn).poly 0).center = -(1 + z ^ 2) / 2 := by
  have h3 : (0 : ℝ) < sqrt 3 := by positivity
  have hz2 : (2 * beta n / sqrt 3) ^ 2 = 4 / 3 * beta n ^ 2 := by
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  refine ⟨2 * beta n / sqrt 3, ?_, ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero two_ne_zero (beta_ne_zero hn ho)) h3.ne'
  · intro i j hij; rw [A_center_dot hn i j hij, hz2]; ring
  · obtain ⟨b01, b12, b20⟩ := B_center_dots hn
    rw [b01, b12, b20, hz2]
    refine ⟨by ring, by ring, by ring⟩

/-- **Odd `n`: center inner products of an arbitrary optimal packing.** -/
theorem n3_odd_optimal_center_dots (hn : 3 ≤ n) (ho : Odd n) :
    ∃ z : ℝ, z ≠ 0 ∧ ∀ pk : ThreeNGonPacking n (Rstar n),
      (∀ i j : Fin 3, i ≠ j →
        dot (pk.poly i).center (pk.poly j).center = (3 * z ^ 2 - 1) / 2) ∨
      ∃ τ : Equiv.Perm (Fin 3),
        dot (pk.poly (τ 0)).center (pk.poly (τ 1)).center = -(1 + z ^ 2) / 2 ∧
        dot (pk.poly (τ 1)).center (pk.poly (τ 2)).center = (3 * z ^ 2 - 1) / 2 ∧
        dot (pk.poly (τ 2)).center (pk.poly (τ 0)).center = -(1 + z ^ 2) / 2 := by
  obtain ⟨z, hz, hA, hB01, hB12, hB20⟩ := n3_odd_center_dots hn ho
  refine ⟨z, hz, fun pk => ?_⟩
  rcases n3_classes hn pk with ⟨G, σ, s, h⟩ | ⟨G, σ, s, h⟩
  · left
    intro i j hij
    rw [h.center_dot (kc_ne hn), hA _ _ (σ.injective.ne hij)]
  · right
    refine ⟨σ.symm, ?_, ?_, ?_⟩
    · rw [h.center_dot (kc_ne hn), Equiv.apply_symm_apply, Equiv.apply_symm_apply, hB01]
    · rw [h.center_dot (kc_ne hn), Equiv.apply_symm_apply, Equiv.apply_symm_apply, hB12]
    · rw [h.center_dot (kc_ne hn), Equiv.apply_symm_apply, Equiv.apply_symm_apply, hB20]

/-- **Even `n`: the optimal packing is the prism.** In every optimal packing the three centers
are pairwise at `120°` (inner product `-1/2`) on one great circle (orthogonal to a unit axis `e`). -/
theorem n3_even_centers (hn : 3 ≤ n) (he : Even n) (pk : ThreeNGonPacking n (Rstar n)) :
    (∀ i j : Fin 3, i ≠ j → dot (pk.poly i).center (pk.poly j).center = -1 / 2) ∧
      ∃ e : Vec3, dot e e = 1 ∧ ∀ i, dot e (pk.poly i).center = 0 := by
  obtain ⟨G, σ, s, h⟩ := n3_even_unique hn he pk
  have hb := beta_eq_zero hn he
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [h.center_dot (kc_ne hn), A_center_dot hn _ _ (σ.injective.ne hij), hb]; ring
  · have h3 : (0 : ℝ) < sqrt 3 := by positivity
    refine ⟨G.act ((2 / sqrt 3) • Bax n), ?_, ?_⟩
    · rw [Frame.act_dot, dot_smul_left, dot_smul_right, Bax_sq hn, ← mul_assoc, ← sq, div_pow,
        sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    · intro i
      rw [h.center (kc_ne hn), Frame.act_dot, dot_smul_left]
      obtain ⟨e0, e1, e2⟩ := A_centers hn
      have hB0 : dot (Bax n) ez = 0 := hb
      have hB1 : dot (Bax n) ((Rot hn).act ez) = 0 := by
        rw [← Rot_Bax hn, Frame.act_dot]; exact hb
      have hB2 : dot (Bax n) ((Rot hn).act ((Rot hn).act ez)) = 0 := by
        rw [← Rot_Bax hn, Frame.act_dot, ← Rot_Bax hn, Frame.act_dot]; exact hb
      generalize σ i = j
      fin_cases j
      · simp only [Fin.zero_eta]; rw [e0, hB0, mul_zero]
      · simp only [Fin.mk_one]; rw [e1, hB1, mul_zero]
      · simp only [Fin.reduceFinMk]; rw [e2, hB2, mul_zero]

end

end NGonN3
