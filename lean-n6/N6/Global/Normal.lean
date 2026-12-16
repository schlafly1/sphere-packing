/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a2, normalization into box0 (real form): every packing of six triangles with edge cosine c is
congruent to one posed as T_0 = tri(c) at the pole with spin 0 and T_k = Rz(ψ_k) Ry(t_k) Rz(σ_k) tri(c),
with (T_0, T_1) a closest pair, t_1 ≤ π/2, ψ_1 ∈ [0, π/3], ψ_k ∈ [0, 2π), σ_k ∈ [0, 2π/3),
cos t_k ≤ cos 2r (disjoint inscribed caps) and t_2 ≤ t_3 ≤ t_4 ≤ t_5.
-/
import N6.Global.Euler
import N6.SphereTriangles.N5Pinning
import Mathlib.Data.Fin.Tuple.Sort

namespace N6.Global

open Real SphereTriangles Matrix

/-- Pose matrices: T_0 at the pole with spin 0; x j = (t, ψ, σ) of triangle j + 1. -/
noncomputable def poseM (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  Fin.cases 1 (fun j => rotZ (x j).2.1 * rotY (x j).1 * rotZ (x j).2.2) k

noncomputable def centreN (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : Vec3 := poseM x k *ᵥ ez

/-- The real box0 gauge. -/
structure Box0R (c : ℝ) (x : Fin 5 → ℝ × ℝ × ℝ) : Prop where
  t_mem : ∀ j, 0 ≤ (x j).1 ∧ (x j).1 ≤ π
  t1_le : (x 0).1 ≤ π / 2
  cap : ∀ j, cos (x j).1 ≤ cos2r c
  psi1_mem : 0 ≤ (x 0).2.1 ∧ (x 0).2.1 ≤ π / 3
  psi_mem : ∀ j, 0 ≤ (x j).2.1 ∧ (x j).2.1 < 2 * π
  sigma_mem : ∀ j, 0 ≤ (x j).2.2 ∧ (x j).2.2 < 2 * π / 3
  order : (x 1).1 ≤ (x 2).1 ∧ (x 2).1 ≤ (x 3).1 ∧ (x 3).1 ≤ (x 4).1
  closest : ∀ i j : Fin 6, i ≠ j → dot (centreN x i) (centreN x j) ≤ cos (x 0).1

/-! ### Congruence from a linear isometry -/

theorem dot_orth {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : Lᵀ * L = 1) (u w : Vec3) :
    dot (L *ᵥ u) (L *ᵥ w) = dot u w := by
  rw [← dot_mulVec_transpose, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]

theorem congr_of_frames {c : ℝ} (P : TrianglePacking 6 c) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : Lᵀ * L = 1) (e : Equiv.Perm (Fin 6)) (N : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ)
    (τ : Fin 6 → Equiv.Perm (Fin 3))
    (h : ∀ k p, L *ᵥ (P.triangles (e k)).v p = N k *ᵥ triC c (τ k p)) :
    CongruentToVerts P (fun k p => N k *ᵥ triC c p) := by
  refine ⟨fun u => L *ᵥ u, fun u w => dot_orth hL u w, e.symm, fun i => τ (e.symm i),
    fun i k => ?_⟩
  have := h (e.symm i) k
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

/-! ### The centre from the vertices -/

theorem ez_eq_sum {c : ℝ} (hc : -1 / 2 < c ∧ c < 1) :
    ∃ κ : ℝ, ez = κ • ∑ p, triC c p := by
  have hs : Real.sqrt ((1 - c) * 2 / 3) ^ 2 = (1 - c) * 2 / 3 := Real.sq_sqrt (by linarith)
  have hcr : 0 < Real.sqrt (1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [hs]; linarith)
  have hT : ∑ p, triC c p = ![0, 0, 3 * Real.sqrt (1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2)] := by
    rw [Fin.sum_univ_three]
    unfold triC
    generalize Real.sqrt ((1 - c) * 2 / 3) = sr
    generalize Real.sqrt (1 - sr ^ 2) = k
    funext i; fin_cases i <;> simp <;> ring
  generalize Real.sqrt (1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2) = k at hcr hT
  refine ⟨1 / (3 * k), ?_⟩
  rw [hT]; funext i; fin_cases i <;> simp [ez]; field_simp

theorem mulVec_ez_of_perm {c : ℝ} (hc : -1 / 2 < c ∧ c < 1) (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (τ : Equiv.Perm (Fin 3)) (h : ∀ p, A *ᵥ triC c p = B *ᵥ triC c (τ p)) :
    A *ᵥ ez = B *ᵥ ez := by
  obtain ⟨κ, hκ⟩ := ez_eq_sum hc
  rw [hκ, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [h]
  exact Equiv.sum_comp τ (fun p => B *ᵥ triC c p)

/-! ### Normal form of a gauged pose -/

theorem nf (c α t s : ℝ) (b : Bool) : ∃ (σ' : ℝ) (τ : Equiv.Perm (Fin 3)), 0 ≤ σ' ∧ σ' < 2 * π / 3 ∧
    ∀ p, (rotZ α * rotY t * rotZ s * (if b then mirM else 1)) *ᵥ triC c p =
      (rotZ (toIcoMod two_pi_pos 0 α) * rotY t * rotZ σ') *ᵥ triC c (τ p) := by
  have hα : rotZ α = rotZ (toIcoMod two_pi_pos 0 α) := by
    have e : α = toIcoMod two_pi_pos 0 α + (toIcoDiv two_pi_pos 0 α : ℤ) * (2 * π) := by
      rw [toIcoMod, zsmul_eq_mul]; ring
    conv_lhs => rw [e]
    exact rotZ_periodic _ _
  obtain ⟨σ', r, h0, h1, hr⟩ := spin_reduce c s
  cases b
  · refine ⟨σ', Equiv.addRight r, h0, h1, fun p => ?_⟩
    simp only [Bool.false_eq_true, ite_false, Matrix.mul_one, Equiv.coe_addRight]
    rw [← Matrix.mulVec_mulVec, hr, Matrix.mulVec_mulVec, hα]
  · refine ⟨σ', (Equiv.neg (Fin 3)).trans (Equiv.addRight r), h0, h1, fun p => ?_⟩
    simp only [ite_true, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    rw [← Matrix.mulVec_mulVec, mirM_triC, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_mulVec, hα]

/-- A gauge G = Rz(β) (mirror if b) applied to an Euler pose. -/
theorem gauge_mul (β ψ t σ : ℝ) (b : Bool) :
    (rotZ β * if b then mirM else 1) * (rotZ ψ * rotY t * rotZ σ) =
      rotZ (if b then β - ψ else β + ψ) * rotY t * rotZ (if b then -σ else σ) *
        (if b then mirM else 1) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, Matrix.mul_one, ← Matrix.mul_assoc, rotZ_add]
  · simp only [ite_true]
    have h1 : mirM * rotZ ψ = rotZ (-ψ) * mirM := mirM_rotZ ψ
    have h2 : mirM * rotY t = rotY t * mirM := mirM_rotY t
    have h3 : mirM * rotZ σ = rotZ (-σ) * mirM := mirM_rotZ σ
    calc rotZ β * mirM * (rotZ ψ * rotY t * rotZ σ)
        = rotZ β * (mirM * rotZ ψ) * rotY t * rotZ σ := by simp only [Matrix.mul_assoc]
      _ = rotZ β * rotZ (-ψ) * (mirM * rotY t) * rotZ σ := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = rotZ β * rotZ (-ψ) * rotY t * (mirM * rotZ σ) := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = rotZ (β - ψ) * rotY t * rotZ (-σ) * mirM := by
        rw [h3, rotZ_add, sub_eq_add_neg]; simp only [Matrix.mul_assoc]

theorem gauge_triC (c : ℝ) (m : ℤ) (b : Bool) : ∃ τ : Equiv.Perm (Fin 3),
    ∀ p, (rotZ (m * (2 * π / 3)) * if b then mirM else 1) *ᵥ triC c p = triC c (τ p) := by
  obtain ⟨r, hr⟩ := rotZ_int_triC c m
  cases b
  · exact ⟨Equiv.addRight r, fun p => by simp [hr]⟩
  · refine ⟨(Equiv.neg (Fin 3)).trans (Equiv.addRight r), fun p => ?_⟩
    simp only [ite_true, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    rw [← Matrix.mulVec_mulVec, mirM_triC, hr]

theorem gauge_orth (β : ℝ) (b : Bool) :
    (rotZ β * if b then mirM else 1)ᵀ * (rotZ β * if b then mirM else 1) = 1 := by
  have hz := (isRot_rotZ β).1
  have hm : mirMᵀ * mirM = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mirM, Matrix.mul_apply, Fin.sum_univ_three]
  cases b
  · simpa using hz
  · simp only [ite_true, Matrix.transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rotZ β)ᵀ, hz, Matrix.one_mul, hm]

/-! ### Relabelling: the closest pair first, the rest sorted -/

theorem exists_perm01 {i0 j0 : Fin 6} (h : i0 ≠ j0) :
    ∃ e : Equiv.Perm (Fin 6), e 0 = i0 ∧ e 1 = j0 := by
  set j1 := Equiv.swap 0 i0 j0 with hj1d
  have hj1 : j1 ≠ 0 := by
    intro h'
    have h2 : Equiv.swap 0 i0 j0 = Equiv.swap 0 i0 i0 := by rw [← hj1d, h', Equiv.swap_apply_right]
    exact h ((Equiv.swap 0 i0).injective h2).symm
  refine ⟨Equiv.swap 0 i0 * Equiv.swap 1 j1, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj1),
      Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hj1d, Equiv.swap_apply_self]

/-- A permutation of the last four labels, as a permutation of Fin 6. -/
def ext4 (π4 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 2)) π4).trans finSumFinEquiv)

theorem ext4_castAdd (π4 : Equiv.Perm (Fin 4)) (i : Fin 2) :
    ext4 π4 (Fin.castAdd 4 i) = Fin.castAdd 4 i := by
  unfold ext4; rw [Equiv.trans_apply, Equiv.trans_apply]
  erw [finSumFinEquiv_symm_apply_castAdd]; simp only [Equiv.sumCongr_apply, Sum.map_inl]; exact finSumFinEquiv_apply_left i

theorem ext4_natAdd (π4 : Equiv.Perm (Fin 4)) (m : Fin 4) :
    ext4 π4 (Fin.natAdd 2 m) = Fin.natAdd 2 (π4 m) := by
  unfold ext4; rw [Equiv.trans_apply, Equiv.trans_apply]
  erw [finSumFinEquiv_symm_apply_natAdd]; simp only [Equiv.sumCongr_apply, Sum.map_inr]; exact finSumFinEquiv_apply_right _

/-! ### The normalization theorem -/

theorem dot_ez (v : Vec3) : dot ez v = v 2 := by simp [dot, ez]

/-- **a2 (real form)**: every packing of six triangles is congruent to one in the box0 gauge. -/
theorem normal {c : ℝ} (P : TrianglePacking 6 c) :
    ∃ x, Box0R c x ∧ CongruentToVerts P (fun k p => poseM x k *ᵥ triC c p) := by
  have hc := packing_cos_bounds P 0
  choose Q hQ hv using packing_poses P
  set u : Fin 6 → Vec3 := fun k => Q k *ᵥ ez with hu
  -- the closest pair
  obtain ⟨⟨i0, j0⟩, hq, hmax⟩ := Finset.exists_max_image
    (Finset.univ.offDiag : Finset (Fin 6 × Fin 6)) (fun q => dot (u q.1) (u q.2)) ⟨(0, 1), by simp⟩
  have hij : i0 ≠ j0 := (Finset.mem_offDiag.1 hq).2.2
  have hpos : 0 ≤ dot (u i0) (u j0) := by
    obtain ⟨a, b, hab, hd⟩ := five_vectors_nonneg_dot (fun k : Fin 5 => u k.castSucc)
    refine hd.trans (hmax (a.castSucc, b.castSucc) ?_)
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, ne_eq]
    exact fun h => hab (Fin.castSucc_injective _ h)
  -- relabelling
  obtain ⟨e0, he0, he1⟩ := exists_perm01 hij
  set key : Fin 4 → ℝ := fun m => -dot (u i0) (u (e0 (Fin.natAdd 2 m))) with hkey
  set π4 := Tuple.sort key
  set e : Equiv.Perm (Fin 6) := e0 * ext4 π4 with he
  have ee0 : e 0 = i0 := by
    rw [he, Equiv.Perm.mul_apply, show (0 : Fin 6) = Fin.castAdd 4 (0 : Fin 2) from rfl,
      ext4_castAdd]; exact he0
  have ee1 : e 1 = j0 := by
    rw [he, Equiv.Perm.mul_apply, show (1 : Fin 6) = Fin.castAdd 4 (1 : Fin 2) from rfl,
      ext4_castAdd]; exact he1
  have eeN : ∀ m, e (Fin.natAdd 2 m) = e0 (Fin.natAdd 2 (π4 m)) := fun m => by
    rw [he, Equiv.Perm.mul_apply, ext4_natAdd]
  have ene : ∀ k : Fin 5, e k.succ ≠ i0 := fun k h => by
    rw [← ee0] at h; exact Fin.succ_ne_zero k (e.injective h)
  -- Euler angles relative to T_{i0}
  have hM : ∀ k, IsRot ((Q i0)ᵀ * Q (e k)) := fun k => (isRot_transpose (hQ i0)).mul (hQ (e k))
  choose ψ t σ ht0 htπ hE using fun k => euler_mat (hM k)
  -- the gauge G = Rz(m 2π/3) (∘ mirror)
  have hα : (0 : ℝ) < 2 * π / 3 := by positivity
  have hφ : ψ 1 = toIcoMod hα 0 (ψ 1) + (toIcoDiv hα 0 (ψ 1) : ℤ) * (2 * π / 3) := by
    rw [toIcoMod, zsmul_eq_mul]; ring
  have hφm := toIcoMod_mem_Ico hα 0 (ψ 1)
  rw [zero_add] at hφm
  obtain ⟨m, b, hb0, hb1⟩ : ∃ (m : ℤ) (b : Bool),
      0 ≤ (if b then m * (2 * π / 3) - ψ 1 else m * (2 * π / 3) + ψ 1) ∧
      (if b then m * (2 * π / 3) - ψ 1 else m * (2 * π / 3) + ψ 1) ≤ π / 3 := by
    by_cases h : toIcoMod hα 0 (ψ 1) ≤ π / 3
    · refine ⟨-toIcoDiv hα 0 (ψ 1), false, ?_, ?_⟩ <;> simp only [Bool.false_eq_true, ite_false] <;>
        push_cast <;> linarith [hφm.1]
    · refine ⟨toIcoDiv hα 0 (ψ 1) + 1, true, ?_, ?_⟩ <;> simp only [ite_true] <;>
        push_cast <;> linarith [hφm.2]
  set β : ℝ := m * (2 * π / 3) with hβ
  set G := rotZ β * if b then mirM else 1 with hG
  set L := G * (Q i0)ᵀ with hLd
  have hL : Lᵀ * L = 1 := by
    rw [hLd, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Gᵀ, hG, gauge_orth, Matrix.one_mul]
    exact (hQ i0).2.1
  obtain ⟨τ0, hτ0⟩ := gauge_triC c m b
  choose σ' τ hσ0 hσ1 hτ using fun k : Fin 6 =>
    nf c (if b then β - ψ k else β + ψ k) (t k) (if b then -σ k else σ k) b
  set x : Fin 5 → ℝ × ℝ × ℝ := fun j =>
    (t j.succ, toIcoMod two_pi_pos 0 (if b then β - ψ j.succ else β + ψ j.succ), σ' j.succ) with hx
  set τk : Fin 6 → Equiv.Perm (Fin 3) := fun k => if k = 0 then τ0 else τ k with hτk
  -- the frames
  have hframe : ∀ k p, L *ᵥ (P.triangles (e k)).v p = poseM x k *ᵥ triC c (τk k p) := by
    intro k p
    rw [hv, Matrix.mulVec_mulVec, hLd, Matrix.mul_assoc]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [ee0, (hQ i0).1, Matrix.mul_one, hG, hτk]
      simp only [ite_true, poseM, Fin.cases_zero, Matrix.one_mulVec]
      exact hτ0 p
    · rw [hE, hG, gauge_mul, hτ j.succ p, hτk]
      simp only [Fin.succ_ne_zero, ite_false, poseM, Fin.cases_succ, hx]
  have hcen : ∀ k, centreN x k = L *ᵥ u (e k) := by
    intro k
    have := mulVec_ez_of_perm hc (L * Q (e k)) (poseM x k) (τk k) (fun p => by
      rw [← Matrix.mulVec_mulVec, ← hv]; exact hframe k p)
    rw [centreN, ← this, ← Matrix.mulVec_mulVec]
  have hdotN : ∀ i j, dot (centreN x i) (centreN x j) = dot (u (e i)) (u (e j)) := fun i j => by
    rw [hcen, hcen, dot_orth hL]
  have hc0 : centreN x 0 = ez := by simp [centreN, poseM]
  have hcos : ∀ j : Fin 5, cos (x j).1 = dot (u i0) (u (e j.succ)) := by
    intro j
    have h1 : (centreN x j.succ) 2 = cos (x j).1 := by
      simp only [centreN, poseM, Fin.cases_succ, pose_ez]; simp
    rw [← h1, ← dot_ez (centreN x j.succ), ← hc0, hdotN, ee0]
  have hcos1 : cos (x 0).1 = dot (u i0) (u j0) := by
    rw [hcos 0, show (Fin.succ 0 : Fin 6) = 1 from rfl, ee1]
  have hcosT : ∀ k : Fin 6, k ≠ 0 → cos (t k) = dot (u i0) (u (e k)) := by
    intro k hk
    have h1 := hcos (k.pred hk)
    have h2 : (x (k.pred hk)).1 = t k := by simp only [hx, Fin.succ_pred]
    rw [h2, Fin.succ_pred] at h1; exact h1
  refine ⟨x, ⟨fun j => ⟨ht0 _, htπ _⟩, ?_, fun j => ?_, ?_, fun j => ?_, fun j => ⟨hσ0 _, hσ1 _⟩,
    ?_, fun i j hne => ?_⟩, congr_of_frames P L hL e (poseM x) τk hframe⟩
  · -- t_1 ≤ π/2
    by_contra hlt
    push Not at hlt
    have := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [htπ (Fin.succ 0)])
    linarith [hcos1]
  · -- caps
    rw [hcos]
    exact centre_dot_le (P.triangles i0) (P.triangles (e j.succ)) (hQ i0) (hQ _) (hv i0) (hv _) hc
      (P.pairwise_disjoint _ _ (Ne.symm (ene j)))
  · -- ψ_1 ∈ [0, π/3]
    have hmem : (if b then β - ψ 1 else β + ψ 1) ∈ Set.Ico 0 (0 + 2 * π) := by
      rw [zero_add]; exact ⟨hb0, by linarith [Real.pi_pos]⟩
    have h3 := (toIcoMod_eq_self two_pi_pos).2 hmem
    have hx0 : (x 0).2.1 = toIcoMod two_pi_pos 0 (if b then β - ψ 1 else β + ψ 1) := rfl
    rw [hx0, h3]; exact ⟨hb0, hb1⟩
  · have := toIcoMod_mem_Ico two_pi_pos 0 (if b then β - ψ j.succ else β + ψ j.succ)
    rw [zero_add] at this; exact this
  · -- order
    have hord : ∀ m m' : Fin 4, m ≤ m' → t (Fin.natAdd 2 m) ≤ t (Fin.natAdd 2 m') := by
      intro m m' hmm
      have hk := Tuple.monotone_sort key hmm
      simp only [Function.comp_apply, hkey] at hk
      have hn : ∀ q : Fin 4, Fin.natAdd 2 q ≠ (0 : Fin 6) := fun q h => by
        have h' := congrArg Fin.val h
        rw [Fin.val_natAdd, Fin.val_zero] at h'; omega
      have c1 := hcosT _ (hn m)
      have c2 := hcosT _ (hn m')
      rw [eeN] at c1 c2
      have hle : cos (t (Fin.natAdd 2 m')) ≤ cos (t (Fin.natAdd 2 m)) := by
        rw [c1, c2]; change -_ ≤ -_ at hk; linarith
      by_contra hlt
      push Not at hlt
      linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (ht0 _) (htπ _) hlt]
    have s1 : (Fin.succ 1 : Fin 6) = Fin.natAdd 2 (0 : Fin 4) := rfl
    have s2 : (Fin.succ 2 : Fin 6) = Fin.natAdd 2 (1 : Fin 4) := rfl
    have s3 : (Fin.succ 3 : Fin 6) = Fin.natAdd 2 (2 : Fin 4) := rfl
    have s4 : (Fin.succ 4 : Fin 6) = Fin.natAdd 2 (3 : Fin 4) := rfl
    have x1 : (x 1).1 = t (Fin.natAdd 2 (0 : Fin 4)) := by rw [← s1]
    have x2 : (x 2).1 = t (Fin.natAdd 2 (1 : Fin 4)) := by rw [← s2]
    have x3 : (x 3).1 = t (Fin.natAdd 2 (2 : Fin 4)) := by rw [← s3]
    have x4 : (x 4).1 = t (Fin.natAdd 2 (3 : Fin 4)) := by rw [← s4]
    rw [x1, x2, x3, x4]
    exact ⟨hord 0 1 (by decide), hord 1 2 (by decide), hord 2 3 (by decide)⟩
  · -- closest pair
    rw [hdotN, hcos1]
    refine hmax (e i, e j) ?_
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, ne_eq]
    exact fun h => hne (e.injective h)

end N6.Global
