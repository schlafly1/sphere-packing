/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copy for N6Pure (namespace N6.FinalP) of N6/Final/Main.lean with the two certificate theorems made hypotheses:
`star_congr` and `star_empty` take `h_a5 : A5Stmt` (the statement of `N6.Global.a5_ct`) and `h_local : LocalStmt`
(the statement of `N6.local_L25`) instead of using `a5_ct` and `LocalW.cert_L`. Otherwise unchanged. It does not
import N6.Global.Campaign or N6.Local.Cert. Not imported by N6. See N6Pure/README.md.
-/
/-
d2/d3 assembly. A packing P at c* shrinks (frame-preserving) to c_t; a5 gives a box0 pose x congruent to it
and a copy (a, refl, m, σ) with every centre within 2.5° of the copy. The congruence moves back to c* by
linearity; with B = frameD3 0 · Dᵀ (D = S^refl·Rz(−2πm/3)) every triangle k becomes frameD3 (π k) · O_k · tri(c*)
with O_0 = 1 and (O_k)₂₂ ≥ cos 2.5°, so XYZ angles and the spin reduction give body coordinates; L(2.5°) then
forces them to 0, i.e. P ≅ q*(6). For c < c*, the shrink of P to c* is ≅ q*(6), whose triangles 0 and 1 touch,
but the closed shrunk triangles lie in the disjoint open triangles of P.
-/
import N6Pure.Final.Euler
import N6.Final.Contact
import N6.Shrink

namespace N6.FinalP

open Real SphereTriangles Matrix N6.Global N6.Global.C6 N6.Final

/-! ### The two certificate statements, as hypotheses -/

/-- The statement of **a5** (`N6.Global.a5_ct`, N6/Global/Campaign.lean), which the C build proves from the
campaign certificate `n6_campaign_box0`. -/
def A5Stmt : Prop :=
  ∀ P : TrianglePacking 6 N6.Tab.cT,
    ∃ x, Box0R N6.Tab.cT x ∧ CongruentToVerts P (fun k p => poseM x k *ᵥ triC N6.Tab.cT p) ∧
      ∃ (a : Fin 6) (refl : Bool) (m : ℕ) (σ : Equiv.Perm (Fin 6)), m < 3 ∧ σ 0 = a ∧
        ∀ k : Fin 6, cos (deg 2.5) ≤ dot (centreN x k) (copyM a refl m *ᵥ (frameD3 (σ k) *ᵥ ez))

/-- The statement of **L(2.5°)** (`N6.local_L25`, N6/Statement.lean), which the C build proves from the local
certificate `cert_L`. -/
def LocalStmt : Prop :=
  ∀ (x : Fin 5 → ℝ × ℝ × ℝ), (∀ k, |(x k).1| ≤ deg 2.5 ∧ |(x k).2.1| ≤ deg 2.5 ∧ |(x k).2.2| ≤ deg 60) →
    ∀ (P : TrianglePacking 6 cosEdgeStar), (∀ k p, (P.triangles k).v p = bodyVerts x k p) → x = 0

/-! ### Linear isometries -/

section iso
variable {R : Vec3 → Vec3} (hR : ∀ u w, dot (R u) (R w) = dot u w)
include hR

theorem R_add (u w : Vec3) : R (u + w) = R u + R w := by
  have h := iso_sum hR ![1, 1, 0] ![u, w, 0]
  have h0 : R 0 = 0 := by simpa using iso_sum hR (fun _ => 0) (fun _ => 0)
  simpa [Fin.sum_univ_three, h0] using h

theorem R_smul (a : ℝ) (u : Vec3) : R (a • u) = a • R u := by
  have h := iso_sum hR ![a, 0, 0] ![u, 0, 0]
  simpa [Fin.sum_univ_three] using h

theorem transfer {M N : Matrix (Fin 3) (Fin 3) ℝ} (τ : Equiv.Perm (Fin 3)) {c c' : ℝ} (h0 : -1 / 2 < c)
    (h1 : c' ≤ 1) (h2 : c < 1) (h : ∀ p, M *ᵥ triC c (τ p) = R (N *ᵥ triC c p)) (p : Fin 3) :
    M *ᵥ triC c' (τ p) = R (N *ᵥ triC c' p) := by
  have hs : M *ᵥ triC c 0 + M *ᵥ triC c 1 + M *ᵥ triC c 2 =
      M *ᵥ triC c (τ 0) + M *ᵥ triC c (τ 1) + M *ᵥ triC c (τ 2) := by
    have := Equiv.sum_comp τ (fun q => M *ᵥ triC c q)
    simp only [Fin.sum_univ_three] at this
    exact this.symm
  rw [rot_rel h0 h1 h2 M, rot_rel h0 h1 h2 N, hs]
  simp only [h, R_add hR, R_smul hR]

end iso

/-! ### The copy rotation D = S^refl · Rz(−2πm/3) -/

noncomputable def Dm (refl : Bool) (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := mirR refl * rotR m

theorem mirR_T (refl : Bool) : (mirR refl)ᵀ = mirR refl := by
  cases refl <;> simp only [mirR, Bool.false_eq_true, if_false, if_true, Matrix.transpose_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mirM]

theorem mirR_sq (refl : Bool) : mirR refl * mirR refl = 1 := by
  cases refl <;> simp only [mirR, Bool.false_eq_true, if_false, if_true, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mirM, Matrix.mul_apply, Fin.sum_univ_three]

theorem isRot_rotR (m : ℕ) : IsRot (rotR m) := isRot_rotZ _

theorem Dm_TD (refl : Bool) (m : ℕ) : (Dm refl m)ᵀ * Dm refl m = 1 := by
  rw [Dm, Matrix.transpose_mul, mirR_T, Matrix.mul_assoc, ← Matrix.mul_assoc (mirR refl), mirR_sq,
    Matrix.one_mul, (isRot_rotR m).1]

theorem Dm_DT (refl : Bool) (m : ℕ) : Dm refl m * (Dm refl m)ᵀ = 1 := by
  rw [Dm, Matrix.transpose_mul, mirR_T, Matrix.mul_assoc, ← Matrix.mul_assoc (rotR m), (isRot_rotR m).2.1,
    Matrix.one_mul, mirR_sq]

theorem Dm_ez (refl : Bool) (m : ℕ) : Dm refl m *ᵥ ez = ez := by
  rw [Dm, ← Matrix.mulVec_mulVec, rotR, N6.Tab.rotZ_ez, mirR_ez]

theorem Dm_tri (refl : Bool) (m : ℕ) (c : ℝ) :
    ∃ ρ : Equiv.Perm (Fin 3), ∀ q, (Dm refl m)ᵀ *ᵥ triC c q = triC c (ρ q) := by
  obtain ⟨r, hr⟩ := rotZ_int_triC c (m : ℤ)
  have hT : (rotR m)ᵀ = rotZ (((m : ℤ) : ℝ) * (2 * π / 3)) := by
    rw [rotR, N6.Tab.rotZ_transpose]; congr 1; push_cast; ring
  cases refl
  · refine ⟨Equiv.addRight r, fun q => ?_⟩
    simp only [Dm, mirR, Bool.false_eq_true, if_false, Matrix.one_mul, hT, hr, Equiv.coe_addRight]
  · refine ⟨(Equiv.neg (Fin 3)).trans (Equiv.addRight r), fun q => ?_⟩
    rw [Dm, Matrix.transpose_mul, mirR_T, ← Matrix.mulVec_mulVec, hT]
    simp only [mirR, if_true, mirM_triC, hr, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]

theorem isRot_conj {D M : Matrix (Fin 3) (Fin 3) ℝ} (hD1 : Dᵀ * D = 1) (hD2 : D * Dᵀ = 1) (hM : IsRot M) :
    IsRot (Dᵀ * M * D) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D Dᵀ, hD2, Matrix.one_mul, ← Matrix.mul_assoc Mᵀ M, hM.1, Matrix.one_mul, hD1]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D Dᵀ, hD2, Matrix.one_mul, ← Matrix.mul_assoc M Mᵀ, hM.2.1, Matrix.one_mul, hD1]
  · rw [Matrix.det_mul, Matrix.det_mul, hM.2.2, mul_one, ← Matrix.det_mul, hD1, Matrix.det_one]

/-! ### The relative rotations O_k -/

noncomputable def Om (x : Fin 5 → ℝ × ℝ × ℝ) (a : Fin 6) (σ : Equiv.Perm (Fin 6)) (refl : Bool) (m : ℕ)
    (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  (frameD3 (σ k))ᵀ * frameD3 a * ((Dm refl m)ᵀ * poseM x k * Dm refl m)

theorem isRot_poseM' (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : IsRot (poseM x k) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · exact IsRot.one
  · exact ((isRot_rotZ _).mul (isRot_rotY _)).mul (isRot_rotZ _)

theorem Om_rot (x : Fin 5 → ℝ × ℝ × ℝ) (a : Fin 6) (σ : Equiv.Perm (Fin 6)) (refl : Bool) (m : ℕ)
    (k : Fin 6) : IsRot (Om x a σ refl m k) :=
  ((isRot_transpose (isRot_frameD3' _)).mul (isRot_frameD3' a)).mul
    (isRot_conj (Dm_TD refl m) (Dm_DT refl m) (isRot_poseM' x k))

theorem Om_22 (x : Fin 5 → ℝ × ℝ × ℝ) (a : Fin 6) (σ : Equiv.Perm (Fin 6)) (refl : Bool) (m : ℕ)
    (k : Fin 6) : Om x a σ refl m k 2 2 = dot (centreN x k) (copyM a refl m *ᵥ (frameD3 (σ k) *ᵥ ez)) := by
  rw [← dot_ez_mulVec (Om x a σ refl m k)]
  have e1 : Om x a σ refl m k *ᵥ ez =
      (frameD3 (σ k))ᵀ *ᵥ (frameD3 a *ᵥ ((Dm refl m)ᵀ *ᵥ centreN x k)) := by
    simp only [Om, centreN, ← Matrix.mulVec_mulVec, Dm_ez]
  have e2 : copyM a refl m *ᵥ (frameD3 (σ k) *ᵥ ez) =
      Dm refl m *ᵥ ((frameD3 a)ᵀ *ᵥ (frameD3 (σ k) *ᵥ ez)) := by
    simp only [copyM, Dm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e1, e2, dot_comm'' (centreN x k), dot_mulVec_T, Matrix.transpose_transpose, dot_mulVec_T, dot_mulVec_T,
    Matrix.transpose_transpose]

theorem Om_zero (x : Fin 5 → ℝ × ℝ × ℝ) (a : Fin 6) (σ : Equiv.Perm (Fin 6)) (refl : Bool) (m : ℕ)
    (h : σ 0 = a) : Om x a σ refl m 0 = 1 := by
  have hp : poseM x 0 = 1 := rfl
  rw [Om, h, hp, (isRot_frameD3' a).1, Matrix.one_mul, Matrix.mul_one, Dm_TD]

/-- The relabeling π k = piT a (σ k) of the six triangles. -/
noncomputable def piE (a : Fin 6) (σ : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 6) :=
  σ.trans (Equiv.ofBijective (piT a) (Finite.injective_iff_bijective.1 (piT_inj a)))

theorem piE_apply (a : Fin 6) (σ : Equiv.Perm (Fin 6)) (k : Fin 6) : piE a σ k = piT a (σ k) := rfl

theorem Om_key (x : Fin 5 → ℝ × ℝ × ℝ) (a : Fin 6) (σ : Equiv.Perm (Fin 6)) (refl : Bool) (m : ℕ)
    (k : Fin 6) : frameD3 (piE a σ k) * Om x a σ refl m k * (Dm refl m)ᵀ =
      frameD3 0 * (Dm refl m)ᵀ * poseM x k := by
  have hfr : frameD3 (piE a σ k) * ((frameD3 (σ k))ᵀ * frameD3 a) = frameD3 0 := by
    rw [piE_apply, ← Sa_frame, Matrix.mul_assoc, ← Matrix.mul_assoc (frameD3 (σ k)),
      (isRot_frameD3' _).2.1, Matrix.one_mul, Sa_frame, piT_self]
  simp only [Om, Matrix.mul_assoc]
  rw [Dm_DT, Matrix.mul_one, ← Matrix.mul_assoc (frameD3 (σ k))ᵀ, ← Matrix.mul_assoc (frameD3 (piE a σ k)), hfr]

/-! ### Body triangles -/

noncomputable def Fm (y : Fin 6 → ℝ × ℝ × ℝ) (j : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameD3 j * rotX (y j).1 * rotY (y j).2.1 * rotZ (y j).2.2

theorem isRot_Fm (y : Fin 6 → ℝ × ℝ × ℝ) (j : Fin 6) : IsRot (Fm y j) :=
  (((isRot_frameD3' j).mul (N6.Psatz.isRot_rotX _)).mul (isRot_rotY _)).mul (isRot_rotZ _)

theorem cs_bounds : -1 / 2 < cosEdgeStar ∧ cosEdgeStar < 1 :=
  ⟨N6.Exist.cosEdgeStar_bounds.1, by linarith [N6.Exist.cosEdgeStar_bounds.2]⟩

noncomputable def bodyT (y : Fin 6 → ℝ × ℝ × ℝ) (j : Fin 6) : SphericalTriangle :=
  rotT (Fm y j) (isRot_Fm y j) (triT cosEdgeStar cs_bounds)

theorem bodyT_v (y : Fin 6 → ℝ × ℝ × ℝ) (j : Fin 6) (p : Fin 3) :
    (bodyT y j).v p = Fm y j *ᵥ triC cosEdgeStar p := rfl

noncomputable def bodyP (y : Fin 6 → ℝ × ℝ × ℝ)
    (hd : ∀ i j, i ≠ j → DisjointInteriors (bodyT y i) (bodyT y j)) : TrianglePacking 6 cosEdgeStar where
  triangles := bodyT y
  equilateral _ := rotT_triT_equi _ _
  pairwise_disjoint := hd

theorem Fm_zero {y : Fin 6 → ℝ × ℝ × ℝ} {j : Fin 6} (h : y j = 0) : Fm y j = frameD3 j := by
  simp [Fm, h, rotX_zero, rotY_zero, rotZ_zero]

theorem triC_star (p : Fin 3) : triC cosEdgeStar p = refVerts thetaStar p := rfl

theorem cs_lt_cT : cosEdgeStar < N6.Tab.cT := by
  have h0 : 0 < thetaT := by rw [thetaT_eq]; norm_num
  exact edgeCos_lt h0 thetaT_lt_thetaStar thetaStar_lt_pi.le

/-- **d2.** Every packing at c* is congruent to q*(6). -/
theorem star_congr (h_a5 : A5Stmt) (h_local : LocalStmt) (P : TrianglePacking 6 cosEdgeStar) :
    CongruentToVerts P antiprismVerts := by
  have hcs := cs_bounds
  have hct := N6.Tab.hcT
  obtain ⟨x, -, ⟨R, hR, σ0, τ, hRv⟩, a, refl, m, σ, hm, hσ0, hcos⟩ :=
    h_a5 (shrinkP P (by norm_num) cs_lt_cT hct.2)
  -- the congruence at c*
  have hT : ∀ i p, poseM x (σ0 i) *ᵥ triC cosEdgeStar (τ i p) = R ((P.triangles i).v p) := by
    intro i p
    rw [poseOf_v]
    exact transfer hR (τ i) hct.1 hcs.2.le hct.2 (fun q => hRv i q) p
  obtain ⟨ρ, hρ⟩ := Dm_tri refl m cosEdgeStar
  -- body parameters
  have hpar : ∀ k, ∃ (t : ℝ × ℝ × ℝ) (r : Fin 3),
      (|t.1| ≤ deg 2.5 ∧ |t.2.1| ≤ deg 2.5 ∧ |t.2.2| ≤ deg 60) ∧ (Om x a σ refl m k = 1 → t = 0 ∧ r = 0) ∧
      ∀ q, Om x a σ refl m k *ᵥ triC cosEdgeStar q =
        (rotX t.1 * rotY t.2.1 * rotZ t.2.2) *ᵥ triC cosEdgeStar (q + r) := fun k =>
    params_of (Om_rot x a σ refl m k) _ (by rw [Om_22]; exact hcos k)
  choose t r hb h1 hq using hpar
  set πe := piE a σ with hπe
  have hπ0 : πe 0 = 0 := by rw [hπe, piE_apply, hσ0, piT_self]
  set y : Fin 6 → ℝ × ℝ × ℝ := fun j => t (πe.symm j) with hy
  have hy0 : y 0 = 0 := by
    have : πe.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hπ0]
    simp only [hy, this]
    exact (h1 0 (Om_zero x a σ refl m hσ0)).1
  -- the global isometry G = B ∘ R
  set B := frameD3 0 * (Dm refl m)ᵀ with hB
  have hBB : Bᵀ * B = 1 := by
    rw [hB, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (frameD3 0)ᵀ, (isRot_frameD3' 0).1, Matrix.one_mul, Dm_DT]
  set G : Vec3 → Vec3 := fun u => B *ᵥ R u with hG
  have hGd : ∀ u w, dot (G u) (G w) = dot u w := fun u w => by
    simp only [hG]; rw [dot_orth hBB, hR]
  set τ' : Fin 6 → Equiv.Perm (Fin 3) := fun i => (τ i).trans (ρ.trans (Equiv.addRight (r (σ0 i))))
    with hτ'
  have hkey : ∀ i p, G ((P.triangles i).v p) = (bodyT y (πe (σ0 i))).v (τ' i p) := by
    intro i p
    have e1 : G ((P.triangles i).v p) = frameD3 (πe (σ0 i)) *ᵥ
        (Om x a σ refl m (σ0 i) *ᵥ triC cosEdgeStar (ρ (τ i p))) := by
      show B *ᵥ R ((P.triangles i).v p) = _
      rw [← hρ, ← hT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hπe, Om_key]
    have e2 : y (πe (σ0 i)) = t (σ0 i) := by simp only [hy, Equiv.symm_apply_apply]
    rw [e1, hq, bodyT_v, Fm, e2]
    simp only [hτ', Equiv.trans_apply, Equiv.coe_addRight, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hd : ∀ j1 j2, j1 ≠ j2 → DisjointInteriors (bodyT y j1) (bodyT y j2) := by
    intro j1 j2 hj
    have hi : ∀ j, πe (σ0 (σ0.symm (πe.symm j))) = j := fun j => by simp
    refine disjoint_of_congr G hGd (τ' (σ0.symm (πe.symm j1))) (τ' (σ0.symm (πe.symm j2)))
      (fun p => ?_) (fun p => ?_)
      (P.pairwise_disjoint (σ0.symm (πe.symm j1)) (σ0.symm (πe.symm j2)) (fun e => hj (by simpa using e)))
    · have := hkey (σ0.symm (πe.symm j1)) p; rw [hi] at this; exact this.symm
    · have := hkey (σ0.symm (πe.symm j2)) p; rw [hi] at this; exact this.symm
  -- L(2.5°)
  have hP' : ∀ k p, ((bodyP y hd).triangles k).v p = bodyVerts (fun j => y j.succ) k p := by
    intro k p
    refine Fin.cases ?_ (fun j => ?_) k
    · show (bodyT y 0).v p = antiprismVerts 0 p
      rw [bodyT_v, Fm_zero hy0]; rfl
    · rfl
  have hx : ∀ k : Fin 5, |(y k.succ).1| ≤ deg 2.5 ∧ |(y k.succ).2.1| ≤ deg 2.5 ∧ |(y k.succ).2.2| ≤ deg 60 :=
    fun k => hb _
  have hx0 := h_local _ hx (bodyP y hd) hP'
  have hyz : ∀ j, y j = 0 := fun j => by
    refine Fin.cases hy0 (fun j => ?_) j
    exact congrFun hx0 j
  refine ⟨G, hGd, σ0.trans πe, τ', fun i p => ?_⟩
  rw [hkey, bodyT_v, Fm_zero (hyz _)]
  rfl

/-- **d3.** No packing exists below c*: the shrink to c* would be q*(6), whose triangles 0 and 1 touch. -/
theorem star_empty (h_a5 : A5Stmt) (h_local : LocalStmt) {c : ℝ} (hc : c < cosEdgeStar) :
    IsEmpty (TrianglePacking 6 c) := by
  refine ⟨fun P => ?_⟩
  have hcs := cs_bounds
  obtain ⟨R, hR, σ', τ', h⟩ := star_congr h_a5 h_local (shrinkP P (by norm_num) hc hcs.2)
  obtain ⟨i0, hi0⟩ : ∃ i, σ' i = 0 := ⟨σ'.symm 0, by simp⟩
  obtain ⟨i1, hi1⟩ : ∃ i, σ' i = 1 := ⟨σ'.symm 1, by simp⟩
  have hne : i0 ≠ i1 := fun e => by rw [e, hi1] at hi0; exact absurd hi0 (by decide)
  set Q := shrinkP P (by norm_num) hc hcs.2 with hQ
  set x := (Q.triangles i0).v ((τ' i0).symm 1) with hxdef
  have hRx : R x = antiprismVerts 0 1 := by
    have := h i0 ((τ' i0).symm 1)
    rw [hi0, Equiv.apply_symm_apply] at this
    exact this.symm
  have hx0 : x ∈ (P.triangles i0).openInterior := shT_sub P (by norm_num) hc hcs.2 i0 (vertex_mem _ _)
  obtain ⟨l, hl, hw⟩ := nonneg_of_mem_closed _ contact_mem
  set z := ∑ q, l (τ' i1 q) • (Q.triangles i1).v q with hz
  have hRz : R z = antiprismVerts 0 1 := by
    rw [hz, iso_sum hR, hw, ← Equiv.sum_comp (τ' i1) (fun q => l q • (N6.Exist.tri 1).v q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← h i1 q, hi1]; rfl
  have hzx : z = x := iso_inj hR (hRz.trans hRx.symm)
  have hz1 : z ∈ (Q.triangles i1).closedRegion :=
    mem_of_nonneg _ (by rw [hzx]; exact (Q.triangles i0).unit_vertices _) _ (fun q => hl _) rfl
  rw [hzx] at hz1
  exact Set.disjoint_left.1 (P.pairwise_disjoint i0 i1 hne) hx0 (shT_sub P (by norm_num) hc hcs.2 i1 hz1)

end N6.FinalP
