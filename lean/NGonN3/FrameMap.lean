/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Inverse rotations, and the rotation carrying one pair of vectors to another pair with the same
Gram matrix. Consequently congruence of packings is symmetric.
-/
module

public import NGonN3.Rigidity
public meta import NGonN3.Rigidity

@[expose] public section

namespace NGonN3

noncomputable section

open Real

namespace Frame

variable (G : Frame)

/-- The transpose map `z ↦ (⟨a, z⟩, ⟨b, z⟩, ⟨c, z⟩)`. -/
def tr (z : Vec3) : Vec3 := ![dot G.a z, dot G.b z, dot G.c z]

lemma act_e0 : G.act e0 = G.a := by funext i; simp [Frame.act, comb, e0]
lemma act_e1 : G.act e1 = G.b := by funext i; simp [Frame.act, comb, e1]
lemma act_e2 : G.act e2 = G.c := by funext i; simp [Frame.act, comb, e2]

lemma act_tr (z : Vec3) : G.act (G.tr z) = z := by
  have h := cramer G.a G.b G.c z
  rw [G.pos, one_smul, G.cross_bc, G.cross_ca, G.cross_ab, dot_comm z G.a, dot_comm z G.b,
    dot_comm z G.c] at h
  conv_rhs => rw [h]
  funext i
  simp only [Frame.act, Frame.tr, comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

lemma tr_act (z : Vec3) : G.tr (G.act z) = z := by
  have h0 : dot G.a (G.act z) = z 0 := by rw [← G.act_e0, Frame.act_dot]; simp [dot, e0]
  have h1 : dot G.b (G.act z) = z 1 := by rw [← G.act_e1, Frame.act_dot]; simp [dot, e1]
  have h2 : dot G.c (G.act z) = z 2 := by rw [← G.act_e2, Frame.act_dot]; simp [dot, e2]
  funext i; induction i using fin3_cases' <;> simp [Frame.tr, h0, h1, h2]

lemma tr_dot (x y : Vec3) : dot (G.tr x) (G.tr y) = dot x y := by
  rw [← Frame.act_dot G, act_tr, act_tr]

lemma tr_det : det3 (G.tr e0) (G.tr e1) (G.tr e2) = 1 := by
  have hp := G.pos
  simp only [det3, cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hp
  simp only [Frame.tr, det3, cross, dot, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination hp

lemma tr_lin (x : Vec3) : G.tr x = comb (x 0) (x 1) (x 2) (G.tr e0) (G.tr e1) (G.tr e2) := by
  funext i; induction i using fin3_cases' <;>
    simp [Frame.tr, comb, dot, e0, e1, e2] <;> ring

/-- The inverse rotation. -/
def inv : Frame := Frame.ofMap G.tr G.tr_dot G.tr_det

lemma inv_act (z : Vec3) : G.inv.act z = G.tr z := Frame.ofMap_act _ _ _ G.tr_lin z

lemma act_inv_act (z : Vec3) : G.act (G.inv.act z) = z := by rw [inv_act, act_tr]

lemma inv_act_act (z : Vec3) : G.inv.act (G.act z) = z := by rw [inv_act, tr_act]

end Frame

/-- The frame `(a, b, a × b)` from an orthonormal pair. -/
def frameOf2 (a b : Vec3) (ha : dot a a = 1) (hb : dot b b = 1) (hab : dot a b = 0) : Frame where
  a := a
  b := b
  c := cross a b
  aa := ha
  bb := hb
  cc := by rw [cross_dot_self, ha, hb, hab]; ring
  ab := hab
  bc := dot_cross_self_right a b
  ac := dot_cross_self_left a b
  pos := by rw [det3, cross_dot_self, ha, hb, hab]; ring

/-- Gram–Schmidt facts. -/
lemma gs_facts (x y : Vec3) (hx : 0 < dot x x) (hind : 0 < dot x x * dot y y - dot x y ^ 2) :
    let t := dot x y / dot x x
    let δ := (dot x x * dot y y - dot x y ^ 2) / dot x x
    dot ((sqrt (dot x x))⁻¹ • x) ((sqrt (dot x x))⁻¹ • x) = 1 ∧
      dot ((sqrt δ)⁻¹ • (y - t • x)) ((sqrt δ)⁻¹ • (y - t • x)) = 1 ∧
      dot ((sqrt (dot x x))⁻¹ • x) ((sqrt δ)⁻¹ • (y - t • x)) = 0 ∧
      dot (y - t • x) (y - t • x) = δ := by
  intro t δ
  have hδ : 0 < δ := div_pos hind hx
  have hw : dot (y - t • x) (y - t • x) = δ := by
    simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, t, δ]
    rw [dot_comm y x]; field_simp; ring
  refine ⟨normalize_unit x hx, ?_, ?_, hw⟩
  · rw [← hw]; exact normalize_unit _ (hw ▸ hδ)
  · rw [dot_smul_left, dot_smul_right, dot_sub_right, dot_smul_right]
    simp only [t]; field_simp; simp

/-- **Rotation carrying one pair of vectors to another pair with the same Gram matrix.** -/
theorem exists_frame_map (x y x' y' : Vec3) (hxx : dot x' x' = dot x x) (hyy : dot y' y' = dot y y)
    (hxy : dot x' y' = dot x y) (hx : 0 < dot x x)
    (hind : 0 < dot x x * dot y y - dot x y ^ 2) :
    ∃ G : Frame, G.act x = x' ∧ G.act y = y' := by
  have hx' : 0 < dot x' x' := by rw [hxx]; exact hx
  have hind' : 0 < dot x' x' * dot y' y' - dot x' y' ^ 2 := by rw [hxx, hyy, hxy]; exact hind
  obtain ⟨h1, h2, h3, h4⟩ := gs_facts x y hx hind
  obtain ⟨h1', h2', h3', h4'⟩ := gs_facts x' y' hx' hind'
  simp only [hxx, hyy, hxy] at h1' h2' h3' h4'
  set α := dot x x
  set t := dot x y / α
  set δ := (α * dot y y - dot x y ^ 2) / α
  have hδ : 0 < δ := div_pos hind hx
  set F := frameOf2 _ _ h1 h2 h3
  set F' := frameOf2 _ _ h1' h2' h3'
  refine ⟨F'.comp F.inv, ?_, ?_⟩
  · have hxa : x = sqrt α • ((sqrt α)⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ (sqrt_pos.mpr hx).ne', one_smul]
    have hxa' : x' = sqrt α • ((sqrt α)⁻¹ • x') := by
      rw [smul_smul, mul_inv_cancel₀ (sqrt_pos.mpr hx).ne', one_smul]
    rw [hxa, Frame.act_comp, Frame.act_smul, Frame.act_smul]
    have : F.inv.act ((sqrt α)⁻¹ • x) = e0 := by
      rw [show (sqrt α)⁻¹ • x = F.act e0 by rw [F.act_e0]; rfl, F.inv_act_act]
    rw [this, F'.act_e0]
    exact hxa'.symm
  · have hyb : y = sqrt δ • ((sqrt δ)⁻¹ • (y - t • x)) + (t * sqrt α) • ((sqrt α)⁻¹ • x) := by
      rw [smul_smul, smul_smul, mul_inv_cancel₀ (sqrt_pos.mpr hδ).ne', one_smul, mul_assoc,
        mul_inv_cancel₀ (sqrt_pos.mpr hx).ne', mul_one]; abel
    have hyb' : y' = sqrt δ • ((sqrt δ)⁻¹ • (y' - t • x')) + (t * sqrt α) • ((sqrt α)⁻¹ • x') := by
      rw [smul_smul, smul_smul, mul_inv_cancel₀ (sqrt_pos.mpr hδ).ne', one_smul, mul_assoc,
        mul_inv_cancel₀ (sqrt_pos.mpr hx).ne', mul_one]; abel
    rw [hyb, Frame.act_comp]
    have ea : F.inv.act ((sqrt α)⁻¹ • x) = e0 := by
      rw [show (sqrt α)⁻¹ • x = F.act e0 by rw [F.act_e0]; rfl, F.inv_act_act]
    have eb : F.inv.act ((sqrt δ)⁻¹ • (y - t • x)) = e1 := by
      rw [show (sqrt δ)⁻¹ • (y - t • x) = F.act e1 by rw [F.act_e1]; rfl, F.inv_act_act]
    rw [Frame.act_add, Frame.act_smul F.inv (sqrt δ), Frame.act_smul F.inv (t * sqrt α), ea, eb,
      Frame.act_add, Frame.act_smul, Frame.act_smul, F'.act_e0, F'.act_e1]
    exact hyb'.symm

namespace ThreeNGonPacking

variable {n : ℕ} {R : ℝ}

lemma IsImage.symm {Q P : ThreeNGonPacking n R} {G : Frame} {σ : Equiv.Perm (Fin 3)}
    {s : Fin 3 → ℤ} (h : Q.IsImage P G σ s) :
    P.IsImage Q G.inv σ.symm (fun j => -s (σ.symm j)) := by
  intro j k
  have e := h (σ.symm j) (k + -s (σ.symm j))
  rw [Equiv.apply_symm_apply, show k + -s (σ.symm j) + s (σ.symm j) = k by ring] at e
  rw [e, Frame.inv_act_act]

lemma Congruent.symm {Q P : ThreeNGonPacking n R} (h : Q.Congruent P) : P.Congruent Q := by
  obtain ⟨G, σ, s, h⟩ := h
  exact ⟨_, _, _, h.symm⟩

end ThreeNGonPacking

end

end NGonN3
