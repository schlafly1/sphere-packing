/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
N = 3 classification at the optimum `cos a = -1/3`: every optimal 3-packing is, up to an
orthogonal map of ℝ³ (isometry of S²) and a cyclic relabelling of the triangles, exactly
Class I (`n3TetrahedralPacking`) or Class II (`n3FlippedLunePacking`), as vertex sets.
-/
module

public import SphereTriangles.N3Rigidity
public meta import SphereTriangles.N3Rigidity


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

/-! ### Reference frame of the Class I / II packings -/

def sq2 : ℝ := Real.sqrt 2
theorem sq2_sq : sq2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sq2_pos : 0 < sq2 := Real.sqrt_pos.2 (by norm_num)

def U01 : Vec3 := ![sq2 / 2, 0, -sq2 / 2]
def U12 : Vec3 := ![-sq2 / 2, sq2 / 2, 0]
def U20 : Vec3 := ![0, -sq2 / 2, sq2 / 2]
def E1 : Vec3 := ![-(sq2 * sq3 / 6), 2 * (sq2 * sq3 / 6), -(sq2 * sq3 / 6)]

lemma tI0 : n3TetrahedralPacking.triangles 0 = F0_plus := rfl
lemma tI1 : n3TetrahedralPacking.triangles 1 = F1_plus := rfl
lemma tI2 : n3TetrahedralPacking.triangles 2 = F2_plus := rfl
lemma tII0 : n3FlippedLunePacking.triangles 0 = F0_plus := rfl
lemma tII1 : n3FlippedLunePacking.triangles 1 = F1_plus := rfl
lemma tII2 : n3FlippedLunePacking.triangles 2 = F2_minus := rfl
lemma f00 : F0_plus.v 0 = v_Tet0 := rfl
lemma f01 : F0_plus.v 1 = v_Tet1 := rfl
lemma f02 : F0_plus.v 2 = v_Tet2 := rfl
lemma f10 : F1_plus.v 0 = v_Tet0 := rfl
lemma f11 : F1_plus.v 1 = v_Tet2 := rfl
lemma f12 : F1_plus.v 2 = v_Tet3 := rfl
lemma f20 : F2_plus.v 0 = v_Tet0 := rfl
lemma f21 : F2_plus.v 1 = v_Tet3 := rfl
lemma f22 : F2_plus.v 2 = v_Tet1 := rfl
lemma m0 : F2_minus.v 0 = v_W0 := rfl
lemma m1 : F2_minus.v 1 = v_W1 := rfl
lemma m2 : F2_minus.v 2 = v_W2 := rfl

macro "num_tac" : tactic => `(tactic| (
  simp only [tI0, tI1, tI2, tII0, tII1, tII2, f00, f01, f02, f10, f11, f12, f20, f21, f22,
    m0, m1, m2, U01, U12, U20, E1, v_Tet0, v_Tet1, v_Tet2, v_Tet3, v_W0, v_W1, v_W2, dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Fin.isValue]
  <;> ring_nf
  <;> (try simp only [sq2_sq, sq3_sq])
  <;> (try ring_nf)
  <;> (try nlinarith [mul_pos sq2_pos sq3_pos, sq2_pos, sq3_pos])))

theorem refSepI : Separators n3TetrahedralPacking U01 U12 U20 := by
  refine ⟨by num_tac, by num_tac, by num_tac, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k <;>
    match k with
    | 0 => num_tac
    | 1 => num_tac
    | 2 => num_tac

theorem refSepII : Separators n3FlippedLunePacking U01 U12 U20 := by
  refine ⟨by num_tac, by num_tac, by num_tac, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k <;>
    match k with
    | 0 => num_tac
    | 1 => num_tac
    | 2 => num_tac

/-! ### The orthogonal map sending the reference frame to a given frame -/

def Qmap (g₀ g₁ g₂ : Vec3) (x : Vec3) : Vec3 :=
  fun j => dot U01 x * g₀ j + dot E1 x * g₁ j + dot v_Tet0 x * g₂ j

lemma parseval_ref (x y : Vec3) :
    dot U01 x * dot U01 y + dot E1 x * dot E1 y + dot v_Tet0 x * dot v_Tet0 y = dot x y := by
  num_tac

lemma Qmap_dot_expand (g₀ g₁ g₂ x y : Vec3) :
    dot (Qmap g₀ g₁ g₂ x) (Qmap g₀ g₁ g₂ y) =
      dot U01 x * dot U01 y * dot g₀ g₀ + dot E1 x * dot E1 y * dot g₁ g₁
      + dot v_Tet0 x * dot v_Tet0 y * dot g₂ g₂
      + (dot U01 x * dot E1 y + dot E1 x * dot U01 y) * dot g₀ g₁
      + (dot E1 x * dot v_Tet0 y + dot v_Tet0 x * dot E1 y) * dot g₁ g₂
      + (dot U01 x * dot v_Tet0 y + dot v_Tet0 x * dot U01 y) * dot g₀ g₂ := by
  unfold Qmap
  generalize dot U01 x = a; generalize dot E1 x = b; generalize dot v_Tet0 x = c
  generalize dot U01 y = a'; generalize dot E1 y = b'; generalize dot v_Tet0 y = c'
  unfold dot; ring

theorem Qmap_dot (g₀ g₁ g₂ : Vec3) (h00 : dot g₀ g₀ = 1) (h11 : dot g₁ g₁ = 1)
    (h22 : dot g₂ g₂ = 1) (h01 : dot g₀ g₁ = 0) (h12 : dot g₁ g₂ = 0) (h02 : dot g₀ g₂ = 0)
    (x y : Vec3) : dot (Qmap g₀ g₁ g₂ x) (Qmap g₀ g₁ g₂ y) = dot x y := by
  rw [Qmap_dot_expand, h00, h11, h22, h01, h12, h02]
  linear_combination parseval_ref x y

lemma det_comb (g₀ g₁ g₂ : Vec3) (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) :
    det3 (fun j => a₀ * g₀ j + a₁ * g₁ j + a₂ * g₂ j) (fun j => b₀ * g₀ j + b₁ * g₁ j + b₂ * g₂ j)
      (fun j => c₀ * g₀ j + c₁ * g₁ j + c₂ * g₂ j) =
      det3 g₀ g₁ g₂ * (a₀ * (b₁ * c₂ - b₂ * c₁) - a₁ * (b₀ * c₂ - b₂ * c₀)
        + a₂ * (b₀ * c₁ - b₁ * c₀)) := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  ring

lemma det_ref (x y z : Vec3) :
    dot U01 x * (dot E1 y * dot v_Tet0 z - dot v_Tet0 y * dot E1 z)
      - dot E1 x * (dot U01 y * dot v_Tet0 z - dot v_Tet0 y * dot U01 z)
      + dot v_Tet0 x * (dot U01 y * dot E1 z - dot E1 y * dot U01 z) = det3 x y z := by
  unfold det3 cross
  num_tac

theorem Qmap_det (g₀ g₁ g₂ x y z : Vec3) :
    det3 (Qmap g₀ g₁ g₂ x) (Qmap g₀ g₁ g₂ y) (Qmap g₀ g₁ g₂ z) = det3 g₀ g₁ g₂ * det3 x y z := by
  unfold Qmap; rw [det_comb, det_ref]

lemma Qmap_neg (g₀ g₁ g₂ x : Vec3) : Qmap g₀ g₁ g₂ (negVec x) = negVec (Qmap g₀ g₁ g₂ x) := by
  funext j; simp only [Qmap, negVec, dot_negVec_right]; ring

lemma Qmap_coeffs (g₀ g₁ g₂ x : Vec3) (a b c : ℝ) (ha : dot U01 x = a) (hb : dot E1 x = b)
    (hc : dot v_Tet0 x = c) : Qmap g₀ g₁ g₂ x = fun j => a * g₀ j + b * g₁ j + c * g₂ j := by
  unfold Qmap; rw [ha, hb, hc]

lemma cU01 : dot U01 U01 = 1 ∧ dot E1 U01 = 0 ∧ dot v_Tet0 U01 = 0 :=
  ⟨by num_tac, by num_tac, by num_tac⟩
lemma cU12 : dot U01 U12 = -1 / 2 ∧ dot E1 U12 = sq3 / 2 ∧ dot v_Tet0 U12 = 0 :=
  ⟨by num_tac, by num_tac, by num_tac⟩
lemma cU20 : dot U01 U20 = -1 / 2 ∧ dot E1 U20 = -(sq3 / 2) ∧ dot v_Tet0 U20 = 0 :=
  ⟨by num_tac, by num_tac, by num_tac⟩
lemma cV0 : dot U01 v_Tet0 = 0 ∧ dot E1 v_Tet0 = 0 ∧ dot v_Tet0 v_Tet0 = 1 :=
  ⟨by num_tac, by num_tac, by num_tac⟩
lemma cW0 : dot U01 v_W0 = 0 ∧ dot E1 v_W0 = 0 ∧ dot v_Tet0 v_W0 = -1 :=
  ⟨by num_tac, by num_tac, by num_tac⟩

/-! ### Images of triangles under an orthogonal map (reordering if orientation flips) -/

lemma det3_swap23 (a b c : Vec3) : det3 a c b = -det3 a b c := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  ring

theorem exists_image (Q : Vec3 → Vec3) (κ : ℝ) (hQd : ∀ x y, dot (Q x) (Q y) = dot x y)
    (hκ : κ = 1 ∨ κ = -1) (hdet : ∀ x y z, det3 (Q x) (Q y) (Q z) = κ * det3 x y z)
    (T : SphericalTriangle) (heq : T.IsEquilateralWithEdgeCos (-1 / 3)) :
    ∃ T' : SphericalTriangle, T'.v 0 = Q (T.v 0) ∧ (∀ k, ∃ k', T'.v k = Q (T.v k')) ∧
      (∀ k, ∃ k', Q (T.v k) = T'.v k') ∧ T'.IsEquilateralWithEdgeCos (-1 / 3) := by
  obtain ⟨h01, h12, h20⟩ := heq
  rcases hκ with hκ | hκ
  · refine ⟨⟨fun k => Q (T.v k), fun k => by
        show dot (Q (T.v k)) (Q (T.v k)) = 1
        rw [hQd]; exact T.unit_vertices k, by
        show det3 (Q (T.v 0)) (Q (T.v 1)) (Q (T.v 2)) > 0
        rw [hdet, hκ, one_mul]; exact T.pos_oriented⟩, rfl,
      fun k => ⟨k, rfl⟩, fun k => ⟨k, rfl⟩, ?_, ?_, ?_⟩
    · show dot (Q (T.v 0)) (Q (T.v 1)) = _; rw [hQd]; exact h01
    · show dot (Q (T.v 1)) (Q (T.v 2)) = _; rw [hQd]; exact h12
    · show dot (Q (T.v 2)) (Q (T.v 0)) = _; rw [hQd]; exact h20
  · refine ⟨⟨![Q (T.v 0), Q (T.v 2), Q (T.v 1)], ?_, ?_⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      match k with
      | 0 => show dot (Q (T.v 0)) (Q (T.v 0)) = 1; rw [hQd]; exact T.unit_vertices 0
      | 1 => show dot (Q (T.v 2)) (Q (T.v 2)) = 1; rw [hQd]; exact T.unit_vertices 2
      | 2 => show dot (Q (T.v 1)) (Q (T.v 1)) = 1; rw [hQd]; exact T.unit_vertices 1
    · show det3 (Q (T.v 0)) (Q (T.v 2)) (Q (T.v 1)) > 0
      rw [hdet, hκ, det3_swap23]; have := T.pos_oriented; linarith
    · intro k
      match k with
      | 0 => exact ⟨0, rfl⟩
      | 1 => exact ⟨2, rfl⟩
      | 2 => exact ⟨1, rfl⟩
    · intro k
      match k with
      | 0 => exact ⟨0, rfl⟩
      | 1 => exact ⟨2, rfl⟩
      | 2 => exact ⟨1, rfl⟩
    · show dot (Q (T.v 0)) (Q (T.v 2)) = _; rw [hQd, dot_comm]; exact h20
    · show dot (Q (T.v 2)) (Q (T.v 1)) = _; rw [hQd, dot_comm]; exact h12
    · show dot (Q (T.v 1)) (Q (T.v 0)) = _; rw [hQd, dot_comm]; exact h01

theorem lune_transport {Q : Vec3 → Vec3} (hQd : ∀ x y, dot (Q x) (Q y) = dot x y)
    {R T' : SphericalTriangle} {N₁ N₂ n₁ n₂ : Vec3} (L : LuneTriangle R N₁ N₂)
    (heq' : T'.IsEquilateralWithEdgeCos (-1 / 3)) (hv : ∀ k, ∃ k', T'.v k = Q (R.v k'))
    (h1 : Q N₁ = n₁) (h2 : Q N₂ = n₂) : LuneTriangle T' n₁ n₂ := by
  subst h1 h2
  refine ⟨heq', by rw [hQd]; exact L.hn₁, by rw [hQd]; exact L.hn₂, by rw [hQd]; exact L.h12,
    fun k => ?_, fun k => ?_⟩
  · obtain ⟨k', hk⟩ := hv k; rw [hk, hQd]; exact L.h₁ k'
  · obtain ⟨k', hk⟩ := hv k; rw [hk, hQd]; exact L.h₂ k'

theorem finish_one {Q : Vec3 → Vec3} {κ : ℝ} (hQd : ∀ x y, dot (Q x) (Q y) = dot x y)
    (hκ : κ = 1 ∨ κ = -1) (hdet : ∀ x y z, det3 (Q x) (Q y) (Q z) = κ * det3 x y z)
    {T R : SphericalTriangle} {n₁ n₂ N₁ N₂ : Vec3} (L : LuneTriangle T n₁ n₂)
    (LR : LuneTriangle R N₁ N₂) (hN₁ : Q N₁ = n₁) (hN₂ : Q N₂ = n₂) (m : Fin 3)
    (hm1 : dot n₁ (T.v m) = 0) (hm2 : dot n₂ (T.v m) = 0) (hpole : T.v m = Q (R.v 0)) :
    (∀ k, ∃ k', T.v k = Q (R.v k')) ∧ (∀ k, ∃ k', Q (R.v k) = T.v k') := by
  obtain ⟨T', h0, hv, hv', heq'⟩ := exists_image Q κ hQd hκ hdet R LR.heq
  have L' := lune_transport hQd LR heq' hv hN₁ hN₂
  have hp : T.v m = T'.v 0 := by rw [h0]; exact hpole
  have A := lune_triangle_unique L L' m 0 hm1 hm2 hp
  have B := lune_triangle_unique L' L 0 m (hp ▸ hm1) (hp ▸ hm2) hp.symm
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨k', hk⟩ := A k; obtain ⟨k'', hk'⟩ := hv k'; exact ⟨k'', hk.trans hk'⟩
  · obtain ⟨k', hk⟩ := hv' k; obtain ⟨k'', hk'⟩ := B k'; exact ⟨k'', hk.trans hk'⟩

/-! ### Core classification with a fixed labelling -/

lemma Separators.dot_rel {P : ThreeTrianglePacking n3OptimalCosEdge} {u₀₁ u₁₂ u₂₀ : Vec3}
    (S : Separators P u₀₁ u₁₂ u₂₀) (x : Vec3) : dot u₂₀ x = -dot u₀₁ x - dot u₁₂ x := by
  obtain ⟨d01, d12, d20⟩ := S.dots
  have hsum : u₀₁ + u₁₂ + u₂₀ = 0 := eq_zero_of_dot_self_zero (by
    rw [dot_sum3_self, S.hu01, S.hu12, S.hu20, d01, d12, d20]; norm_num)
  have h := dot_mid_of_sum_zero hsum x
  have h2 : ∀ j, u₂₀ j = -u₀₁ j - u₁₂ j := fun j => by
    have := congrFun hsum j; simp only [Pi.add_apply, Pi.zero_apply] at this; linarith
  unfold dot; simp only [h2]; ring

lemma dot_smul_fun (a c : Vec3) (σ : ℝ) : dot a (fun j => σ * c j) = σ * dot a c := by
  unfold dot; ring

lemma dot_neg_right' (a b : Vec3) : dot a (-b) = -dot a b := by
  unfold dot; simp only [Pi.neg_apply]; ring

theorem n3_core (P : ThreeTrianglePacking n3OptimalCosEdge) (u₀₁ u₁₂ u₂₀ : Vec3)
    (S : Separators P u₀₁ u₁₂ u₂₀) (p : Vec3) (hp1 : dot u₀₁ p = 0) (hp2 : dot u₁₂ p = 0)
    (hpp : dot p p = 1) (m₀ m₁ m₂ : Fin 3) (h0 : (P.triangles 0).v m₀ = p)
    (h1 : (P.triangles 1).v m₁ = p)
    (h2 : (P.triangles 2).v m₂ = p ∨ (P.triangles 2).v m₂ = -p) :
    ∃ (Q : Vec3 → Vec3) (R : ThreeTrianglePacking n3OptimalCosEdge),
      (R = n3TetrahedralPacking ∨ R = n3FlippedLunePacking) ∧
      (∀ x y, dot (Q x) (Q y) = dot x y) ∧
      ∀ i k, (∃ k', (P.triangles i).v k = Q ((R.triangles i).v k')) ∧
        (∃ k', Q ((R.triangles i).v k) = (P.triangles i).v k') := by
  obtain ⟨d01, d12, d20⟩ := S.dots
  have rel := S.dot_rel
  have hu20 : ∀ j, u₂₀ j = -u₀₁ j - u₁₂ j := by
    have hsum : u₀₁ + u₁₂ + u₂₀ = 0 := eq_zero_of_dot_self_zero (by
      rw [dot_sum3_self, S.hu01, S.hu12, S.hu20, d01, d12, d20]; norm_num)
    intro j; have := congrFun hsum j; simp only [Pi.add_apply, Pi.zero_apply] at this; linarith
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : Vec3, g₁ = fun j => (u₀₁ j + 2 * u₁₂ j) * (sq3 / 3) := ⟨_, rfl⟩
  have hg1j : ∀ j, g₁ j = (u₀₁ j + 2 * u₁₂ j) * (sq3 / 3) := fun j => by rw [hg₁]
  have hg11 : dot g₁ g₁ = 1 := by
    have : dot g₁ g₁ = (sq3 / 3) ^ 2 * (dot u₀₁ u₀₁ + 4 * dot u₀₁ u₁₂ + 4 * dot u₁₂ u₁₂) := by
      unfold dot; simp only [hg1j]; ring
    rw [this, S.hu01, S.hu12, d01]; linear_combination (1 / 3) * sq3_sq
  have hg01 : dot u₀₁ g₁ = 0 := by
    have : dot u₀₁ g₁ = (sq3 / 3) * (dot u₀₁ u₀₁ + 2 * dot u₀₁ u₁₂) := by
      unfold dot; simp only [hg1j]; ring
    rw [this, S.hu01, d01]; ring
  obtain ⟨c, hc⟩ : ∃ c : Vec3, c = cross u₀₁ g₁ := ⟨_, rfl⟩
  have hcc : dot c c = 1 := by
    rw [hc, lagrange_dot_cross, S.hu01, hg11, hg01, dot_comm g₁ u₀₁, hg01]; ring
  have hc0 : dot u₀₁ c = 0 := by
    rw [hc]; unfold dot cross
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]; ring
  have hc1 : dot g₁ c = 0 := by
    rw [hc]; unfold dot cross
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]; ring
  have hc12 : dot u₁₂ c = 0 := by
    rw [hc]; unfold dot cross
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, hg1j]; ring
  obtain ⟨σ, hσ, hpσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ p = fun j => σ * c j := by
    rcases pole_pm u₀₁ u₁₂ c p (-1 / 2) S.hu01 S.hu12 d01 (by norm_num) hcc hpp hc0 hc12
      hp1 hp2 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; funext j; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; funext j; simp only [Pi.neg_apply]; ring⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set g₂ : Vec3 := fun j => σ * c j with hg₂
  have h22 : dot g₂ g₂ = 1 := by
    rw [hg₂, dot_smul_fun, dot_comm, dot_smul_fun, hcc]; linarith
  have h02 : dot u₀₁ g₂ = 0 := by rw [hg₂, dot_smul_fun, hc0]; ring
  have h12 : dot g₁ g₂ = 0 := by rw [hg₂, dot_smul_fun, hc1]; ring
  set Q := Qmap u₀₁ g₁ g₂ with hQ
  have hQd : ∀ x y, dot (Q x) (Q y) = dot x y :=
    Qmap_dot u₀₁ g₁ g₂ S.hu01 hg11 h22 hg01 h12 h02
  have hdg : det3 u₀₁ g₁ g₂ = σ := by
    unfold det3; rw [← hc, hg₂, dot_smul_fun, hcc]; ring
  have hdet : ∀ x y z, det3 (Q x) (Q y) (Q z) = σ * det3 x y z := by
    intro x y z; rw [hQ, Qmap_det, hdg]
  -- images of the reference separators and poles
  have QU01 : Q U01 = u₀₁ := by
    rw [hQ, Qmap_coeffs _ _ _ _ 1 0 0 cU01.1 cU01.2.1 cU01.2.2]; funext j; ring
  have QU12 : Q U12 = u₁₂ := by
    rw [hQ, Qmap_coeffs _ _ _ _ _ _ _ cU12.1 cU12.2.1 cU12.2.2]; funext j; rw [hg1j]
    linear_combination ((u₀₁ j + 2 * u₁₂ j) / 6) * sq3_sq
  have QU20 : Q U20 = u₂₀ := by
    rw [hQ, Qmap_coeffs _ _ _ _ _ _ _ cU20.1 cU20.2.1 cU20.2.2]; funext j; rw [hg1j]
    linear_combination (-(u₀₁ j + 2 * u₁₂ j) / 6) * sq3_sq - hu20 j
  have QV0 : Q v_Tet0 = p := by
    rw [hQ, Qmap_coeffs _ _ _ _ _ _ _ cV0.1 cV0.2.1 cV0.2.2, hpσ]; funext j; simp only [hg₂]; ring
  have QW0 : Q v_W0 = -p := by
    rw [hQ, Qmap_coeffs _ _ _ _ _ _ _ cW0.1 cW0.2.1 cW0.2.2, hpσ]; funext j
    simp only [hg₂, Pi.neg_apply]; ring
  have nQ : ∀ x, Q (negVec x) = negVec (Q x) := fun x => by rw [hQ]; exact Qmap_neg _ _ _ x
  obtain ⟨L0, L1, L2⟩ := S.lune
  -- pole orthogonality
  have pz : ∀ n : Vec3, (n = u₀₁ ∨ n = u₁₂ ∨ n = u₂₀) → dot n p = 0 ∧ dot (negVec n) p = 0 ∧
      dot n (-p) = 0 ∧ dot (negVec n) (-p) = 0 := by
    intro n hn
    have : dot n p = 0 := by
      rcases hn with h | h | h <;> rw [h]
      · exact hp1
      · exact hp2
      · rw [rel, hp1, hp2]; ring
    refine ⟨this, ?_, ?_, ?_⟩
    · rw [dot_negVec_left, this]; ring
    · rw [dot_neg_right', this]; ring
    · rw [dot_negVec_left, dot_neg_right', this]; ring
  have z01 := pz u₀₁ (Or.inl rfl)
  have z12 := pz u₁₂ (Or.inr (Or.inl rfl))
  have z20 := pz u₂₀ (Or.inr (Or.inr rfl))
  have r0 := fun (R : ThreeTrianglePacking n3OptimalCosEdge) (SR : Separators R U01 U12 U20)
      (hR : (R.triangles 0).v 0 = v_Tet0) =>
    finish_one hQd hσ hdet L0 SR.lune.1 QU01 (by rw [nQ, QU20]) m₀
      (by rw [h0]; exact z01.1) (by rw [h0]; exact z20.2.1) (by rw [h0, hR, QV0])
  have r1 := fun (R : ThreeTrianglePacking n3OptimalCosEdge) (SR : Separators R U01 U12 U20)
      (hR : (R.triangles 1).v 0 = v_Tet0) =>
    finish_one hQd hσ hdet L1 SR.lune.2.1 QU12 (by rw [nQ, QU01]) m₁
      (by rw [h1]; exact z12.1) (by rw [h1]; exact z01.2.1) (by rw [h1, hR, QV0])
  rcases h2 with h2 | h2
  · have r2 := finish_one hQd hσ hdet L2 refSepI.lune.2.2 QU20 (by rw [nQ, QU12]) m₂
      (by rw [h2]; exact z20.1) (by rw [h2]; exact z12.2.1) (by rw [h2]; exact QV0.symm)
    have a0 := r0 _ refSepI rfl
    have a1 := r1 _ refSepI rfl
    refine ⟨Q, n3TetrahedralPacking, Or.inl rfl, hQd, fun i k => ?_⟩
    match i with
    | 0 => exact ⟨a0.1 k, a0.2 k⟩
    | 1 => exact ⟨a1.1 k, a1.2 k⟩
    | 2 => exact ⟨r2.1 k, r2.2 k⟩
  · have r2 := finish_one hQd hσ hdet L2 refSepII.lune.2.2 QU20 (by rw [nQ, QU12]) m₂
      (by rw [h2]; exact z20.2.2.1) (by rw [h2]; exact z12.2.2.2) (by rw [h2]; exact QW0.symm)
    have a0 := r0 _ refSepII rfl
    have a1 := r1 _ refSepII rfl
    refine ⟨Q, n3FlippedLunePacking, Or.inr rfl, hQd, fun i k => ?_⟩
    match i with
    | 0 => exact ⟨a0.1 k, a0.2 k⟩
    | 1 => exact ⟨a1.1 k, a1.2 k⟩
    | 2 => exact ⟨r2.1 k, r2.2 k⟩


/-! ### Relabelling and the full classification -/

def ThreeTrianglePacking.rot {c : ℝ} (P : ThreeTrianglePacking c) (r : Fin 3) :
    ThreeTrianglePacking c where
  triangles i := P.triangles (i + r)
  equilateral i := P.equilateral (i + r)
  pairwise_disjoint i j hij := P.pairwise_disjoint _ _ (fun h => hij (add_right_cancel h))

lemma Separators.rot1 {P : ThreeTrianglePacking n3OptimalCosEdge} {u₀₁ u₁₂ u₂₀ : Vec3}
    (S : Separators P u₀₁ u₁₂ u₂₀) : Separators (P.rot 1) u₁₂ u₂₀ u₀₁ :=
  ⟨S.hu12, S.hu20, S.hu01, S.b1, S.b2, S.c2, S.c0, S.a0, S.a1⟩

lemma Separators.rot2 {P : ThreeTrianglePacking n3OptimalCosEdge} {u₀₁ u₁₂ u₂₀ : Vec3}
    (S : Separators P u₀₁ u₁₂ u₂₀) : Separators (P.rot 2) u₂₀ u₀₁ u₁₂ :=
  ⟨S.hu20, S.hu01, S.hu12, S.c2, S.c0, S.a0, S.a1, S.b1, S.b2⟩

/-- **N = 3 classification.** Every optimal 3-packing (`cos a = -1/3`, i.e. θ = 120°) is, after
    a cyclic relabelling `i ↦ i + r` of its triangles, the image of Class I
    (`n3TetrahedralPacking`) or Class II (`n3FlippedLunePacking`) under an orthogonal map `Q`
    of ℝ³ (an isometry of S²): each triangle has exactly the vertex set of the corresponding
    reference triangle mapped by `Q`. -/
theorem n3_classification (P : ThreeTrianglePacking n3OptimalCosEdge) :
    ∃ (Q : Vec3 → Vec3) (r : Fin 3) (R : ThreeTrianglePacking n3OptimalCosEdge),
      (R = n3TetrahedralPacking ∨ R = n3FlippedLunePacking) ∧
      (∀ x y, dot (Q x) (Q y) = dot x y) ∧
      ∀ i k, (∃ k', (P.triangles (i + r)).v k = Q ((R.triangles i).v k')) ∧
        (∃ k', Q ((R.triangles i).v k) = (P.triangles (i + r)).v k') := by
  obtain ⟨u₀₁, u₁₂, u₂₀, S⟩ := exists_separators P
  obtain ⟨d01, d12, d20⟩ := S.dots
  have rel := S.dot_rel
  obtain ⟨L0, L1, L2⟩ := S.lune
  obtain ⟨m₀, a1, a2⟩ := triangle_vertex_on_both_circles _ L0.heq _ _ L0.hn₁ L0.hn₂ L0.h₁ L0.h₂
    L0.h12
  obtain ⟨m₁, b1, b2⟩ := triangle_vertex_on_both_circles _ L1.heq _ _ L1.hn₁ L1.hn₂ L1.h₁ L1.h₂
    L1.h12
  obtain ⟨m₂, c1, c2⟩ := triangle_vertex_on_both_circles _ L2.heq _ _ L2.hn₁ L2.hn₂ L2.h₁ L2.h₂
    L2.h12
  rw [dot_negVec_left] at a2 b2 c2
  set q₀ := (P.triangles 0).v m₀
  set q₁ := (P.triangles 1).v m₁
  set q₂ := (P.triangles 2).v m₂
  have a2' : dot u₂₀ q₀ = 0 := by linarith
  have b2' : dot u₀₁ q₁ = 0 := by linarith
  have c2' : dot u₁₂ q₂ = 0 := by linarith
  have a3 : dot u₁₂ q₀ = 0 := by have := rel q₀; linarith
  have b3 : dot u₂₀ q₁ = 0 := by have := rel q₁; linarith
  have c3 : dot u₀₁ q₂ = 0 := by have := rel q₂; linarith
  have hq0 : dot q₀ q₀ = 1 := (P.triangles 0).unit_vertices m₀
  have pm1 := pole_pm u₀₁ u₁₂ q₀ q₁ (-1 / 2) S.hu01 S.hu12 d01 (by norm_num) hq0
    ((P.triangles 1).unit_vertices m₁) a1 a3 b2' b1
  have pm2 := pole_pm u₀₁ u₁₂ q₀ q₂ (-1 / 2) S.hu01 S.hu12 d01 (by norm_num) hq0
    ((P.triangles 2).unit_vertices m₂) a1 a3 c3 c2'
  rcases pm1 with e1 | e1
  · obtain ⟨Q, R, hR, hQ, H⟩ := n3_core P u₀₁ u₁₂ u₂₀ S q₀ a1 a3 hq0 m₀ m₁ m₂ rfl e1 pm2
    exact ⟨Q, 0, R, hR, hQ, fun i k => by simpa only [add_zero] using H i k⟩
  rcases pm2 with e2 | e2
  · -- odd triangle is 1: relabel by +2
    obtain ⟨Q, R, hR, hQ, H⟩ := n3_core (P.rot 2) u₂₀ u₀₁ u₁₂ S.rot2 q₀ a2' a1 hq0 m₂ m₀ m₁
      e2 rfl (Or.inr e1)
    exact ⟨Q, 2, R, hR, hQ, H⟩
  · -- odd triangle is 0: relabel by +1, pole -q₀
    have hn : dot (-q₀) (-q₀) = 1 := by rw [dot_neg_right', dot_comm, dot_neg_right']; linarith
    obtain ⟨Q, R, hR, hQ, H⟩ := n3_core (P.rot 1) u₁₂ u₂₀ u₀₁ S.rot1 (-q₀)
      (by rw [dot_neg_right', a3]; ring) (by rw [dot_neg_right', a2']; ring) hn m₁ m₂ m₀
      e1 e2 (Or.inr (by rw [neg_neg]; rfl))
    exact ⟨Q, 1, R, hR, hQ, H⟩

/-- Every optimal 3-packing is, after a cyclic relabeling, the orthogonal image of
Class I or Class II, as vertex sets of the explicit tetrahedron and flipped-lune faces. -/
theorem n3_classification_vertices (P : ThreeTrianglePacking n3OptimalCosEdge) :
    ∃ (Q : Vec3 → Vec3) (r : Fin 3),
      (∀ x y, dot (Q x) (Q y) = dot x y) ∧
      ((∀ i k,
          (∃ k', (P.triangles (i + r)).v k = Q (classIVerts i k')) ∧
          (∃ k', Q (classIVerts i k) = (P.triangles (i + r)).v k')) ∨
       (∀ i k,
          (∃ k', (P.triangles (i + r)).v k = Q (classIIVerts i k')) ∧
          (∃ k', Q (classIIVerts i k) = (P.triangles (i + r)).v k'))) := by
  obtain ⟨Q, r, R, hR, hQ, hV⟩ := n3_classification P
  refine ⟨Q, r, hQ, ?_⟩
  rcases hR with hR | hR
  · left
    intro i k
    have hv : (R.triangles i).v = classIVerts i := by
      subst hR
      fin_cases i <;> rfl
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hV i k
    exact ⟨⟨k1, by simpa [hv] using hk1⟩, ⟨k2, by simpa [hv] using hk2⟩⟩
  · right
    intro i k
    have hv : (R.triangles i).v = classIIVerts i := by
      subst hR
      fin_cases i <;> rfl
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hV i k
    exact ⟨⟨k1, by simpa [hv] using hk1⟩, ⟨k2, by simpa [hv] using hk2⟩⟩

end

end SphereTriangles
