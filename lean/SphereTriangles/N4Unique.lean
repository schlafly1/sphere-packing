/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
N = 4 uniqueness at the optimum `cos a = -1/3`: every optimal 4-packing is the image of the
regular-tetrahedron packing `n4TetrahedralPacking` under an orthogonal map of ℝ³ (an isometry
of S²), triangle by triangle, as vertex sets.  No relabelling is needed.
-/
module

public import SphereTriangles.N3Classify
public meta import SphereTriangles.N3Classify


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

lemma negVec_negVec (x : Vec3) : negVec (negVec x) = x := by funext j; simp [negVec]

lemma LuneTriangle.swap {T : SphericalTriangle} {a b : Vec3} (L : LuneTriangle T a b) :
    LuneTriangle T b a :=
  ⟨L.heq, L.hn₂, L.hn₁, by rw [dot_comm]; exact L.h12, L.h₂, L.h₁⟩

lemma normal_not_perp_all (T : SphericalTriangle) (heq : T.IsEquilateralWithEdgeCos (-1 / 3))
    (n : Vec3) (hn : dot n n = 1) (hz : ∀ k, dot n (T.v k) = 0) : False := by
  have h := equilateral_dual_cone_norm_identity T (-1 / 3) heq n hn
  rw [hz 0, hz 1, hz 2] at h
  have := T.pos_oriented
  nlinarith

/-- With three pairwise-lune normals, every vertex is orthogonal to exactly two of them. -/
lemma vtype {T : SphericalTriangle} {a b c : Vec3} (Lab : LuneTriangle T a b)
    (Lbc : LuneTriangle T b c) (Lac : LuneTriangle T a c) (k : Fin 3) :
    (dot a (T.v k) = 0 ∧ dot b (T.v k) = 0 ∧ 0 < dot c (T.v k)) ∨
    (dot b (T.v k) = 0 ∧ dot c (T.v k) = 0 ∧ 0 < dot a (T.v k)) ∨
    (dot a (T.v k) = 0 ∧ dot c (T.v k) = 0 ∧ 0 < dot b (T.v k)) := by
  have pab := Lab.products.1 k
  have pbc := Lbc.products.1 k
  have pac := Lac.products.1 k
  have ha := Lab.h₁ k
  have hb := Lab.h₂ k
  have hc := Lbc.h₂ k
  have notall : ¬ (dot a (T.v k) = 0 ∧ dot b (T.v k) = 0 ∧ dot c (T.v k) = 0) := by
    rintro ⟨za, zb, zc⟩
    obtain ⟨m, ma, mb⟩ := triangle_vertex_on_both_circles T Lab.heq a b Lab.hn₁ Lab.hn₂ Lab.h₁
      Lab.h₂ Lab.h12
    by_cases hkm : k = m
    · subst hkm
      apply normal_not_perp_all T Lab.heq c Lbc.hn₂
      intro j
      by_cases hj : j = k
      · subst hj; exact zc
      · rcases Lab.vertex_type k ma mb j hj with ⟨_, h⟩ | ⟨_, h⟩
        · rcases mul_eq_zero.1 (Lbc.products.1 j) with h' | h'
          · linarith
          · exact h'
        · rcases mul_eq_zero.1 (Lac.products.1 j) with h' | h'
          · linarith
          · exact h'
    · exact no_two_on_axis a b (T.v m) (T.v k) Lab.hn₁ Lab.hn₂ Lab.h12 (T.unit_vertices m)
        (T.unit_vertices k) (eq_dot_of_ne T Lab.heq m k (Ne.symm hkm)) ma mb za zb
  by_cases za : dot a (T.v k) = 0 <;> by_cases zb : dot b (T.v k) = 0 <;>
    by_cases zc : dot c (T.v k) = 0
  · exact absurd ⟨za, zb, zc⟩ notall
  · exact Or.inl ⟨za, zb, lt_of_le_of_ne hc (Ne.symm zc)⟩
  · exact Or.inr (Or.inr ⟨za, zc, lt_of_le_of_ne hb (Ne.symm zb)⟩)
  · exact absurd pbc (mul_ne_zero zb zc)
  · exact Or.inr (Or.inl ⟨zb, zc, lt_of_le_of_ne ha (Ne.symm za)⟩)
  · exact absurd pac (mul_ne_zero za zc)
  · exact absurd pab (mul_ne_zero za zb)
  · exact absurd pab (mul_ne_zero za zb)

lemma find_match {T T' : SphericalTriangle} {n₁ n₂ n₃ : Vec3} (L' : LuneTriangle T' n₁ n₂)
    (hpos : ∀ k', dot n₁ (T'.v k') = 0 → dot n₂ (T'.v k') = 0 → 0 < dot n₃ (T'.v k'))
    (k : Fin 3) (h1 : dot n₁ (T.v k) = 0) (h2 : dot n₂ (T.v k) = 0) (h3 : 0 < dot n₃ (T.v k)) :
    ∃ k', T.v k = T'.v k' := by
  obtain ⟨m, ma, mb⟩ := triangle_vertex_on_both_circles T' L'.heq n₁ n₂ L'.hn₁ L'.hn₂ L'.h₁
    L'.h₂ L'.h12
  rcases pole_pm n₁ n₂ (T'.v m) (T.v k) (1 / 2) L'.hn₁ L'.hn₂ L'.h12 (by norm_num)
    (T'.unit_vertices m) (T.unit_vertices k) ma mb h1 h2 with e | e
  · exact ⟨m, e⟩
  · exfalso; have := hpos m ma mb; rw [e, dot_neg_right'] at h3; linarith

/-- A 120° triangle is determined (as a vertex set) by three pairwise-lune dual normals. -/
theorem tri_from_normals_unique {T T' : SphericalTriangle} {a b c : Vec3}
    (Lab : LuneTriangle T a b) (Lbc : LuneTriangle T b c) (Lac : LuneTriangle T a c)
    (Lab' : LuneTriangle T' a b) (Lbc' : LuneTriangle T' b c) (Lac' : LuneTriangle T' a c) :
    ∀ k, ∃ k', T.v k = T'.v k' := by
  intro k
  rcases vtype Lab Lbc Lac k with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine find_match Lab' (fun k' z1 z2 => ?_) k h1 h2 h3
    rcases vtype Lab' Lbc' Lac' k' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      first | exact h | linarith
  · refine find_match Lbc' (fun k' z1 z2 => ?_) k h1 h2 h3
    rcases vtype Lab' Lbc' Lac' k' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      first | exact h | linarith
  · refine find_match Lac' (fun k' z1 z2 => ?_) k h1 h2 h3
    rcases vtype Lab' Lbc' Lac' k' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      first | exact h | linarith

/-! ### Sub-packings of three and separators -/

def FourTrianglePacking.sub3 {c : ℝ} (P : FourTrianglePacking c) (i j k : Fin 4)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ThreeTrianglePacking c where
  triangles := ![P.triangles i, P.triangles j, P.triangles k]
  equilateral a := by
    match a with
    | 0 => exact P.equilateral i
    | 1 => exact P.equilateral j
    | 2 => exact P.equilateral k
  pairwise_disjoint a b hab := by
    match a, b with
    | 0, 0 => exact absurd rfl hab
    | 1, 1 => exact absurd rfl hab
    | 2, 2 => exact absurd rfl hab
    | 0, 1 => exact P.pairwise_disjoint i j hij
    | 0, 2 => exact P.pairwise_disjoint i k hik
    | 1, 0 => exact P.pairwise_disjoint j i (Ne.symm hij)
    | 1, 2 => exact P.pairwise_disjoint j k hjk
    | 2, 0 => exact P.pairwise_disjoint k i (Ne.symm hik)
    | 2, 1 => exact P.pairwise_disjoint k j (Ne.symm hjk)

lemma neg_nonneg_of {s : Vec3} {T : SphericalTriangle} (h : ∀ k, dot s (T.v k) ≤ 0) :
    ∀ k, 0 ≤ dot (negVec s) (T.v k) := fun k => by rw [dot_negVec_left]; linarith [h k]

lemma neg_nonpos_of {s : Vec3} {T : SphericalTriangle} (h : ∀ k, 0 ≤ dot s (T.v k)) :
    ∀ k, dot (negVec s) (T.v k) ≤ 0 := fun k => by rw [dot_negVec_left]; linarith [h k]

lemma Separators.sum_zero {P : ThreeTrianglePacking n3OptimalCosEdge} {u₀₁ u₁₂ u₂₀ : Vec3}
    (S : Separators P u₀₁ u₁₂ u₂₀) : u₀₁ + u₁₂ + u₂₀ = 0 := by
  obtain ⟨d01, d12, d20⟩ := S.dots
  exact eq_zero_of_dot_self_zero (by
    rw [dot_sum3_self, S.hu01, S.hu12, S.hu20, d01, d12, d20]; norm_num)

lemma triple_facts {P : ThreeTrianglePacking n3OptimalCosEdge} {x y z : Vec3}
    (S : Separators P x y (negVec z)) :
    LuneTriangle (P.triangles 0) x z ∧ LuneTriangle (P.triangles 1) y (negVec x) ∧
    LuneTriangle (P.triangles 2) (negVec z) (negVec y) ∧ (∀ j, y j = z j - x j) ∧
    dot x z = 1 / 2 := by
  obtain ⟨L0, L1, L2⟩ := S.lune
  rw [negVec_negVec] at L0
  refine ⟨L0, L1, L2, fun j => ?_, ?_⟩
  · have := congrFun S.sum_zero j
    simp only [Pi.add_apply, Pi.zero_apply, negVec] at this; linarith
  · have := S.dots.2.2; rw [dot_negVec_left, dot_comm] at this; linarith

structure FourSeps (P : FourTrianglePacking n3OptimalCosEdge)
    (s01 s02 s03 s12 s13 s23 : Vec3) : Prop where
  h01 : dot s01 s01 = 1
  h02 : dot s02 s02 = 1
  h03 : dot s03 s03 = 1
  h12 : dot s12 s12 = 1
  h13 : dot s13 s13 = 1
  h23 : dot s23 s23 = 1
  p01 : ∀ k, 0 ≤ dot s01 ((P.triangles 0).v k)
  q01 : ∀ k, dot s01 ((P.triangles 1).v k) ≤ 0
  p02 : ∀ k, 0 ≤ dot s02 ((P.triangles 0).v k)
  q02 : ∀ k, dot s02 ((P.triangles 2).v k) ≤ 0
  p03 : ∀ k, 0 ≤ dot s03 ((P.triangles 0).v k)
  q03 : ∀ k, dot s03 ((P.triangles 3).v k) ≤ 0
  p12 : ∀ k, 0 ≤ dot s12 ((P.triangles 1).v k)
  q12 : ∀ k, dot s12 ((P.triangles 2).v k) ≤ 0
  p13 : ∀ k, 0 ≤ dot s13 ((P.triangles 1).v k)
  q13 : ∀ k, dot s13 ((P.triangles 3).v k) ≤ 0
  p23 : ∀ k, 0 ≤ dot s23 ((P.triangles 2).v k)
  q23 : ∀ k, dot s23 ((P.triangles 3).v k) ≤ 0

theorem exists_four_seps (P : FourTrianglePacking n3OptimalCosEdge) :
    ∃ s01 s02 s03 s12 s13 s23, FourSeps P s01 s02 s03 s12 s13 s23 := by
  obtain ⟨s01, h01, p01, q01⟩ := exists_separating_unit_normal (P.pairwise_disjoint 0 1 (by decide))
  obtain ⟨s02, h02, p02, q02⟩ := exists_separating_unit_normal (P.pairwise_disjoint 0 2 (by decide))
  obtain ⟨s03, h03, p03, q03⟩ := exists_separating_unit_normal (P.pairwise_disjoint 0 3 (by decide))
  obtain ⟨s12, h12, p12, q12⟩ := exists_separating_unit_normal (P.pairwise_disjoint 1 2 (by decide))
  obtain ⟨s13, h13, p13, q13⟩ := exists_separating_unit_normal (P.pairwise_disjoint 1 3 (by decide))
  obtain ⟨s23, h23, p23, q23⟩ := exists_separating_unit_normal (P.pairwise_disjoint 2 3 (by decide))
  exact ⟨s01, s02, s03, s12, s13, s23, h01, h02, h03, h12, h13, h23, p01, q01, p02, q02, p03, q03,
    p12, q12, p13, q13, p23, q23⟩

structure FourLunes (P : FourTrianglePacking n3OptimalCosEdge)
    (s01 s02 s03 s12 s13 s23 : Vec3) : Prop where
  L0ab : LuneTriangle (P.triangles 0) s01 s02
  L0bc : LuneTriangle (P.triangles 0) s02 s03
  L0ac : LuneTriangle (P.triangles 0) s01 s03
  L1ab : LuneTriangle (P.triangles 1) (negVec s01) s12
  L1bc : LuneTriangle (P.triangles 1) s12 s13
  L1ac : LuneTriangle (P.triangles 1) (negVec s01) s13
  L2ab : LuneTriangle (P.triangles 2) (negVec s02) (negVec s12)
  L2bc : LuneTriangle (P.triangles 2) (negVec s12) s23
  L2ac : LuneTriangle (P.triangles 2) (negVec s02) s23
  L3ab : LuneTriangle (P.triangles 3) (negVec s03) (negVec s13)
  L3bc : LuneTriangle (P.triangles 3) (negVec s13) (negVec s23)
  L3ac : LuneTriangle (P.triangles 3) (negVec s03) (negVec s23)
  r12 : ∀ j, s12 j = s02 j - s01 j
  r13 : ∀ j, s13 j = s03 j - s01 j
  r23 : ∀ j, s23 j = s03 j - s02 j
  d12 : dot s01 s02 = 1 / 2
  d13 : dot s01 s03 = 1 / 2
  d23 : dot s02 s03 = 1 / 2

theorem FourSeps.lunes {P : FourTrianglePacking n3OptimalCosEdge}
    {s01 s02 s03 s12 s13 s23 : Vec3} (F : FourSeps P s01 s02 s03 s12 s13 s23) :
    FourLunes P s01 s02 s03 s12 s13 s23 := by
  have nu : ∀ u : Vec3, dot u u = 1 → dot (negVec u) (negVec u) = 1 := fun u h => by
    rw [dot_negVec_self, h]
  have A := triple_facts (P := P.sub3 0 1 2 (by decide) (by decide) (by decide))
    (x := s01) (y := s12) (z := s02)
    ⟨F.h01, F.h12, nu _ F.h02, F.p01, F.q01, F.p12, F.q12, neg_nonneg_of F.q02,
      neg_nonpos_of F.p02⟩
  have B := triple_facts (P := P.sub3 0 1 3 (by decide) (by decide) (by decide))
    (x := s01) (y := s13) (z := s03)
    ⟨F.h01, F.h13, nu _ F.h03, F.p01, F.q01, F.p13, F.q13, neg_nonneg_of F.q03,
      neg_nonpos_of F.p03⟩
  have C := triple_facts (P := P.sub3 0 2 3 (by decide) (by decide) (by decide))
    (x := s02) (y := s23) (z := s03)
    ⟨F.h02, F.h23, nu _ F.h03, F.p02, F.q02, F.p23, F.q23, neg_nonneg_of F.q03,
      neg_nonpos_of F.p03⟩
  have D := triple_facts (P := P.sub3 1 2 3 (by decide) (by decide) (by decide))
    (x := s12) (y := s23) (z := s13)
    ⟨F.h12, F.h23, nu _ F.h13, F.p12, F.q12, F.p23, F.q23, neg_nonneg_of F.q13,
      neg_nonpos_of F.p13⟩
  exact ⟨A.1, C.1, B.1, A.2.1.swap, D.1, B.2.1.swap, A.2.2.1, D.2.1.swap, C.2.1.swap,
    B.2.2.1, D.2.2.1, C.2.2.1, A.2.2.2.1, B.2.2.2.1, C.2.2.2.1, A.2.2.2.2, B.2.2.2.2,
    C.2.2.2.2⟩

/-! ### Reference: the regular tetrahedron packing and its separators -/

def S02 : Vec3 := ![0, sq2 / 2, -sq2 / 2]
def S03 : Vec3 := ![sq2 / 2, sq2 / 2, 0]
def S13 : Vec3 := ![0, sq2 / 2, sq2 / 2]
def S23 : Vec3 := ![sq2 / 2, 0, sq2 / 2]

lemma t40 : n4TetrahedralPacking.triangles 0 = F0_plus := rfl
lemma t41 : n4TetrahedralPacking.triangles 1 = F1_plus := rfl
lemma t42 : n4TetrahedralPacking.triangles 2 = F2_plus := rfl
lemma t43 : n4TetrahedralPacking.triangles 3 = F3_tet := rfl
lemma f30 : F3_tet.v 0 = v_Tet1 := rfl
lemma f31 : F3_tet.v 1 = v_Tet3 := rfl
lemma f32 : F3_tet.v 2 = v_Tet2 := rfl

macro "num_tac4" : tactic => `(tactic| (
  simp only [t40, t41, t42, t43, f30, f31, f32, f00, f01, f02, f10, f11, f12, f20, f21, f22,
    U01, U12, S02, S03, S13, S23, E1, v_Tet0, v_Tet1, v_Tet2, v_Tet3, dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Fin.isValue]
  <;> ring_nf
  <;> (try simp only [sq2_sq, sq3_sq])
  <;> (try ring_nf)
  <;> (try nlinarith [mul_pos sq2_pos sq3_pos, sq2_pos, sq3_pos])))

theorem refFour : FourSeps n4TetrahedralPacking U01 S02 S03 U12 S13 S23 := by
  refine ⟨by num_tac4, by num_tac4, by num_tac4, by num_tac4, by num_tac4, by num_tac4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k <;>
    match k with
    | 0 => num_tac4
    | 1 => num_tac4
    | 2 => num_tac4

lemma cS02 : dot U01 S02 = 1 / 2 ∧ dot E1 S02 = sq3 / 2 ∧ dot v_Tet0 S02 = 0 :=
  ⟨by num_tac4, by num_tac4, by num_tac4⟩
lemma cS03 : dot U01 S03 = 1 / 2 ∧ dot E1 S03 = sq3 / 6 ∧ dot v_Tet0 S03 = sq2 * sq3 / 3 :=
  ⟨by num_tac4, by num_tac4, by num_tac4⟩

lemma Qmap_sub (g₀ g₁ g₂ y z : Vec3) :
    Qmap g₀ g₁ g₂ (fun j => y j - z j) = fun j => Qmap g₀ g₁ g₂ y j - Qmap g₀ g₁ g₂ z j := by
  funext j; unfold Qmap dot; ring

theorem finish4 {Q : Vec3 → Vec3} {κ : ℝ} (hQd : ∀ x y, dot (Q x) (Q y) = dot x y)
    (hκ : κ = 1 ∨ κ = -1) (hdet : ∀ x y z, det3 (Q x) (Q y) (Q z) = κ * det3 x y z)
    {T R : SphericalTriangle} {a b c A B C : Vec3}
    (Lab : LuneTriangle T a b) (Lbc : LuneTriangle T b c) (Lac : LuneTriangle T a c)
    (Rab : LuneTriangle R A B) (Rbc : LuneTriangle R B C) (Rac : LuneTriangle R A C)
    (hA : Q A = a) (hB : Q B = b) (hC : Q C = c) :
    (∀ k, ∃ k', T.v k = Q (R.v k')) ∧ (∀ k, ∃ k', Q (R.v k) = T.v k') := by
  obtain ⟨T', _, hv, hv', heq'⟩ := exists_image Q κ hQd hκ hdet R Rab.heq
  have L1 := lune_transport hQd Rab heq' hv hA hB
  have L2 := lune_transport hQd Rbc heq' hv hB hC
  have L3 := lune_transport hQd Rac heq' hv hA hC
  have X := tri_from_normals_unique Lab Lbc Lac L1 L2 L3
  have Y := tri_from_normals_unique L1 L2 L3 Lab Lbc Lac
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨k', hk⟩ := X k; obtain ⟨k'', hk'⟩ := hv k'; exact ⟨k'', hk.trans hk'⟩
  · obtain ⟨k', hk⟩ := hv' k; obtain ⟨k'', hk'⟩ := Y k'; exact ⟨k'', hk.trans hk'⟩

/-- **N = 4 uniqueness.** Every optimal 4-packing (`cos a = -1/3`, θ = 120°) is the image of the
    regular-tetrahedron packing under an orthogonal map `Q` of ℝ³: for each `i`, triangle `i`
    has exactly the vertex set `Q(face i)`. -/
theorem n4_uniqueness (P : FourTrianglePacking n3OptimalCosEdge) :
    ∃ Q : Vec3 → Vec3, (∀ x y, dot (Q x) (Q y) = dot x y) ∧
      ∀ i k, (∃ k', (P.triangles i).v k = Q ((n4TetrahedralPacking.triangles i).v k')) ∧
        (∃ k', Q ((n4TetrahedralPacking.triangles i).v k) = (P.triangles i).v k') := by
  obtain ⟨s01, s02, s03, s12, s13, s23, F⟩ := exists_four_seps P
  have FL := F.lunes
  have RL := refFour.lunes
  obtain ⟨g₁, hg₁⟩ : ∃ g : Vec3, g = fun j => (2 * s02 j - s01 j) * (sq3 / 3) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : Vec3, g = fun j => (3 * s03 j - s01 j - s02 j) * (sq2 * sq3 / 6) :=
    ⟨_, rfl⟩
  have e1 : ∀ j, g₁ j = (2 * s02 j - s01 j) * (sq3 / 3) := fun j => by rw [hg₁]
  have e2 : ∀ j, g₂ j = (3 * s03 j - s01 j - s02 j) * (sq2 * sq3 / 6) := fun j => by rw [hg₂]
  have d12 := FL.d12
  have d13 := FL.d13
  have d23 := FL.d23
  have h11 : dot g₁ g₁ = 1 := by
    have : dot g₁ g₁ = (sq3 / 3) ^ 2 * (4 * dot s02 s02 - 4 * dot s01 s02 + dot s01 s01) := by
      unfold dot; simp only [e1]; ring
    rw [this, F.h01, F.h02, d12]; linear_combination (1 / 3) * sq3_sq
  have h22 : dot g₂ g₂ = 1 := by
    have : dot g₂ g₂ = (sq2 * sq3 / 6) ^ 2 * (9 * dot s03 s03 + dot s01 s01 + dot s02 s02
        - 6 * dot s01 s03 - 6 * dot s02 s03 + 2 * dot s01 s02) := by
      unfold dot; simp only [e2]; ring
    rw [this, F.h01, F.h02, F.h03, d12, d13, d23]
    linear_combination (sq3 ^ 2 / 6) * sq2_sq + (1 / 3) * sq3_sq
  have h01 : dot s01 g₁ = 0 := by
    have : dot s01 g₁ = (sq3 / 3) * (2 * dot s01 s02 - dot s01 s01) := by
      unfold dot; simp only [e1]; ring
    rw [this, F.h01, d12]; ring
  have h02 : dot s01 g₂ = 0 := by
    have : dot s01 g₂ = (sq2 * sq3 / 6) * (3 * dot s01 s03 - dot s01 s01 - dot s01 s02) := by
      unfold dot; simp only [e2]; ring
    rw [this, F.h01, d12, d13]; ring
  have h12 : dot g₁ g₂ = 0 := by
    have : dot g₁ g₂ = (sq3 / 3) * (sq2 * sq3 / 6) * (6 * dot s02 s03 - 2 * dot s01 s02
        - 2 * dot s02 s02 - 3 * dot s01 s03 + dot s01 s01 + dot s01 s02) := by
      unfold dot; simp only [e1, e2]; ring
    rw [this, F.h01, F.h02, d12, d13, d23]; ring
  have hQd : ∀ x y, dot (Qmap s01 g₁ g₂ x) (Qmap s01 g₁ g₂ y) = dot x y :=
    Qmap_dot s01 g₁ g₂ F.h01 h11 h22 h01 h12 h02
  have hκ : det3 s01 g₁ g₂ = 1 ∨ det3 s01 g₁ g₂ = -1 := by
    have I := det3_mul_det3 s01 g₁ g₂ g₂
    rw [dot_comm g₁ s01, dot_comm g₂ s01, dot_comm g₂ g₁] at I
    rw [F.h01, h11, h22, h01, h02, h12] at I
    have : (det3 s01 g₁ g₂ - 1) * (det3 s01 g₁ g₂ + 1) = 0 := by linear_combination I
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hdet : ∀ x y z, det3 (Qmap s01 g₁ g₂ x) (Qmap s01 g₁ g₂ y) (Qmap s01 g₁ g₂ z) =
      det3 s01 g₁ g₂ * det3 x y z := fun x y z => Qmap_det _ _ _ x y z
  have QU01 : Qmap s01 g₁ g₂ U01 = s01 := by
    rw [Qmap_coeffs _ _ _ _ 1 0 0 cU01.1 cU01.2.1 cU01.2.2]; funext j; ring
  have QS02 : Qmap s01 g₁ g₂ S02 = s02 := by
    rw [Qmap_coeffs _ _ _ _ _ _ _ cS02.1 cS02.2.1 cS02.2.2]; funext j; rw [e1]
    linear_combination ((2 * s02 j - s01 j) / 6) * sq3_sq
  have QS03 : Qmap s01 g₁ g₂ S03 = s03 := by
    rw [Qmap_coeffs _ _ _ _ _ _ _ cS03.1 cS03.2.1 cS03.2.2]; funext j; rw [e1, e2]
    linear_combination ((2 * s02 j - s01 j) / 18 + (3 * s03 j - s01 j - s02 j) / 9) * sq3_sq
      + (sq3 ^ 2 * (3 * s03 j - s01 j - s02 j) / 18) * sq2_sq
  have QU12 : Qmap s01 g₁ g₂ U12 = s12 := by
    have e : U12 = fun j => S02 j - U01 j := funext RL.r12
    rw [e, Qmap_sub, QS02, QU01]; funext j; rw [FL.r12]
  have QS13 : Qmap s01 g₁ g₂ S13 = s13 := by
    have e : S13 = fun j => S03 j - U01 j := funext RL.r13
    rw [e, Qmap_sub, QS03, QU01]; funext j; rw [FL.r13]
  have QS23 : Qmap s01 g₁ g₂ S23 = s23 := by
    have e : S23 = fun j => S03 j - S02 j := funext RL.r23
    rw [e, Qmap_sub, QS03, QS02]; funext j; rw [FL.r23]
  have nQ : ∀ x y, Qmap s01 g₁ g₂ x = y → Qmap s01 g₁ g₂ (negVec x) = negVec y := by
    intro x y h; rw [Qmap_neg, h]
  refine ⟨Qmap s01 g₁ g₂, hQd, fun i k => ?_⟩
  have fin := fun {T R : SphericalTriangle} {a b c A B C : Vec3} => @finish4 _ _ hQd hκ hdet T R a b c A B C
  match i with
  | 0 =>
    have r := fin FL.L0ab FL.L0bc FL.L0ac RL.L0ab RL.L0bc RL.L0ac QU01 QS02 QS03
    exact ⟨r.1 k, r.2 k⟩
  | 1 =>
    have r := fin FL.L1ab FL.L1bc FL.L1ac RL.L1ab RL.L1bc RL.L1ac (nQ _ _ QU01) QU12 QS13
    exact ⟨r.1 k, r.2 k⟩
  | 2 =>
    have r := fin FL.L2ab FL.L2bc FL.L2ac RL.L2ab RL.L2bc RL.L2ac (nQ _ _ QS02) (nQ _ _ QU12)
      QS23
    exact ⟨r.1 k, r.2 k⟩
  | 3 =>
    have r := fin FL.L3ab FL.L3bc FL.L3ac RL.L3ab RL.L3bc RL.L3ac (nQ _ _ QS03) (nQ _ _ QS13)
      (nQ _ _ QS23)
    exact ⟨r.1 k, r.2 k⟩

/-- Every optimal 4-packing is the orthogonal image of the regular tetrahedron, as vertex sets. -/
theorem n4_uniqueness_vertices (P : FourTrianglePacking n3OptimalCosEdge) :
    ∃ Q : Vec3 → Vec3, (∀ x y, dot (Q x) (Q y) = dot x y) ∧
      ∀ i k,
        (∃ k', (P.triangles i).v k = Q (n4FaceVerts i k')) ∧
        (∃ k', Q (n4FaceVerts i k) = (P.triangles i).v k') := by
  obtain ⟨Q, hQ, hV⟩ := n4_uniqueness P
  refine ⟨Q, hQ, fun i k => ?_⟩
  have hv : (n4TetrahedralPacking.triangles i).v = n4FaceVerts i := by
    fin_cases i <;> rfl
  obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hV i k
  exact ⟨⟨k1, by simpa [hv] using hk1⟩, ⟨k2, by simpa [hv] using hk2⟩⟩

end

end SphereTriangles
