/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Plane separation lemmas for attainment: a plane through the origin that is weakly positive on one
  triangle (strictly on one vertex) and weakly negative on another separates the open triangles.
-/
module

public import N19Opt.Kz.Tight
public meta import N19Opt.Kz.Tight

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv Finset Sh

lemma cone_t (P : Fin 3 → Vec3) {x : Vec3} (hx : x ∈ coneInt P) :
    0 < dot (cross (P 1) (P 2)) x ∧ 0 < dot (cross (P 2) (P 0)) x ∧ 0 < dot (cross (P 0) (P 1)) x :=
  ⟨hx.2 0, hx.2 1, hx.2 2⟩

/-- Weak plane test, positive side (strict at one vertex). -/
lemma pos_of_coneInt_weak (P : Fin 3 → Vec3) (hdet : 0 < det3 (P 0) (P 1) (P 2)) (n : Vec3)
    (h0 : 0 ≤ dot n (P 0)) (h1 : 0 ≤ dot n (P 1)) (h2 : 0 ≤ dot n (P 2))
    (hs : 0 < dot n (P 0) ∨ 0 < dot n (P 1) ∨ 0 < dot n (P 2)) {x : Vec3} (hx : x ∈ coneInt P) :
    0 < dot n x := by
  have hid := cramer3_identity (P 0) (P 1) (P 2) n x
  obtain ⟨t0, t1, t2⟩ := cone_t P hx
  have a0 := mul_nonneg t0.le h0; have a1 := mul_nonneg t1.le h1; have a2 := mul_nonneg t2.le h2
  have : 0 < det3 (P 0) (P 1) (P 2) * dot n x := by
    rw [hid]
    rcases hs with h | h | h
    · have := mul_pos t0 h; linarith
    · have := mul_pos t1 h; linarith
    · have := mul_pos t2 h; linarith
  exact pos_of_mul_pos_right this hdet.le

/-- Weak plane test, negative side. -/
lemma nonpos_of_coneInt (P : Fin 3 → Vec3) (hdet : 0 < det3 (P 0) (P 1) (P 2)) (n : Vec3)
    (h0 : dot n (P 0) ≤ 0) (h1 : dot n (P 1) ≤ 0) (h2 : dot n (P 2) ≤ 0) {x : Vec3}
    (hx : x ∈ coneInt P) : dot n x ≤ 0 := by
  have hid := cramer3_identity (P 0) (P 1) (P 2) n x
  obtain ⟨t0, t1, t2⟩ := cone_t P hx
  have a0 := mul_nonpos_of_nonneg_of_nonpos t0.le h0
  have a1 := mul_nonpos_of_nonneg_of_nonpos t1.le h1
  have a2 := mul_nonpos_of_nonneg_of_nonpos t2.le h2
  have : det3 (P 0) (P 1) (P 2) * dot n x ≤ 0 := by rw [hid]; linarith
  by_contra h; push Not at h; have := mul_pos hdet h; linarith

/-- **Plane separation.** -/
lemma disjoint_of_plane (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2))
    (hQ : 0 < det3 (Q 0) (Q 1) (Q 2)) (n : Vec3)
    (h0 : 0 ≤ dot n (P 0)) (h1 : 0 ≤ dot n (P 1)) (h2 : 0 ≤ dot n (P 2))
    (hs : 0 < dot n (P 0) ∨ 0 < dot n (P 1) ∨ 0 < dot n (P 2))
    (g0 : dot n (Q 0) ≤ 0) (g1 : dot n (Q 1) ≤ 0) (g2 : dot n (Q 2) ≤ 0) :
    Disjoint (coneInt P) (coneInt Q) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have := pos_of_coneInt_weak P hP n h0 h1 h2 hs hx
  have := nonpos_of_coneInt Q hQ n g0 g1 g2 hy
  linarith

lemma dot_cross_left (x y : Vec3) : dot (cross x y) x = 0 := by
  simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

lemma dot_cross_right (x y : Vec3) : dot (cross x y) y = 0 := by
  simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

lemma det_cyc1 (a b c : Vec3) : dot (cross b c) a = det3 a b c := by
  simp only [det3, dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

lemma det_cyc2 (a b c : Vec3) : dot (cross c a) b = det3 a b c := by
  simp only [det3, dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

/-- Edge planes of a positively oriented triangle (edge 0: `P 1 × P 2`, edge 1: `P 2 × P 0`,
edge 2: `P 0 × P 1`). -/
lemma disjoint_edge0 (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) (hQ : 0 < det3 (Q 0) (Q 1) (Q 2))
    (g0 : dot (cross (P 1) (P 2)) (Q 0) ≤ 0) (g1 : dot (cross (P 1) (P 2)) (Q 1) ≤ 0)
    (g2 : dot (cross (P 1) (P 2)) (Q 2) ≤ 0) : Disjoint (coneInt P) (coneInt Q) := by
  have e := det_cyc1 (P 0) (P 1) (P 2)
  exact disjoint_of_plane P Q hP hQ _ (by linarith) (dot_cross_left _ _).ge (dot_cross_right _ _).ge
    (Or.inl (by linarith)) g0 g1 g2

lemma disjoint_edge1 (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) (hQ : 0 < det3 (Q 0) (Q 1) (Q 2))
    (g0 : dot (cross (P 2) (P 0)) (Q 0) ≤ 0) (g1 : dot (cross (P 2) (P 0)) (Q 1) ≤ 0)
    (g2 : dot (cross (P 2) (P 0)) (Q 2) ≤ 0) : Disjoint (coneInt P) (coneInt Q) := by
  have e := det_cyc2 (P 0) (P 1) (P 2)
  exact disjoint_of_plane P Q hP hQ _ (dot_cross_right _ _).ge (by linarith) (dot_cross_left _ _).ge
    (Or.inr (Or.inl (by linarith))) g0 g1 g2

lemma disjoint_edge2 (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) (hQ : 0 < det3 (Q 0) (Q 1) (Q 2))
    (g0 : dot (cross (P 0) (P 1)) (Q 0) ≤ 0) (g1 : dot (cross (P 0) (P 1)) (Q 1) ≤ 0)
    (g2 : dot (cross (P 0) (P 1)) (Q 2) ≤ 0) : Disjoint (coneInt P) (coneInt Q) := by
  exact disjoint_of_plane P Q hP hQ _ (dot_cross_left _ _).ge (dot_cross_right _ _).ge hP.le
    (Or.inr (Or.inr hP)) g0 g1 g2

/-- **Circle transfer.** Two planes through the origin containing two independent directions `p`, `q`
coincide up to scale: whatever lies on the second (nonzero normal) lies on the first. -/
lemma circ_transfer (n1 n2 p q v : Vec3) (hpq : cross p q ≠ 0) (hn2 : n2 ≠ 0)
    (h1p : dot n1 p = 0) (h1q : dot n1 q = 0) (h2p : dot n2 p = 0) (h2q : dot n2 q = 0)
    (h2v : dot n2 v = 0) : dot n1 v = 0 := by
  set c := cross p q with hc
  have id : ∀ n x : Vec3, dot c c * dot n x - dot c n * dot c x =
      dot n p * dot (cross q c) x - dot n q * dot (cross p c) x := by
    intro n x; rw [hc]
    simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring
  have hcc := dot_self_pos c hpq
  have hnn := dot_self_pos n2 hn2
  have e2 := id n2 n2; rw [h2p, h2q] at e2
  have hcn2 : dot c n2 ≠ 0 := by
    intro h; rw [h] at e2
    have : dot c c * dot n2 n2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> linarith
  have e3 := id n2 v; rw [h2p, h2q, h2v] at e3
  have hcv : dot c v = 0 := by
    have : dot c n2 * dot c v = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hcn2
  have e4 := id n1 v; rw [h1p, h1q, hcv] at e4
  have : dot c c * dot n1 v = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hcc.ne'

end Kz
end N19Opt
end SphereTriangles
