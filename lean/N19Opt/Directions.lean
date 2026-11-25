/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The overlap lemmas of `N19Opt.Overlap`, transferred from `SphericalTriangle` to positively
  oriented direction triples `P : Fin 3 → Vec3` and their open triangles `coneInt P`.
-/
module

public import N19Opt.Statement
public meta import N19Opt.Statement

@[expose] public section

namespace SphereTriangles
namespace N19Opt

open SphericalTriangle

noncomputable section

/-- Inward normal of edge `e` of a direction triple. -/
def nrmD (P : Fin 3 → Vec3) (e : Fin 3) : Vec3 := cross (P (e + 1)) (P (e + 2))

lemma dir_ne (P : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) (k : Fin 3) :
    0 < dot (P k) (P k) := by
  by_contra hle
  push Not at hle
  have h0 : P k 0 = 0 ∧ P k 1 = 0 ∧ P k 2 = 0 := by
    simp only [dot] at hle
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (P k 0), sq_nonneg (P k 1), sq_nonneg (P k 2)]
  have hz : P k = 0 := by
    funext m; fin_cases m
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals simp [hz, det3, dot, cross] at hP

/-- Length of a direction. -/
def len (x : Vec3) : ℝ := Real.sqrt (dot x x)

lemma len_pos (P : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) (k : Fin 3) : 0 < len (P k) :=
  Real.sqrt_pos.2 (dir_ne P hP k)

/-- The spherical triangle with vertex directions `P`. -/
def triOf (P : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) : SphericalTriangle where
  v k := fun m => (len (P k))⁻¹ * P k m
  unit_vertices k := by
    have h := dir_ne P hP k
    have hl : len (P k) * len (P k) = dot (P k) (P k) := Real.mul_self_sqrt h.le
    have hl0 : len (P k) ≠ 0 := (len_pos P hP k).ne'
    have e : dot (fun m => (len (P k))⁻¹ * P k m) (fun m => (len (P k))⁻¹ * P k m) =
        dot (P k) (P k) / (len (P k) * len (P k)) := by
      simp only [dot]; field_simp
    rw [e, hl]; exact div_self h.ne'
  pos_oriented := by
    have e : det3 (fun m => (len (P 0))⁻¹ * P 0 m) (fun m => (len (P 1))⁻¹ * P 1 m)
        (fun m => (len (P 2))⁻¹ * P 2 m) =
        ((len (P 0))⁻¹ * (len (P 1))⁻¹ * (len (P 2))⁻¹) * det3 (P 0) (P 1) (P 2) := by
      simp [det3, dot, cross]; ring
    show det3 (fun m => (len (P 0))⁻¹ * P 0 m) (fun m => (len (P 1))⁻¹ * P 1 m)
        (fun m => (len (P 2))⁻¹ * P 2 m) > 0
    rw [e]
    have := len_pos P hP 0; have := len_pos P hP 1; have := len_pos P hP 2
    positivity

lemma triOf_openInterior (P : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) :
    (triOf P hP).openInterior = coneInt P :=
  openInterior_eq_coneInt _ P fun k => ⟨_, inv_pos.2 (len_pos P hP k), rfl⟩

lemma triOf_disjoint (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2))
    (hQ : 0 < det3 (Q 0) (Q 1) (Q 2)) (hd : Disjoint (coneInt P) (coneInt Q)) :
    DisjointInteriors (triOf P hP) (triOf Q hQ) := by
  rw [DisjointInteriors, triOf_openInterior, triOf_openInterior]; exact hd

lemma triOf_v (P : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) (k : Fin 3) :
    (triOf P hP).v k = fun m => (len (P k))⁻¹ * P k m := rfl

lemma dot_smul_left' (n x : Vec3) (t : ℝ) : dot n (fun m => t * x m) = t * dot n x := by
  simp only [dot]; ring

lemma det3_smul (x y z : Vec3) (a b c : ℝ) :
    det3 (fun m => a * x m) (fun m => b * y m) (fun m => c * z m) = (a * b * c) * det3 x y z := by
  simp [det3, dot, cross]; ring

lemma edgeNormal_triOf (P : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2)) (e : Fin 3) (x : Vec3) :
    dot ((triOf P hP).edgeNormal e) x =
      ((len (P (e + 1)))⁻¹ * (len (P (e + 2)))⁻¹) * dot (nrmD P e) x := by
  rw [edgeNormal_eq, triOf_v, triOf_v, nrmD]
  simp [dot, cross]; ring

/-- Vertex-on-edge necessity for direction triples. -/
theorem ve_of_disjoint (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2))
    (hQ : 0 < det3 (Q 0) (Q 1) (Q 2)) (hd : Disjoint (coneInt P) (coneInt Q)) (a e : Fin 3)
    (hother : ∀ j, j ≠ e → 0 < dot (nrmD Q j) (P a)) : dot (nrmD Q e) (P a) ≤ 0 := by
  have hl : ∀ (R : Fin 3 → Vec3) (hR : 0 < det3 (R 0) (R 1) (R 2)) (k : Fin 3),
      0 < (len (R k))⁻¹ := fun R hR k => inv_pos.2 (len_pos R hR k)
  have key := vertex_outside_of_disjoint (triOf P hP) (triOf Q hQ) a e (fun j hj => by
      rw [edgeNormal_triOf, triOf_v, dot_smul_left']
      have := hother j hj
      have := hl Q hQ (j + 1); have := hl Q hQ (j + 2); have := hl P hP a
      positivity) (triOf_disjoint P Q hP hQ hd)
  rw [edgeNormal_triOf, triOf_v, dot_smul_left'] at key
  have h1 := hl Q hQ (e + 1); have h2 := hl Q hQ (e + 2); have h3 := hl P hP a
  by_contra hpos
  push Not at hpos
  have : 0 < (len (Q (e + 1)))⁻¹ * (len (Q (e + 2)))⁻¹ * ((len (P a))⁻¹ * dot (nrmD Q e) (P a)) := by
    positivity
  linarith

/-- Strict edge crossing for direction triples. -/
theorem cross_false (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2))
    (hQ : 0 < det3 (Q 0) (Q 1) (Q 2)) (hd : Disjoint (coneInt P) (coneInt Q)) (k l : Fin 3) (h : Vec3)
    (hp : dot (nrmD P k) (Q (l + 1)) * dot (nrmD P k) (Q (l + 2)) < 0)
    (hq : dot (nrmD Q l) (P (k + 1)) * dot (nrmD Q l) (P (k + 2)) < 0)
    (hA₀ : 0 < dot h (P (k + 1))) (hA₁ : 0 < dot h (P (k + 2)))
    (hB₀ : 0 < dot h (Q (l + 1))) (hB₁ : 0 < dot h (Q (l + 2))) : False := by
  have hl : ∀ (R : Fin 3 → Vec3) (hR : 0 < det3 (R 0) (R 1) (R 2)) (k : Fin 3),
      0 < (len (R k))⁻¹ := fun R hR k => inv_pos.2 (len_pos R hR k)
  have tr : ∀ (R S : Fin 3 → Vec3) (hR : 0 < det3 (R 0) (R 1) (R 2)) (hS : 0 < det3 (S 0) (S 1) (S 2))
      (a b : Fin 3) (c : Fin 3),
      det3 ((triOf R hR).v a) ((triOf R hR).v b) ((triOf S hS).v c) =
        ((len (R a))⁻¹ * (len (R b))⁻¹ * (len (S c))⁻¹) * det3 (R a) (R b) (S c) := by
    intro R S hR hS a b c; rw [triOf_v, triOf_v, triOf_v, det3_smul]
  have hdt : ∀ (R : Fin 3 → Vec3) (hR : 0 < det3 (R 0) (R 1) (R 2)) (c : Fin 3),
      dot h ((triOf R hR).v c) = (len (R c))⁻¹ * dot h (R c) := by
    intro R hR c; rw [triOf_v, dot_smul_left']
  refine not_disjoint_of_crossing (triOf P hP) (triOf Q hQ) k l h ?_ ?_ ?_ ?_ ?_ ?_
    (triOf_disjoint P Q hP hQ hd)
  · rw [tr, tr]
    have e : ∀ c, det3 (P (k + 1)) (P (k + 2)) (Q c) = dot (nrmD P k) (Q c) := fun c => rfl
    rw [e, e]
    have := hl P hP (k + 1); have := hl P hP (k + 2); have := hl Q hQ (l + 1); have := hl Q hQ (l + 2)
    have hpos : 0 < ((len (P (k + 1)))⁻¹ * (len (P (k + 2)))⁻¹ * (len (Q (l + 1)))⁻¹) *
      ((len (P (k + 1)))⁻¹ * (len (P (k + 2)))⁻¹ * (len (Q (l + 2)))⁻¹) := by positivity
    nlinarith
  · rw [tr, tr]
    have e : ∀ c, det3 (Q (l + 1)) (Q (l + 2)) (P c) = dot (nrmD Q l) (P c) := fun c => rfl
    rw [e, e]
    have := hl Q hQ (l + 1); have := hl Q hQ (l + 2); have := hl P hP (k + 1); have := hl P hP (k + 2)
    have hpos : 0 < ((len (Q (l + 1)))⁻¹ * (len (Q (l + 2)))⁻¹ * (len (P (k + 1)))⁻¹) *
      ((len (Q (l + 1)))⁻¹ * (len (Q (l + 2)))⁻¹ * (len (P (k + 2)))⁻¹) := by positivity
    nlinarith
  · rw [hdt]; have := hl P hP (k + 1); positivity
  · rw [hdt]; have := hl P hP (k + 2); positivity
  · rw [hdt]; have := hl Q hQ (l + 1); positivity
  · rw [hdt]; have := hl Q hQ (l + 2); positivity

/-- L1 for direction triples. -/
theorem closed_false (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2))
    (hQ : 0 < det3 (Q 0) (Q 1) (Q 2)) (hd : Disjoint (coneInt P) (coneInt Q)) (x : Vec3)
    (h₁ : ∀ j, 0 ≤ dot (nrmD P j) x) (h₂ : ∀ j, 0 < dot (nrmD Q j) x) : False := by
  refine not_disjoint_of_closed_point (triOf P hP) (triOf Q hQ) x (fun j => ?_) (fun j => ?_)
    (triOf_disjoint P Q hP hQ hd)
  · rw [edgeNormal_triOf]
    have := inv_pos.2 (len_pos P hP (j + 1)); have := inv_pos.2 (len_pos P hP (j + 2))
    have := h₁ j
    positivity
  · rw [edgeNormal_triOf]
    have := inv_pos.2 (len_pos Q hQ (j + 1)); have := inv_pos.2 (len_pos Q hQ (j + 2))
    have := h₂ j
    positivity

/-- Normals of a direction triple against a combination of the endpoints of edge `k`. -/
lemma nrmD_edge (P : Fin 3 → Vec3) (k : Fin 3) (a b : ℝ) :
    dot (nrmD P k) (lin a (P (k + 1)) b (P (k + 2))) = 0 ∧
    dot (nrmD P (k + 1)) (lin a (P (k + 1)) b (P (k + 2))) = a * det3 (P 0) (P 1) (P 2) ∧
    dot (nrmD P (k + 2)) (lin a (P (k + 1)) b (P (k + 2))) = b * det3 (P 0) (P 1) (P 2) := by
  fin_cases k <;> refine ⟨?_, ?_, ?_⟩ <;> simp [nrmD, lin, dot, det3, cross] <;> ring

/-- Nearly shared edge for direction triples: alternative α or β. -/
theorem shared_of_disjoint (P Q : Fin 3 → Vec3) (hP : 0 < det3 (P 0) (P 1) (P 2))
    (hQ : 0 < det3 (Q 0) (Q 1) (Q 2)) (hd : Disjoint (coneInt P) (coneInt Q)) (k l : Fin 3) (h : Vec3)
    (hMA : ∀ j, j ≠ l → 0 < dot (nrmD Q j) (lin 1 (P (k + 1)) 1 (P (k + 2))))
    (hMB : ∀ j, j ≠ k → 0 < dot (nrmD P j) (lin 1 (Q (l + 1)) 1 (Q (l + 2))))
    (hA₀ : 0 < dot h (P (k + 1))) (hA₁ : 0 < dot h (P (k + 2)))
    (hB₀ : 0 < dot h (Q (l + 1))) (hB₁ : 0 < dot h (Q (l + 2))) :
    (dot (nrmD Q l) (P (k + 1)) ≤ 0 ∧ dot (nrmD Q l) (P (k + 2)) ≤ 0) ∨
    (dot (nrmD P k) (Q (l + 1)) ≤ 0 ∧ dot (nrmD P k) (Q (l + 2)) ≤ 0) := by
  by_contra hne
  push Not at hne
  obtain ⟨hα, hβ⟩ := hne
  set q₀ := dot (nrmD Q l) (P (k + 1))
  set q₁ := dot (nrmD Q l) (P (k + 2))
  set p₀ := dot (nrmD P k) (Q (l + 1))
  set p₁ := dot (nrmD P k) (Q (l + 2))
  have closedA : ∀ j, 0 ≤ dot (nrmD P j) (lin 1 (P (k + 1)) 1 (P (k + 2))) := by
    obtain ⟨e, f, g⟩ := nrmD_edge P k 1 1
    intro j; rcases fin3_cases k j with rfl | rfl | rfl
    · rw [e]
    · rw [f]; linarith
    · rw [g]; linarith
  have closedB : ∀ j, 0 ≤ dot (nrmD Q j) (lin 1 (Q (l + 1)) 1 (Q (l + 2))) := by
    obtain ⟨e, f, g⟩ := nrmD_edge Q l 1 1
    intro j; rcases fin3_cases l j with rfl | rfl | rfl
    · rw [e]
    · rw [f]; linarith
    · rw [g]; linarith
  have hqmix : q₀ * q₁ < 0 := by
    by_contra hqn
    push Not at hqn
    have hq0 : 0 ≤ q₀ := by
      by_contra h0; push Not at h0
      rcases le_or_gt q₁ 0 with h1 | h1
      · exact absurd (hα (le_of_lt h0)) (not_lt.2 h1)
      · nlinarith
    have hq1 : 0 ≤ q₁ := by
      by_contra h1; push Not at h1
      rcases le_or_gt q₀ 0 with h0 | h0
      · exact absurd (hα h0) (not_lt.2 (le_of_lt h1))
      · nlinarith
    have hsum : 0 < q₀ + q₁ := by
      rcases le_or_gt q₀ 0 with h0 | h0
      · have := hα h0; linarith
      · linarith
    refine closed_false P Q hP hQ hd _ closedA fun j => ?_
    by_cases hj : j = l
    · subst hj; rw [dot_lin]; linarith
    · exact hMA j hj
  have hpmix : p₀ * p₁ < 0 := by
    by_contra hpn
    push Not at hpn
    have hp0 : 0 ≤ p₀ := by
      by_contra h0; push Not at h0
      rcases le_or_gt p₁ 0 with h1 | h1
      · exact absurd (hβ (le_of_lt h0)) (not_lt.2 h1)
      · nlinarith
    have hp1 : 0 ≤ p₁ := by
      by_contra h1; push Not at h1
      rcases le_or_gt p₀ 0 with h0 | h0
      · exact absurd (hβ h0) (not_lt.2 (le_of_lt h1))
      · nlinarith
    have hsum : 0 < p₀ + p₁ := by
      rcases le_or_gt p₀ 0 with h0 | h0
      · have := hβ h0; linarith
      · linarith
    refine closed_false Q P hQ hP hd.symm _ closedB fun j => ?_
    by_cases hj : j = k
    · subst hj; rw [dot_lin]; linarith
    · exact hMB j hj
  exact cross_false P Q hP hQ hd k l h hpmix hqmix hA₀ hA₁ hB₀ hB₁

end

end N19Opt
end SphereTriangles
