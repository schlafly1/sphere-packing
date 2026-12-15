/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a4 (iii), geometry of the witness atoms. A point strictly inside all six edge half-spaces of two
triangles makes their open interiors meet (not_disjoint_of_point). Two edges that cross
transversally (the arc test of gen_pair_atoms.py: s1 < 0, s2 < 0, h > 0) give such a point
(not_disjoint_of_cross): x = c (NA × NB) with c = NB·(p1 − p2) lies on both open edges, and
x + ε d with d = (|NB|² − g) NA + (|NA|² − g) NB, g = NA·NB, is inside both triangles.
-/
import N6.Wedge.Geom

namespace N6.Tab

open SphereTriangles Filter Topology N6.Wedge

theorem dot_smul_left (n a : Vec3) (c : ℝ) : dot (c • n) a = c * dot n a := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

theorem dot_sub' (n a b : Vec3) : dot n (a - b) = dot n a - dot n b := by
  simp only [dot, Pi.sub_apply]; ring

/-- Open interiors meet if some vector is strictly inside all six edge half-spaces. -/
theorem not_disjoint_of_point (T S : SphericalTriangle) (y : Vec3)
    (hT : ∀ k, 0 < dot (T.edgeNormal k) y) (hS : ∀ k, 0 < dot (S.edgeNormal k) y) :
    ¬ DisjointInteriors T S := by
  intro hd
  have hy : 0 < dot y y := dot_self_pos (hT 0)
  set s := 1 / Real.sqrt (dot y y)
  have hs : 0 < s := by positivity
  have hz : s • y ∈ UnitSphere := by
    show dot (s • y) (s • y) = 1
    have hsq : Real.sqrt (dot y y) ^ 2 = dot y y := Real.sq_sqrt hy.le
    have : dot (s • y) (s • y) = s ^ 2 * dot y y := by
      simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, div_pow, one_pow, hsq, one_div, inv_mul_cancel₀ hy.ne']
  have h1 : s • y ∈ T.openInterior := ⟨hz, fun k => by rw [dot_smul']; exact mul_pos hs (hT k)⟩
  have h2 : s • y ∈ S.openInterior := ⟨hz, fun k => by rw [dot_smul']; exact mul_pos hs (hS k)⟩
  exact Set.disjoint_left.mp hd h1 h2

theorem eventually_pos {a b : ℝ} (ha : 0 ≤ a) (h : 0 < a ∨ 0 < b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * b := by
  rcases h with h | h
  · have hc : Continuous fun ε : ℝ => a + ε * b := continuous_const.add (continuous_id.mul continuous_const)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [zero_mul, add_zero] at ht
    exact ht.eventually (lt_mem_nhds h)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have := mul_pos hε h; linarith

theorem key_id (p1 p2 q1 q2 : Vec3) :
    (dot (cross q1 q2) p1) • p2 - (dot (cross q1 q2) p2) • p1 =
      (dot (cross p1 p2) q2) • q1 - (dot (cross p1 p2) q1) • q2 := by
  ext t; fin_cases t <;> simp [dot, cross] <;> ring

theorem cross_id (p1 p2 n : Vec3) :
    (dot n p1) • p2 - (dot n p2) • p1 = cross (cross p1 p2) n := by
  ext t; fin_cases t <;> simp [dot, cross] <;> ring

theorem lagrange (u v : Vec3) :
    dot u u * dot v v - dot u v ^ 2 = dot (cross u v) (cross u v) := by
  simp [dot, cross]; ring

theorem dot_cross_left (u v : Vec3) : dot u (cross u v) = 0 := by
  simp [dot, cross]; ring

theorem dot_cross_right (u v : Vec3) : dot v (cross u v) = 0 := by
  simp [dot, cross]; ring

theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ k, P k := by
  intro k; fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem add1_ne_add2 (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide

theorem edgeNormal_add2 (T : SphericalTriangle) (i : Fin 3) :
    T.edgeNormal (i + 2) = cross (T.v i) (T.v (i + 1)) := by
  fin_cases i <;> rfl

theorem edgeNormal_eq (T : SphericalTriangle) (k : Fin 3) :
    T.edgeNormal k = cross (T.v (k + 1)) (T.v (k + 2)) := by
  fin_cases k <;> rfl

/-- **Transversal crossing**: edge (p1, p2) = (v_i, v_{i+1}) of T with normal NA, edge
(q1, q2) = (w_j, w_{j+1}) of S with normal NB, NA·q1 and NA·q2 of opposite signs, NB·p1 and
NB·p2 of opposite signs, and (NB·p1 − NB·p2)(NA·q2 − NA·q1) > 0. -/
theorem not_disjoint_of_cross (T S : SphericalTriangle) (i j : Fin 3)
    (h1 : dot (T.edgeNormal (i + 2)) (S.v j) * dot (T.edgeNormal (i + 2)) (S.v (j + 1)) < 0)
    (h2 : dot (S.edgeNormal (j + 2)) (T.v i) * dot (S.edgeNormal (j + 2)) (T.v (i + 1)) < 0)
    (h3 : 0 < (dot (S.edgeNormal (j + 2)) (T.v i) - dot (S.edgeNormal (j + 2)) (T.v (i + 1))) *
      (dot (T.edgeNormal (i + 2)) (S.v (j + 1)) - dot (T.edgeNormal (i + 2)) (S.v j))) :
    ¬ DisjointInteriors T S := by
  set NA := T.edgeNormal (i + 2) with hNA
  set NB := S.edgeNormal (j + 2) with hNB
  set p1 := T.v i; set p2 := T.v (i + 1); set q1 := S.v j; set q2 := S.v (j + 1)
  have hNA' : NA = cross p1 p2 := edgeNormal_add2 T i
  have hNB' : NB = cross q1 q2 := edgeNormal_add2 S j
  set c := dot NB p1 - dot NB p2
  set u := dot NA q1; set v := dot NA q2
  set w := cross NA NB
  set x := c • w
  have hxA : x = c • ((dot NB p1) • p2 - (dot NB p2) • p1) := by rw [cross_id, ← hNA']
  have hxB : x = c • ((dot NA q2) • q1 - (dot NA q1) • q2) := by
    rw [hxA, hNB', hNA', key_id]
  have DT := T.pos_oriented
  have DS := S.pos_oriented
  -- A side
  have hA : ∀ k, 0 ≤ dot (T.edgeNormal k) x ∧
      (0 < dot (T.edgeNormal k) x ∨ k = i + 2) := by
    intro k
    rw [hxA, dot_smul', dot_sub', dot_smul', dot_smul', edge_dot, edge_dot]
    have e1 : 0 < c * -dot NB p2 := by
      have : c * -dot NB p2 = dot NB p2 ^ 2 - dot NB p1 * dot NB p2 := by simp only [c]; ring
      nlinarith [sq_nonneg (dot NB p2)]
    have e2 : 0 < c * dot NB p1 := by
      have : c * dot NB p1 = dot NB p1 ^ 2 - dot NB p1 * dot NB p2 := by simp only [c]; ring
      nlinarith [sq_nonneg (dot NB p1)]
    fin_cases i <;> fin_cases k <;> simp <;> constructor <;> nlinarith
  -- B side
  have h3' : 0 < c * (v - u) := h3
  have hcv : 0 < c * v := by
    rcases lt_trichotomy v 0 with hv | hv | hv
    · have hu : 0 < u := by nlinarith
      nlinarith
    · simp [hv] at h1
    · have hu : u < 0 := by nlinarith
      nlinarith
  have hcu : 0 < c * -u := by
    rcases lt_trichotomy u 0 with hu | hu | hu
    · have hv : 0 < v := by nlinarith
      nlinarith
    · simp [hu] at h1
    · have hv : v < 0 := by nlinarith
      nlinarith
  have hB : ∀ k, 0 ≤ dot (S.edgeNormal k) x ∧
      (0 < dot (S.edgeNormal k) x ∨ k = j + 2) := by
    intro k
    rw [hxB, dot_smul', dot_sub', dot_smul', dot_smul', edge_dot, edge_dot]
    fin_cases j <;> fin_cases k <;> simp <;> constructor <;> nlinarith
  -- the perturbation
  set g := dot NA NB
  set d := (dot NB NB - g) • NA + (dot NA NA - g) • NB
  have hw : 0 < dot w w := by
    have := (hA (i + 1)).2
    have hk : (i + 1 : Fin 3) ≠ i + 2 := add1_ne_add2 i
    have hp : 0 < dot (T.edgeNormal (i + 1)) x := this.resolve_right hk
    have : 0 < dot (c • T.edgeNormal (i + 1)) w := by rw [dot_smul_left]; rwa [dot_smul'] at hp
    exact dot_self_pos this
  have hdet : 0 < dot NA NA * dot NB NB - g ^ 2 := by rw [lagrange]; exact hw
  have hdA : dot NA d = dot NA NA * dot NB NB - g ^ 2 := by
    simp only [d, dot_add', dot_smul']; simp only [g, dot] ; ring
  have hdB : dot NB d = dot NA NA * dot NB NB - g ^ 2 := by
    simp only [d, dot_add', dot_smul']; simp only [g, dot]; ring
  have hev : ∀ (n : Vec3), 0 ≤ dot n x → (0 < dot n x ∨ 0 < dot n d) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < dot n (x + ε • d) := by
    intro n h0 h; simpa [dot_add', dot_smul'] using eventually_pos h0 h
  have evT : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < dot (T.edgeNormal k) (x + ε • d) := by
    intro k
    refine hev _ (hA k).1 ((hA k).2.imp id ?_)
    intro hk; rw [hk]; show 0 < dot NA d; rw [hdA]; exact hdet
  have evS : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < dot (S.edgeNormal k) (x + ε • d) := by
    intro k
    refine hev _ (hB k).1 ((hB k).2.imp id ?_)
    intro hk; rw [hk]; show 0 < dot NB d; rw [hdB]; exact hdet
  obtain ⟨ε, a0, a1, a2, b0, b1, b2⟩ := ((evT 0).and ((evT 1).and ((evT 2).and
    ((evS 0).and ((evS 1).and (evS 2)))))).exists
  clear_value x d
  exact not_disjoint_of_point T S (x + ε • d) (fin3_forall a0 a1 a2) (fin3_forall b0 b1 b2)

end N6.Tab
