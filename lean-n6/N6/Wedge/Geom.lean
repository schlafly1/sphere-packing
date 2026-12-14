/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Wedge geometry: if a vertex of T_i lies strictly inside all three edge half-spaces of T_j,
the open interiors of T_i and T_j meet. The witness is y = v_p + ε (v_{p+1} + v_{p+2}),
normalized, for small ε > 0.
-/
import N6.Packing
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace N6.Wedge

open SphereTriangles Filter Topology

theorem edge_dot (T : SphericalTriangle) (k l : Fin 3) :
    dot (T.edgeNormal k) (T.v l) = if k = l then det3 (T.v 0) (T.v 1) (T.v 2) else 0 := by
  have e : ∀ k, T.edgeNormal k = cross (T.v (k + 1)) (T.v (k + 2)) := by
    intro k; fin_cases k <;> rfl
  rw [e]
  fin_cases k <;> fin_cases l <;>
    simp [dot, cross, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem dot_add' (n a b : Vec3) : dot n (a + b) = dot n a + dot n b := by
  simp only [dot, Pi.add_apply]; ring

theorem dot_smul' (n a : Vec3) (c : ℝ) : dot n (c • a) = c * dot n a := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

theorem inside_edges (T : SphericalTriangle) (p : Fin 3) {ε : ℝ} (hε : 0 < ε) (k : Fin 3) :
    0 < dot (T.edgeNormal k) (T.v p + ε • (T.v (p + 1) + T.v (p + 2))) := by
  have hD := T.pos_oriented
  rw [dot_add', dot_smul', dot_add', edge_dot, edge_dot, edge_dot]
  fin_cases p <;> fin_cases k <;> simp <;> positivity

theorem dot_self_pos {y n : Vec3} (h : 0 < dot n y) : 0 < dot y y := by
  have h0 : 0 ≤ dot y y := by
    simp only [dot]; nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2)]
  rcases h0.lt_or_eq with h' | h'
  · exact h'
  · exfalso
    simp only [dot] at h'
    have e0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    have e1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    have e2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    simp [dot, e0, e1, e2] at h

/-- A vertex of T_i strictly inside T_j forces the open interiors to meet. -/
theorem not_disjoint_of_vertex (Ti Tj : SphericalTriangle) (p : Fin 3)
    (h : ∀ k, 0 < dot (Tj.edgeNormal k) (Ti.v p)) : ¬ DisjointInteriors Ti Tj := by
  intro hd
  set b := Ti.v (p + 1) + Ti.v (p + 2)
  have h1 : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < dot (Tj.edgeNormal k) (Ti.v p + ε • b) := by
    intro k
    have hc : Continuous fun ε : ℝ => dot (Tj.edgeNormal k) (Ti.v p) + ε * dot (Tj.edgeNormal k) b :=
      continuous_const.add (continuous_id.mul continuous_const)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [zero_mul, add_zero] at ht
    filter_upwards [ht.eventually (lt_mem_nhds (h k))] with ε hε
    rw [dot_add', dot_smul']; exact hε
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, ha, hb, hc⟩ := (hpos.and ((h1 0).and ((h1 1).and (h1 2)))).exists
  have hk : ∀ k, 0 < dot (Tj.edgeNormal k) (Ti.v p + ε • b) := by
    intro k; fin_cases k
    · exact ha
    · exact hb
    · exact hc
  have hε' : (0 : ℝ) < ε := hε
  set y := Ti.v p + ε • b
  have hy : 0 < dot y y := dot_self_pos (hk 0)
  set s := 1 / Real.sqrt (dot y y)
  have hs : 0 < s := by positivity
  have hz : s • y ∈ UnitSphere := by
    show dot (s • y) (s • y) = 1
    have hsq : Real.sqrt (dot y y) ^ 2 = dot y y := Real.sq_sqrt hy.le
    have : dot (s • y) (s • y) = s ^ 2 * dot y y := by
      simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, div_pow, one_pow, hsq, one_div, inv_mul_cancel₀ hy.ne']
  have hzi : s • y ∈ Ti.openInterior := ⟨hz, fun k => by
    rw [dot_smul']; exact mul_pos hs (inside_edges Ti p hε' k)⟩
  have hzj : s • y ∈ Tj.openInterior := ⟨hz, fun k => by
    rw [dot_smul']; exact mul_pos hs (hk k)⟩
  exact Set.disjoint_left.mp hd hzi hzj

end N6.Wedge
