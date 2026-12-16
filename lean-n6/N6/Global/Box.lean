/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a2 endpoint step: the real box0 gauge at c_t lies in realfp's float box box0Bits6 (the box of the
campaign theorem n6_campaign_box0). Lower t bound zlo < 2r(θ_t) (Tab.cos_zlo_gt); upper endpoints are
binary64 roundings up of π/2, π/3, 2π/3, π, 2π (checked against Mathlib's 20-digit π bounds).
-/
import N6.Tab.Main
import RealFPGrid.Campaign

namespace N6.Global

open Real SphereTriangles Matrix Interval64 Interval64.KF Interval64.Spec RealFP RealFP.Grid
  RealFP.N6.P6 N6.Tab Interval64Proofs

set_option linter.concreteInstances false

theorem memK {a b : Nat} {qa qb : ℚ} {x : ℝ} (ha : bitsToRat? (toI ⟨a, b⟩).lo.toBits = some qa)
    (hb : bitsToRat? (toI ⟨a, b⟩).hi.toBits = some qb) (h1 : (qa : ℝ) ≤ x) (h2 : x ≤ (qb : ℝ)) :
    x ∈ (toI ⟨a, b⟩).toSet := by
  rw [toSet_eq_Icc ha hb]; exact ⟨h1, h2⟩

def qZ : ℚ := 6195162497906313 / 4503599627370496
def qP2 : ℚ := 7074237752028441 / 4503599627370496
def qP3 : ℚ := 2358079250676147 / 2251799813685248
def q2P3 : ℚ := 2358079250676147 / 1125899906842624
def qP : ℚ := 7074237752028441 / 2251799813685248
def q2P : ℚ := 7074237752028441 / 1125899906842624

theorem e_tlo : bitsToRat? (toI ⟨0x3ff60277ac037689, 0x3ff921fb54442d19⟩).lo.toBits = some qZ := by
  native_decide
theorem e_t1hi : bitsToRat? (toI ⟨0x3ff60277ac037689, 0x3ff921fb54442d19⟩).hi.toBits = some qP2 := by
  native_decide
theorem e_p1lo : bitsToRat? (toI ⟨0, 0x3ff0c152382d7366⟩).lo.toBits = some 0 := by native_decide
theorem e_p1hi : bitsToRat? (toI ⟨0, 0x3ff0c152382d7366⟩).hi.toBits = some qP3 := by native_decide
theorem e_slo : bitsToRat? (toI ⟨0, 0x4000c152382d7366⟩).lo.toBits = some 0 := by native_decide
theorem e_shi : bitsToRat? (toI ⟨0, 0x4000c152382d7366⟩).hi.toBits = some q2P3 := by native_decide
theorem e_tklo : bitsToRat? (toI ⟨0x3ff60277ac037689, 0x400921fb54442d19⟩).lo.toBits = some qZ := by
  native_decide
theorem e_tkhi : bitsToRat? (toI ⟨0x3ff60277ac037689, 0x400921fb54442d19⟩).hi.toBits = some qP := by
  native_decide
theorem e_plo : bitsToRat? (toI ⟨0, 0x401921fb54442d19⟩).lo.toBits = some 0 := by native_decide
theorem e_phi : bitsToRat? (toI ⟨0, 0x401921fb54442d19⟩).hi.toBits = some q2P := by native_decide

theorem t_gt_zlo {x : Fin 5 → ℝ × ℝ × ℝ} (hB : Box0R cT x) (j : Fin 5) : (qZ : ℝ) ≤ (x j).1 := by
  have hc := hB.cap j
  have hg := cos_zlo_gt
  have ht := hB.t_mem j
  by_contra hlt; push Not at hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1 (by have := zlo_le_pi; simpa [CapN.zlo, qZ] using this)
    hlt
  simp only [CapN.zlo, qZ] at hg this
  linarith

theorem box0_kmem {x : Fin 5 → ℝ × ℝ × ℝ} (hB : Box0R cT x) :
    KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) (xs15 x) := by
  have p1 := Real.pi_lt_d20
  have p0 := Real.pi_gt_d20
  have T := t_gt_zlo hB
  have tm := hB.t_mem
  have pm := hB.psi_mem
  have sm := hB.sigma_mem
  have t1 := hB.t1_le
  have q1 := hB.psi1_mem
  have hw : ∀ p ∈ box0Bits6, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64 := by decide
  refine ⟨fun X hX => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hX; exact hw p hp
  simp only [box0Bits6, List.range, List.range.loop, List.flatMap, List.map, List.flatten,
    List.cons_append, List.nil_append, xs15]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
    (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))))))))
  · exact memK e_tlo e_t1hi (T 0) (by simp only [qP2]; push_cast; linarith)
  · exact memK e_p1lo e_p1hi (by simpa using q1.1) (by simp only [qP3]; push_cast; linarith [q1.2])
  · exact memK e_slo e_shi (by simpa using (sm 0).1) (by simp only [q2P3]; push_cast; linarith [(sm 0).2])
  · exact memK e_tklo e_tkhi (T 1) (by simp only [qP]; push_cast; linarith [(tm 1).2])
  · exact memK e_plo e_phi (by simpa using (pm 1).1) (by simp only [q2P]; push_cast; linarith [(pm 1).2])
  · exact memK e_slo e_shi (by simpa using (sm 1).1) (by simp only [q2P3]; push_cast; linarith [(sm 1).2])
  · exact memK e_tklo e_tkhi (T 2) (by simp only [qP]; push_cast; linarith [(tm 2).2])
  · exact memK e_plo e_phi (by simpa using (pm 2).1) (by simp only [q2P]; push_cast; linarith [(pm 2).2])
  · exact memK e_slo e_shi (by simpa using (sm 2).1) (by simp only [q2P3]; push_cast; linarith [(sm 2).2])
  · exact memK e_tklo e_tkhi (T 3) (by simp only [qP]; push_cast; linarith [(tm 3).2])
  · exact memK e_plo e_phi (by simpa using (pm 3).1) (by simp only [q2P]; push_cast; linarith [(pm 3).2])
  · exact memK e_slo e_shi (by simpa using (sm 3).1) (by simp only [q2P3]; push_cast; linarith [(sm 3).2])
  · exact memK e_tklo e_tkhi (T 4) (by simp only [qP]; push_cast; linarith [(tm 4).2])
  · exact memK e_plo e_phi (by simpa using (pm 4).1) (by simp only [q2P]; push_cast; linarith [(pm 4).2])
  · exact memK e_slo e_shi (by simpa using (sm 4).1) (by simp only [q2P3]; push_cast; linarith [(sm 4).2])

end N6.Global
