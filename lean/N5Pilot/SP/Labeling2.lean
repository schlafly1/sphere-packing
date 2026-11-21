/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.SP.Labeling
/-! Item 2, with the far search's root-box domain: colatitudes in [0, π], azimuths ψ₂, ψ₃, ψ₄ in [0, 2π), and ψ₁
prescribed (the D₃ reduction ψ₁ ∈ [0, π/3] is done on the packing, in `AC/Bridge7.lean`). -/
namespace SphereTriangles.Far
open Real

/-- the far search's root-box domain, except the ψ₁ range and the colatitude bounds that the search derives from
the packing (t ≥ 2r, t₁ ≤ π/2, t₂, t₃ ≤ π − r) -/
def FarDom (x : Fin 8 → ℝ) : Prop :=
  (0 ≤ x 0 ∧ x 0 ≤ π) ∧ (0 ≤ x 2 ∧ x 2 ≤ π) ∧ (0 ≤ x 4 ∧ x 4 ≤ π) ∧ (0 ≤ x 6 ∧ x 6 ≤ π) ∧
    (0 ≤ x 3 ∧ x 3 < 2 * π) ∧ (0 ≤ x 5 ∧ x 5 < 2 * π) ∧ (0 ≤ x 7 ∧ x 7 < 2 * π)

lemma cen_periodic (t ψ : ℝ) (n : ℤ) : cen t (ψ - n * (2 * π)) = cen t ψ := by
  simp only [cen, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

/-- reduce an azimuth into [0, 2π) -/
lemma azimuth_reduce (ψ : ℝ) : ∃ n : ℤ, 0 ≤ ψ - n * (2 * π) ∧ ψ - n * (2 * π) < 2 * π := by
  have hp : 0 < 2 * π := by linarith [Real.pi_pos]
  refine ⟨⌊ψ / (2 * π)⌋, ?_, ?_⟩
  · have := Int.floor_le (ψ / (2 * π)); rw [le_div_iff₀ hp] at this; linarith
  · have := Int.lt_floor_add_one (ψ / (2 * π)); rw [div_lt_iff₀ hp] at this; linarith

lemma cen_exists2 (w : Vec3) (hw : dot w w = 1) : ∃ t ψ, 0 ≤ t ∧ t ≤ π ∧ 0 ≤ ψ ∧ ψ < 2 * π ∧ w = cen t ψ := by
  obtain ⟨t, ψ, a, b, e⟩ := cen_exists w hw
  obtain ⟨n, h1, h2⟩ := azimuth_reduce ψ
  exact ⟨t, _, a, b, h1, h2, by rw [cen_periodic, e]⟩

/-- **(b)** with T₀ at N (the gauge), a canonical order gives `Far.Normalized` coordinates with the same centres
(T₂, T₃ possibly swapped to order their azimuths). -/
theorem exists_normalized_dom (C : Fin 5 → Vec3) (hu : ∀ i, dot (C i) (C i) = 1) (σ : Fin 5 → Fin 5)
    (hσ : CanonOrder (fun a b => sdist (C a) (C b)) σ) (hN : C (σ 0) = N)
    (t1 p1 : ℝ) (a1 : 0 ≤ t1) (b1 : t1 ≤ π) (e1 : C (σ 1) = cen t1 p1) :
    ∃ τ : Fin 5 → Fin 5, Function.Injective τ ∧ τ 0 = σ 0 ∧ τ 1 = σ 1 ∧ τ 4 = σ 4 ∧
      ∃ xf : Fin 8 → ℝ, Normalized xf ∧ (∀ i, centre xf i = C (τ i)) ∧ xf 1 = p1 ∧ FarDom xf := by
  obtain ⟨t2, p2, a2, b2, c2, d2, e2⟩ := cen_exists2 _ (hu (σ 2))
  obtain ⟨t3, p3, a3, b3, c3, d3, e3⟩ := cen_exists2 _ (hu (σ 3))
  obtain ⟨t4, p4, a4, b4, c4, d4, e4⟩ := cen_exists2 _ (hu (σ 4))
  -- the general step for an order τ agreeing with σ at 0, 1, 4, with (τ 2, τ 3) = (σ 2, σ 3) or swapped
  have key : ∀ (τ : Fin 5 → Fin 5), CanonOrder (fun a b => sdist (C a) (C b)) τ → τ 0 = σ 0 →
      ∀ (s2 q2 s3 q3 : ℝ), 0 ≤ s2 → s2 ≤ π → 0 ≤ s3 → s3 ≤ π → C (τ 2) = cen s2 q2 → C (τ 3) = cen s3 q3 →
      C (τ 1) = cen t1 p1 → C (τ 4) = cen t4 p4 → q2 ≤ q3 → (0 ≤ q2 ∧ q2 < 2 * π) → (0 ≤ q3 ∧ q3 < 2 * π) →
      ∃ xf : Fin 8 → ℝ, Normalized xf ∧ (∀ i, centre xf i = C (τ i)) ∧ xf 1 = p1 ∧ FarDom xf := by
    intro τ hτ h0 s2 q2 s3 q3 c2 d2 c3 d3 f2 f3 f1 f4 hq g2 g3
    refine ⟨![t1, p1, s2, q2, s3, q3, t4, p4], ?_, ?_, rfl, ?_⟩
    · have hc : ∀ i, centre ![t1, p1, s2, q2, s3, q3, t4, p4] i = C (τ i) := by
        intro i; fin_cases i
        · exact (h0 ▸ hN).symm
        · exact f1.symm
        · exact f2.symm
        · exact f3.symm
        · exact f4.symm
      have dN : ∀ i, sdist N (C (τ i)) = sdist (C (τ 0)) (C (τ i)) := fun i => by rw [h0, hN]
      have T1 : sdist (C (τ 0)) (C (τ 1)) = t1 := by rw [← dN, f1, sdist_N_cen _ _ a1 b1]
      have T2 : sdist (C (τ 0)) (C (τ 2)) = s2 := by rw [← dN, f2, sdist_N_cen _ _ c2 d2]
      have T3 : sdist (C (τ 0)) (C (τ 3)) = s3 := by rw [← dN, f3, sdist_N_cen _ _ c3 d3]
      have T4 : sdist (C (τ 0)) (C (τ 4)) = t4 := by rw [← dN, f4, sdist_N_cen _ _ a4 b4]
      have ne : ∀ i j : Fin 5, i ≠ j → τ i ≠ τ j := fun i j h e => h (hτ.inj e)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab; rw [hc, hc]; show t1 ≤ _; rw [← T1]; exact hτ.pin _ _ (ne a b hab)
      · show t1 ≤ s2; rw [← T1, ← T2]; exact hτ.pin _ _ (ne 0 2 (by decide))
      · show t1 ≤ s3; rw [← T1, ← T3]; exact hτ.pin _ _ (ne 0 3 (by decide))
      · show s2 ≤ t4; rw [← T2, ← T4]; exact hτ.far0 _
      · show s3 ≤ t4; rw [← T3, ← T4]; exact hτ.far0 _
      · exact hq
      · intro k; rw [hc, hc]; show _ ≤ t4; rw [← T4]; exact hτ.far0 _
      · intro k; rw [hc, hc]; show _ ≤ t4; rw [← T4]; exact hτ.far1 _
    · intro i; fin_cases i
      · exact (h0 ▸ hN).symm
      · exact f1.symm
      · exact f2.symm
      · exact f3.symm
      · exact f4.symm
    · exact ⟨⟨a1, b1⟩, ⟨c2, d2⟩, ⟨c3, d3⟩, ⟨a4, b4⟩, g2, g3, ⟨c4, d4⟩⟩
  rcases le_total p2 p3 with h | h
  · obtain ⟨xf, hn, hc, hp, hd⟩ := key σ hσ rfl t2 p2 t3 p3 a2 b2 a3 b3 e2 e3 e1 e4 h ⟨c2, d2⟩ ⟨c3, d3⟩
    exact ⟨σ, hσ.inj, rfl, rfl, rfl, xf, hn, hc, hp, hd⟩
  · let τ : Fin 5 → Fin 5 := σ ∘ Equiv.swap 2 3
    have s0 : τ 0 = σ 0 := rfl
    have s1 : τ 1 = σ 1 := rfl
    have s2 : τ 2 = σ 3 := rfl
    have s3 : τ 3 = σ 2 := rfl
    have s4 : τ 4 = σ 4 := rfl
    have hτ : CanonOrder (fun a b => sdist (C a) (C b)) τ :=
      ⟨hσ.inj.comp (Equiv.injective _), by rw [s0, s1]; exact hσ.pin, by rw [s0, s4]; exact hσ.far0,
        by rw [s1, s0, s4]; exact hσ.far1⟩
    obtain ⟨xf, hn, hc, hp, hd⟩ := key τ hτ s0 t3 p3 t2 p2 a3 b3 a2 b2 (by rw [s2]; exact e3) (by rw [s3]; exact e2)
      (by rw [s1]; exact e1) (by rw [s4]; exact e4) h ⟨c3, d3⟩ ⟨c2, d2⟩
    exact ⟨τ, hτ.inj, s0, s1, s4, xf, hn, hc, hp, hd⟩

#print axioms exists_normalized_dom
end SphereTriangles.Far
