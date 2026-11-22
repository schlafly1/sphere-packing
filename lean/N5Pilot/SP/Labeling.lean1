/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.SP.FarCoords
/-! Item 2: existence of the far search's canonical labeling (`Far.Normalized`).

(a) `exists_canonical_order` (rotation-invariant, for any symmetric "distance" with d a a ≤ d a b): pick a closest
    pair {A, B}; pick T₄ ∉ {A, B} maximizing max(d(A,k), d(B,k)); let T₀ be the one of A, B attaining it, T₁ the other.
(b) `exists_normalized`: once T₀ is moved to N (the rotation gauge), spherical coordinates of the other four centres,
    with T₂, T₃ ordered by azimuth, satisfy `Far.Normalized`. -/
namespace SphereTriangles.Far
open Real

/-- metric part of the canonical labeling -/
structure CanonOrder (d : Fin 5 → Fin 5 → ℝ) (σ : Fin 5 → Fin 5) : Prop where
  inj : Function.Injective σ
  pin : ∀ a b, a ≠ b → d (σ 0) (σ 1) ≤ d a b
  far0 : ∀ k, d (σ 0) k ≤ d (σ 0) (σ 4)
  far1 : ∀ k, d (σ 1) k ≤ d (σ 0) (σ 4)

lemma canon_of (d : Fin 5 → Fin 5 → ℝ) (hs : ∀ a b, d a b = d b a) (hd0 : ∀ a b, d a a ≤ d a b)
    (A B K : Fin 5) (hAB : A ≠ B) (hKA : K ≠ A) (hKB : K ≠ B) (hmin : ∀ a b, a ≠ b → d A B ≤ d a b)
    (hmax : ∀ k, k ≠ A → k ≠ B → max (d A k) (d B k) ≤ max (d A K) (d B K)) (hK : d B K ≤ d A K) :
    ∃ σ, CanonOrder d σ ∧ σ 0 = A ∧ σ 1 = B ∧ σ 4 = K := by
  have hM : max (d A K) (d B K) = d A K := max_eq_left hK
  have hAK : d A B ≤ d A K := hmin A K (Ne.symm hKA)
  have far0 : ∀ k, d A k ≤ d A K := by
    intro k
    by_cases h1 : k = A
    · subst h1; exact hd0 k K
    by_cases h2 : k = B
    · subst h2; exact hAK
    have := hmax k h1 h2; rw [hM] at this; exact (le_max_left _ _).trans this
  have far1 : ∀ k, d B k ≤ d A K := by
    intro k
    by_cases h1 : k = A
    · subst h1; rw [hs]; exact hAK
    by_cases h2 : k = B
    · subst h2; exact (hd0 k A).trans (by rw [hs]; exact hAK)
    have := hmax k h1 h2; rw [hM] at this; exact (le_max_right _ _).trans this
  -- the two remaining labels
  have hcard : ((Finset.univ : Finset (Fin 5)) \ {A, B, K}).card = 2 := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    rw [Finset.card_insert_of_notMem (by simp [hAB, Ne.symm hKA]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hKB]), Finset.card_singleton]
  obtain ⟨r2, r3, h23, hR⟩ := Finset.card_eq_two.1 hcard
  have m2 : r2 ∈ (Finset.univ : Finset (Fin 5)) \ {A, B, K} := by rw [hR]; simp
  have m3 : r3 ∈ (Finset.univ : Finset (Fin 5)) \ {A, B, K} := by rw [hR]; simp
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
    not_or] at m2 m3
  obtain ⟨a2, b2, k2⟩ := m2
  obtain ⟨a3, b3, k3⟩ := m3
  refine ⟨![A, B, r2, r3, K], ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;> first
      | rfl
      | exact absurd h ‹_›
      | exact absurd h.symm ‹_›
  · exact hmin
  · exact far0
  · exact far1

/-- **(a) existence of the canonical order** -/
theorem exists_canonical_order (d : Fin 5 → Fin 5 → ℝ) (hs : ∀ a b, d a b = d b a)
    (hd0 : ∀ a b, d a a ≤ d a b) : ∃ σ, CanonOrder d σ := by
  obtain ⟨⟨A, B⟩, hAB, hmin⟩ := (Finset.univ.offDiag : Finset (Fin 5 × Fin 5)).exists_min_image
    (fun q => d q.1 q.2) ⟨((0 : Fin 5), (1 : Fin 5)), by simp⟩
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hAB
  have hmin' : ∀ a b, a ≠ b → d A B ≤ d a b := fun a b h => hmin (a, b) (by simp [h])
  obtain ⟨K, hKm, hK⟩ := (Finset.univ.filter (fun k => k ≠ A ∧ k ≠ B)).exists_max_image
    (fun k => max (d A k) (d B k)) (by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have hc : ((Finset.univ : Finset (Fin 5)).filter (fun k => k = A ∨ k = B)).card ≤ 2 := by
        calc _ ≤ ({A, B} : Finset (Fin 5)).card := Finset.card_le_card (by intro k; simp)
          _ ≤ 2 := Finset.card_le_two
      have : (Finset.univ : Finset (Fin 5)).filter (fun k => k = A ∨ k = B) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_contra h; push_neg at h; exact hne (Finset.mem_univ k) h
      rw [this, Finset.card_univ, Fintype.card_fin] at hc; omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hKm
  have hmax : ∀ k, k ≠ A → k ≠ B → max (d A k) (d B k) ≤ max (d A K) (d B K) := fun k h1 h2 =>
    hK k (by simp [h1, h2])
  rcases le_total (d B K) (d A K) with h | h
  · obtain ⟨σ, hσ, -⟩ := canon_of d hs hd0 A B K hAB hKm.1 hKm.2 hmin' hmax h
    exact ⟨σ, hσ⟩
  · obtain ⟨σ, hσ, -⟩ := canon_of d hs hd0 B A K (Ne.symm hAB) hKm.2 hKm.1
      (fun a b h => by rw [hs]; exact hmin' a b h)
      (fun k h1 h2 => by rw [max_comm, max_comm (d B K)]; exact hmax k h2 h1) h
    exact ⟨σ, hσ⟩

/-- spherical coordinates of a unit vector -/
lemma cen_exists (w : Vec3) (hw : dot w w = 1) : ∃ t ψ, 0 ≤ t ∧ t ≤ π ∧ w = cen t ψ := by
  have hw' : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by unfold dot at hw; nlinarith
  have hz : -1 ≤ w 2 ∧ w 2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  set t := Real.arccos (w 2)
  have ct : Real.cos t = w 2 := Real.cos_arccos hz.1 hz.2
  have st0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have st2 : Real.sin t ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by have := Real.sin_sq_add_cos_sq t; rw [ct] at this; linarith
  rcases lt_or_eq_of_le st0 with hpos | hzero
  · have hu : (w 0 / Real.sin t) ^ 2 + (w 1 / Real.sin t) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← st2]; field_simp
    obtain ⟨ψ, cψ, sψ⟩ : ∃ ψ, Real.cos ψ = w 0 / Real.sin t ∧ Real.sin ψ = w 1 / Real.sin t := by
      have h0 : -1 ≤ w 0 / Real.sin t ∧ w 0 / Real.sin t ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (w 1 / Real.sin t)]
      rcases le_or_gt 0 (w 1 / Real.sin t) with hg | hg
      · refine ⟨Real.arccos (w 0 / Real.sin t), Real.cos_arccos h0.1 h0.2, ?_⟩
        rw [Real.sin_arccos, show 1 - (w 0 / Real.sin t) ^ 2 = (w 1 / Real.sin t) ^ 2 by linarith,
          Real.sqrt_sq hg]
      · refine ⟨-Real.arccos (w 0 / Real.sin t), by rw [Real.cos_neg, Real.cos_arccos h0.1 h0.2], ?_⟩
        rw [Real.sin_neg, Real.sin_arccos, show 1 - (w 0 / Real.sin t) ^ 2 = (w 1 / Real.sin t) ^ 2 by linarith,
          Real.sqrt_sq_eq_abs, abs_of_neg hg]; ring
    refine ⟨t, ψ, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
    funext i; fin_cases i
    · simp only [cen, cψ]; simp; field_simp
    · simp only [cen, sψ]; simp; field_simp
    · simp [cen, ct]
  · have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    refine ⟨t, 0, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
    funext i; fin_cases i
    · simp [cen, ← hzero, h0]
    · simp [cen, h1]
    · simp [cen, ct]

lemma sdist_N_cen (t ψ : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ π) : sdist N (cen t ψ) = t := by
  unfold sdist; simp [dot, N, cen, Real.arccos_cos h0 h1]

/-- **(b)** with T₀ at N (the gauge), a canonical order gives `Far.Normalized` coordinates with the same centres
(T₂, T₃ possibly swapped to order their azimuths). -/
theorem exists_normalized (C : Fin 5 → Vec3) (hu : ∀ i, dot (C i) (C i) = 1) (σ : Fin 5 → Fin 5)
    (hσ : CanonOrder (fun a b => sdist (C a) (C b)) σ) (hN : C (σ 0) = N) :
    ∃ τ : Fin 5 → Fin 5, Function.Injective τ ∧ τ 0 = σ 0 ∧ τ 1 = σ 1 ∧ τ 4 = σ 4 ∧
      ∃ xf : Fin 8 → ℝ, Normalized xf ∧ ∀ i, centre xf i = C (τ i) := by
  obtain ⟨t1, p1, a1, b1, e1⟩ := cen_exists _ (hu (σ 1))
  obtain ⟨t2, p2, a2, b2, e2⟩ := cen_exists _ (hu (σ 2))
  obtain ⟨t3, p3, a3, b3, e3⟩ := cen_exists _ (hu (σ 3))
  obtain ⟨t4, p4, a4, b4, e4⟩ := cen_exists _ (hu (σ 4))
  -- the general step for an order τ agreeing with σ at 0, 1, 4, with (τ 2, τ 3) = (σ 2, σ 3) or swapped
  have key : ∀ (τ : Fin 5 → Fin 5), CanonOrder (fun a b => sdist (C a) (C b)) τ → τ 0 = σ 0 →
      ∀ (s2 q2 s3 q3 : ℝ), 0 ≤ s2 → s2 ≤ π → 0 ≤ s3 → s3 ≤ π → C (τ 2) = cen s2 q2 → C (τ 3) = cen s3 q3 →
      C (τ 1) = cen t1 p1 → C (τ 4) = cen t4 p4 → q2 ≤ q3 →
      ∃ xf : Fin 8 → ℝ, Normalized xf ∧ ∀ i, centre xf i = C (τ i) := by
    intro τ hτ h0 s2 q2 s3 q3 c2 d2 c3 d3 f2 f3 f1 f4 hq
    refine ⟨![t1, p1, s2, q2, s3, q3, t4, p4], ?_, ?_⟩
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
  rcases le_total p2 p3 with h | h
  · obtain ⟨xf, hn, hc⟩ := key σ hσ rfl t2 p2 t3 p3 a2 b2 a3 b3 e2 e3 e1 e4 h
    exact ⟨σ, hσ.inj, rfl, rfl, rfl, xf, hn, hc⟩
  · let τ : Fin 5 → Fin 5 := σ ∘ Equiv.swap 2 3
    have s0 : τ 0 = σ 0 := rfl
    have s1 : τ 1 = σ 1 := rfl
    have s2 : τ 2 = σ 3 := rfl
    have s3 : τ 3 = σ 2 := rfl
    have s4 : τ 4 = σ 4 := rfl
    have hτ : CanonOrder (fun a b => sdist (C a) (C b)) τ :=
      ⟨hσ.inj.comp (Equiv.injective _), by rw [s0, s1]; exact hσ.pin, by rw [s0, s4]; exact hσ.far0,
        by rw [s1, s0, s4]; exact hσ.far1⟩
    obtain ⟨xf, hn, hc⟩ := key τ hτ s0 t3 p3 t2 p2 a3 b3 a2 b2 (by rw [s2]; exact e3) (by rw [s3]; exact e2)
      (by rw [s1]; exact e1) (by rw [s4]; exact e4) h
    exact ⟨τ, hτ.inj, s0, s1, s4, xf, hn, hc⟩

/-- the `sdist` distance satisfies the hypotheses of (a) -/
lemma sdist_hyps (C : Fin 5 → Vec3) (hu : ∀ i, dot (C i) (C i) = 1) :
    (∀ a b, sdist (C a) (C b) = sdist (C b) (C a)) ∧ ∀ a b, sdist (C a) (C a) ≤ sdist (C a) (C b) := by
  refine ⟨fun a b => sdist_comm _ _, fun a b => ?_⟩
  unfold sdist; rw [hu a, Real.arccos_one]; exact Real.arccos_nonneg _

#print axioms exists_canonical_order
#print axioms exists_normalized
end SphereTriangles.Far
