/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Global(θ_t), geometric form, from the campaign claim (the d-glue of a2-a4):
every TrianglePacking 6 c_t normalizes (a2, Global.normal) to a point x of the real box0 gauge whose gauge
triangles TT x k are congruent to the packing, so pairwise interior-disjoint. The campaign claim at xs15 x
(hypothesis H, to be discharged by n6_campaign_box0 with box0_kmem) then has no plain atom (a3) and no tab
atom (a4, tab_overlap), so the collar family holds (the input of a5), and by fam_near some copy row has every
centre within the collar of the packing's centres.
-/
import N6.Global.Fam

namespace N6.Global

open Real SphereTriangles Matrix Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.P6 N6.Tab

set_option linter.concreteInstances false

/-! ### Isometries of ℝ³ and triangle interiors -/

theorem dot_sub_self' (u w : Vec3) : dot (u - w) (u - w) = dot u u - 2 * dot u w + dot w w := by
  simp only [dot, Pi.sub_apply]; ring

theorem dot_comm'' (u w : Vec3) : dot u w = dot w u := by simp only [dot]; ring

theorem eq_of_dot_sub {u w : Vec3} (h : dot (u - w) (u - w) = 0) : u = w := by
  simp only [dot, Pi.sub_apply] at h
  have h0 : u 0 - w 0 = 0 := by nlinarith [sq_nonneg (u 0 - w 0), sq_nonneg (u 1 - w 1), sq_nonneg (u 2 - w 2)]
  have h1 : u 1 - w 1 = 0 := by nlinarith [sq_nonneg (u 0 - w 0), sq_nonneg (u 1 - w 1), sq_nonneg (u 2 - w 2)]
  have h2 : u 2 - w 2 = 0 := by nlinarith [sq_nonneg (u 0 - w 0), sq_nonneg (u 1 - w 1), sq_nonneg (u 2 - w 2)]
  funext i; fin_cases i <;> simp <;> linarith

theorem dot_lin_r (u : Vec3) (l : Fin 3 → ℝ) (v : Fin 3 → Vec3) :
    dot u (∑ p, l p • v p) = ∑ p, l p * dot u (v p) := by
  simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; ring

theorem iso_inj {R : Vec3 → Vec3} (hR : ∀ u w, dot (R u) (R w) = dot u w) {u w : Vec3}
    (h : R u = R w) : u = w := by
  apply eq_of_dot_sub
  rw [dot_sub_self', ← hR u u, ← hR u w, ← hR w w, h]; ring

theorem iso_sum {R : Vec3 → Vec3} (hR : ∀ u w, dot (R u) (R w) = dot u w) (l : Fin 3 → ℝ)
    (v : Fin 3 → Vec3) : R (∑ p, l p • v p) = ∑ p, l p • R (v p) := by
  apply eq_of_dot_sub
  have hAB : dot (R (∑ p, l p • v p)) (∑ p, l p • R (v p)) = dot (∑ p, l p • v p) (∑ p, l p • v p) := by
    rw [dot_lin_r, dot_lin_r]; simp only [hR]
  have hBB : dot (∑ p, l p • R (v p)) (∑ p, l p • R (v p)) =
      dot (∑ p, l p • v p) (∑ p, l p • v p) := by
    rw [dot_lin_r, dot_lin_r]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dot_comm'', dot_lin_r, dot_comm'' (∑ q, l q • v q), dot_lin_r]
    simp only [hR]
  rw [dot_sub_self', hAB, hBB, hR]; ring

/-- Points of the open interior are positive combinations of the vertices (Cramer). -/
theorem pos_of_mem (T : SphericalTriangle) {x : Vec3} (hx : x ∈ T.openInterior) :
    ∃ l : Fin 3 → ℝ, (∀ p, 0 < l p) ∧ x = ∑ p, l p • T.v p := by
  have hD := T.pos_oriented
  set D := det3 (T.v 0) (T.v 1) (T.v 2)
  refine ⟨fun p => dot (T.edgeNormal p) x / D, fun p => div_pos (hx.2 p) hD, ?_⟩
  have key : D • x = dot (cross (T.v 1) (T.v 2)) x • T.v 0 + dot (cross (T.v 2) (T.v 0)) x • T.v 1 +
      dot (cross (T.v 0) (T.v 1)) x • T.v 2 := by
    funext i; fin_cases i <;> simp [D, det3, dot, cross] <;> ring
  funext i
  have hi := congrFun key i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
  simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
  field_simp
  linarith

/-- Unit positive combinations of the vertices lie in the open interior. -/
theorem mem_of_pos (T : SphericalTriangle) {x : Vec3} (hu : dot x x = 1) (l : Fin 3 → ℝ)
    (hl : ∀ p, 0 < l p) (hx : x = ∑ p, l p • T.v p) : x ∈ T.openInterior := by
  refine ⟨hu, fun k => ?_⟩
  have hD := T.pos_oriented
  subst hx
  have e : dot (T.edgeNormal k) (∑ p, l p • T.v p) = l k * det3 (T.v 0) (T.v 1) (T.v 2) := by
    fin_cases k <;> simp [Fin.sum_univ_three, det3, dot, cross] <;> ring
  rw [e]; exact mul_pos (hl k) hD

/-- An isometry (with relabelings) carries interior-disjoint triangles to interior-disjoint triangles. -/
theorem disjoint_of_congr {T1 T2 S1 S2 : SphericalTriangle} (R : Vec3 → Vec3)
    (hR : ∀ u w, dot (R u) (R w) = dot u w) (τ1 τ2 : Equiv.Perm (Fin 3))
    (h1 : ∀ p, S1.v (τ1 p) = R (T1.v p)) (h2 : ∀ p, S2.v (τ2 p) = R (T2.v p))
    (hd : DisjointInteriors T1 T2) : DisjointInteriors S1 S2 := by
  rw [DisjointInteriors, Set.disjoint_left]
  intro y hy1 hy2
  have back : ∀ (S T : SphericalTriangle) (τ : Equiv.Perm (Fin 3)), (∀ p, S.v (τ p) = R (T.v p)) →
      y ∈ S.openInterior → ∃ x, R x = y ∧ x ∈ T.openInterior := by
    intro S T τ h hy
    obtain ⟨l, hl, hyl⟩ := pos_of_mem S hy
    have e : y = R (∑ p, l (τ p) • T.v p) := by
      rw [iso_sum hR, hyl, ← Equiv.sum_comp τ]
      simp only [h]
    refine ⟨_, e.symm, mem_of_pos T ?_ _ (fun p => hl _) rfl⟩
    rw [← hR, ← e]; exact hy.1
  obtain ⟨x1, e1, m1⟩ := back S1 T1 τ1 h1 hy1
  obtain ⟨x2, e2, m2⟩ := back S2 T2 τ2 h2 hy2
  have := iso_inj hR (e1.trans e2.symm)
  subst this
  exact Set.disjoint_left.1 hd m1 m2

/-! ### The gauge triangles of a packing -/

theorem TT_v (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) (p : Fin 3) :
    (TT x k).v p = poseM x k *ᵥ triC cT p := by
  rw [poseM_eq]; rfl

theorem TT_disjoint {P : TrianglePacking 6 cT} {x : Fin 5 → ℝ × ℝ × ℝ}
    (hC : CongruentToVerts P (fun k p => poseM x k *ᵥ triC cT p)) (a b : Fin 6) (hab : a ≠ b) :
    DisjointInteriors (TT x a) (TT x b) := by
  obtain ⟨R, hR, σ, τ, h⟩ := hC
  refine disjoint_of_congr R hR (τ (σ.symm a)) (τ (σ.symm b)) (fun p => ?_) (fun p => ?_)
    (P.pairwise_disjoint _ _ (fun e => hab (σ.symm.injective e)))
  · rw [TT_v, ← h]; simp
  · rw [TT_v, ← h]; simp

/-- **Global(θ_t) up to the family**: given the campaign claim on box0 (H, from n6_campaign_box0) with a
table whose witness atoms and header are the pair table's, every packing at c_t normalizes to a box0 point
where the collar family holds. -/
theorem global_fam {g : Goals} (hg : 0 < g.tiny) {T : XTab} (hq : T.qs = RealFP.N6.PairTab.qs)
    (hh : T.hdr = hdr6)
    (H : ∀ xs, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs → XHolds (n6Prob g) [T] xs)
    (P : TrianglePacking 6 cT) :
    ∃ x, Box0R cT x ∧ CongruentToVerts P (fun k p => poseM x k *ᵥ triC cT p) ∧
      FamHolds (collarFam g) (xs15 x) := by
  obtain ⟨x, hB, hC⟩ := normal P
  rcases xholds_box0 hB g hg false [T] (H _ (box0_kmem hB)) with ⟨ta, hta, T', hT', hta'⟩ | hF
  · have h0 : ta.tab = 0 := by
      simp only [tabAtoms, List.mem_map] at hta
      obtain ⟨_, _, rfl⟩ := hta; rfl
    rw [h0] at hT'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hT'
    subst hT'
    obtain ⟨i, j, hij, hnd⟩ := tab_overlap hB hta hq hh hta'
    exact (hnd (TT_disjoint hC i j hij)).elim
  · exact ⟨x, hB, hC, hF⟩

/-- **Global(θ_t), geometric form** (plan §1): every packing at c_t normalizes to a box0 point x
congruent to the packing, with a copy row r whose k-th centre has dot product ≥ collar with the packing's
centre k + 1, for k < 5. a5 (C6) starts from here. -/
theorem global_rows {g : Goals} (hg : 0 < g.tiny) {T : XTab} (hq : T.qs = RealFP.N6.PairTab.qs)
    (hh : T.hdr = hdr6)
    (H : ∀ xs, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs → XHolds (n6Prob g) [T] xs)
    (P : TrianglePacking 6 cT) :
    ∃ x, Box0R cT x ∧ CongruentToVerts P (fun k p => poseM x k *ᵥ triC cT p) ∧
      ∃ (r : Nat) (row : List KI), rows[r]? = some row ∧ row.length = 10 ∧ ∀ k : Fin 5,
        (g.collar : ℝ) ≤ dot (centreN x k.succ)
          (sph ((row.map rv).getD (2 * k) 0) ((row.map rv).getD (2 * k + 1) 0)) := by
  obtain ⟨x, hB, hC, hF⟩ := global_fam hg hq hh H P
  obtain ⟨r, row, hr, hl, hk⟩ := fam_near g (by simp [xs15]) hF
  refine ⟨x, hB, hC, r, row, hr, hl, fun k => ?_⟩
  have := hk k k.2
  obtain ⟨e1, e2, -⟩ := xs15_get x k k.2
  rw [e1, e2] at this
  rw [centreN_succ]
  exact this

end N6.Global
