/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The N=6 main theorem and the local theorem L(2.5°), exactly as in the approved statement draft
(/var/tmp/n6plan/scratch/N6Statement.lean; namespace N6Plan → N6). All three theorems are proved (see N6.Final.Main and the axiom audit N6Axioms.lean).
-/
import N6.Star
import N6.Local.Cert
import N6.Final.Main

namespace N6

open Real SphereTriangles

theorem n6_main :
    (∃ P : TrianglePacking 6 cosEdgeStar, ∀ i k, (P.triangles i).v k = antiprismVerts i k) ∧
    (∀ c, c < cosEdgeStar → IsEmpty (TrianglePacking 6 c)) ∧
    (∀ P : TrianglePacking 6 cosEdgeStar, CongruentToVerts P antiprismVerts) :=
  ⟨N6.Exist.antiprism_packing, fun _ hc => N6.Final.star_empty hc, N6.Final.star_congr⟩

theorem n6_nonempty_iff (c : ℝ) : Nonempty (TrianglePacking 6 c) ↔ cosEdgeStar ≤ c ∧ c < 1 := by
  constructor
  · rintro ⟨P⟩
    exact ⟨not_lt.1 fun h => (N6.Final.star_empty h).false P, N6.Shrink.packing_edgeCos_lt_one (by norm_num) P⟩
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h | h
    · exact N6.Shrink.nonempty_of_lt (by norm_num) h h2 ⟨N6.Exist.antiprism_packing.choose⟩
    · subst h; exact ⟨N6.Exist.antiprism_packing.choose⟩

theorem n6_angle {θ : ℝ} (h1 : π / 3 < θ) (h2 : θ < π) :
    Nonempty (TrianglePacking 6 (edgeCosOfAngle θ)) ↔ θ ≤ thetaStar := by
  rw [n6_nonempty_iff]
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hlt1 : edgeCosOfAngle θ < 1 := by
    have hc : cos θ < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2.le h1
    unfold edgeCosOfAngle
    rw [div_lt_one (by linarith)]; linarith
  constructor
  · rintro ⟨h, -⟩
    by_contra hn
    replace hn := not_le.1 hn
    have := N6.Final.edgeCos_lt (by linarith [pi_div_three_lt_thetaStar, pi_pos]) hn h2.le
    exact absurd h (not_le.2 this)
  · intro h
    refine ⟨?_, hlt1⟩
    rcases h.lt_or_eq with h | h
    · exact (N6.Final.edgeCos_lt hθ0 h thetaStar_lt_pi.le).le
    · rw [h]; exact le_of_eq rfl

theorem local_L25 (x : Fin 5 → ℝ × ℝ × ℝ)
    (hx : ∀ k, |(x k).1| ≤ deg 2.5 ∧ |(x k).2.1| ≤ deg 2.5 ∧ |(x k).2.2| ≤ deg 60)
    (P : TrianglePacking 6 cosEdgeStar) (hP : ∀ k p, (P.triangles k).v p = bodyVerts x k p) :
    x = 0 :=
  LocalW.local_L25_of_cert LocalW.cert_L x hx P hP

end N6
