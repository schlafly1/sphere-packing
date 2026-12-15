/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The N=6 main theorem and the local theorem L(2.5°), exactly as in the approved statement draft
(/var/tmp/n6plan/scratch/N6Statement.lean; namespace N6Plan → N6). Proofs are pending (phase 2+).
-/
import N6.Star
import N6.Local.Cert

namespace N6

open Real SphereTriangles

theorem n6_main :
    (∃ P : TrianglePacking 6 cosEdgeStar, ∀ i k, (P.triangles i).v k = antiprismVerts i k) ∧
    (∀ c, c < cosEdgeStar → IsEmpty (TrianglePacking 6 c)) ∧
    (∀ P : TrianglePacking 6 cosEdgeStar, CongruentToVerts P antiprismVerts) :=
  sorry

theorem n6_nonempty_iff (c : ℝ) : Nonempty (TrianglePacking 6 c) ↔ cosEdgeStar ≤ c ∧ c < 1 := sorry

theorem n6_angle {θ : ℝ} (h1 : π / 3 < θ) (h2 : θ < π) :
    Nonempty (TrianglePacking 6 (edgeCosOfAngle θ)) ↔ θ ≤ thetaStar := sorry

theorem local_L25 (x : Fin 5 → ℝ × ℝ × ℝ)
    (hx : ∀ k, |(x k).1| ≤ deg 2.5 ∧ |(x k).2.1| ≤ deg 2.5 ∧ |(x k).2.2| ≤ deg 60)
    (P : TrianglePacking 6 cosEdgeStar) (hP : ∀ k p, (P.triangles k).v p = bodyVerts x k p) :
    x = 0 :=
  LocalW.local_L25_of_cert LocalW.cert_L x hx P hP

end N6
