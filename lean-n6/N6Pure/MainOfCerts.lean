/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The N=6 main theorems of N6/Statement.lean, proved from the two certificate statements taken as hypotheses:
`h_a5 : A5Stmt` (a5, from the global campaign) and `h_local : LocalStmt` (L(2.5°), from the local certificate).
`a5_of_campaign` gives `h_a5` from any campaign theorem of the shape of realfp's `n6_campaign_box0` for a table with
the N=6 witness atoms and header (e.g. the pure-checker `n6_campaign_box0_pure` over `tab_d2_pure`).

No certificate is checked here: no `native_decide` beyond those that N6.Global.C6, N6.Final.Contact, N6.Shrink and
their imports already use (the same as for N6/Statement.lean, minus the campaign and `cert_ok`). It does not import
N6.Global.Campaign, N6.Local.Cert or any realfp campaign module. Not a default target; N6 does not import it.
See N6Pure/README.md; N6Pure/MainC.lean and N6Pure/MainLean.lean discharge the hypotheses.
-/
import N6.Star
import N6Pure.Final.Main

namespace N6.FinalP

open Real SphereTriangles Matrix Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.P6 N6.Global N6.Global.C6

set_option linter.concreteInstances false

/-- **a5 from a campaign theorem**: as `N6.Global.a5_ct` (N6/Global/Campaign.lean), for any table `T` with the N=6
witness atoms and header and a proof of the campaign claim on box0 at the 2.5° collar. -/
theorem a5_of_campaign {T : XTab} (hq : T.qs = RealFP.N6.PairTab.qs) (hh : T.hdr = hdr6)
    (H : ∀ xs, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs → XHolds (n6Prob { collar := c25' }) [T] xs) :
    A5Stmt :=
  fun P => a5_near hq hh H P

end N6.FinalP

namespace N6

open Real SphereTriangles N6.FinalP

/-- `N6.n6_main` (N6/Statement.lean) from the two certificate statements. -/
theorem n6_main_of_certs (h_a5 : A5Stmt) (h_local : LocalStmt) :
    (∃ P : TrianglePacking 6 cosEdgeStar, ∀ i k, (P.triangles i).v k = antiprismVerts i k) ∧
    (∀ c, c < cosEdgeStar → IsEmpty (TrianglePacking 6 c)) ∧
    (∀ P : TrianglePacking 6 cosEdgeStar, CongruentToVerts P antiprismVerts) :=
  ⟨N6.Exist.antiprism_packing, fun _ hc => N6.FinalP.star_empty h_a5 h_local hc, N6.FinalP.star_congr h_a5 h_local⟩

/-- `N6.n6_nonempty_iff` (N6/Statement.lean) from the two certificate statements. -/
theorem n6_nonempty_iff_of_certs (h_a5 : A5Stmt) (h_local : LocalStmt) (c : ℝ) :
    Nonempty (TrianglePacking 6 c) ↔ cosEdgeStar ≤ c ∧ c < 1 := by
  constructor
  · rintro ⟨P⟩
    exact ⟨not_lt.1 fun h => (N6.FinalP.star_empty h_a5 h_local h).false P,
      N6.Shrink.packing_edgeCos_lt_one (by norm_num) P⟩
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h | h
    · exact N6.Shrink.nonempty_of_lt (by norm_num) h h2 ⟨N6.Exist.antiprism_packing.choose⟩
    · subst h; exact ⟨N6.Exist.antiprism_packing.choose⟩

/-- `N6.n6_angle` (N6/Statement.lean) from the two certificate statements. -/
theorem n6_angle_of_certs (h_a5 : A5Stmt) (h_local : LocalStmt) {θ : ℝ} (h1 : π / 3 < θ) (h2 : θ < π) :
    Nonempty (TrianglePacking 6 (edgeCosOfAngle θ)) ↔ θ ≤ thetaStar := by
  rw [n6_nonempty_iff_of_certs h_a5 h_local]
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
    have := N6.FinalP.edgeCos_lt (by linarith [pi_div_three_lt_thetaStar, pi_pos]) hn h2.le
    exact absurd h (not_le.2 this)
  · intro h
    refine ⟨?_, hlt1⟩
    rcases h.lt_or_eq with h | h
    · exact (N6.FinalP.edgeCos_lt hθ0 h thetaStar_lt_pi.le).le
    · rw [h]; exact le_of_eq rfl

#print axioms n6_main_of_certs
#print axioms n6_nonempty_iff_of_certs
#print axioms n6_angle_of_certs
#print axioms N6.FinalP.a5_of_campaign

end N6
