/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The binary64 Krawczyk certificate for (E1, E2, D) on StarBox, and `antiprismParam_existsUnique`.
The certificate was found by realfp's untrusted search `RealFP.RootTactic.krawWhole`
(scratch/KFind.lean) and is checked here by `krawCheck` under `native_decide`.
-/
import N6.Center.KrawSound

namespace N6.Center

open Interval64.KF RealFP RealFP.Roots

/-- Krawczyk certificate (centre m, Y ≈ F'(m)⁻¹, Z ≈ F'(m), contraction q ≈ 1/4, and the
binary64 enclosures B = F(m), J = F'(box), which the check recomputes). -/
def cert64 : KCert :=
  { m := [(3351040120637 / 2000000000000 : ℚ), (411145336917 / 400000000000 : ℚ), (181700584921 / 400000000000 : ℚ)],
    Y := [[(400145061768711 / 1125899906842624 : ℚ), (-5560291779915375 / 9007199254740992 : ℚ), (-1210808044278141 / 39614081257132168796771975168 : ℚ)], [(-6616213002479803 / 18014398509481984 : ℚ), (-7390164840858611 / 18014398509481984 : ℚ), (-76810987993563 / 562949953421312 : ℚ)], [(-3327694268559251 / 144115188075855872 : ℚ), (-6403917879824269 / 18014398509481984 : ℚ), (4871777749865683 / 9007199254740992 : ℚ)]],
    Z := [[(2759154963262921 / 2251799813685248 : ℚ), (-3407131129931239 / 2251799813685248 : ℚ), (-3437990768879369 / 9007199254740992 : ℚ)], [(-4118457157005993 / 4503599627370496 : ℚ), (-7846187936338167 / 9007199254740992 : ℚ), (-989656718047235 / 4503599627370496 : ℚ)], [(-2471259632726017 / 4503599627370496 : ℚ), (-717336815372095 / 1125899906842624 : ℚ), (3801329077409071 / 2251799813685248 : ℚ)]],
    q := (4503599632951155 / 18014398509481984 : ℚ),
    B := [⟨13637753992212643840, 13637475815770816512⟩, ⟨13634058533631688704, 13633561554375933952⟩, ⟨4413705755706785792, 4415333032915894272⟩],
    J := [⟨4608197129099014734, 4608197129099330770⟩, ⟨13832865118287389000, 13832865118287181393⟩, ⟨13823919638310894656, 13823919638309986277⟩, ⟨13829784170714427584, 13829784170713700832⟩, ⟨13829393444336631269, 13829393444336149511⟩, ⟨13820457310890628958, 13820457310888749267⟩, ⟨13826489775667682426, 13826489775663326081⟩, ⟨13827285950924904415, 13827285950921153546⟩, ⟨4610281477326344400, 4610281477328585698⟩] }

theorem cert64_ok : krawCheck Fs bs cert64 = true := by native_decide

theorem dom12_ok : domOK (boxes bs) e1 = true ∧ domOK (boxes bs) e2 = true := by native_decide

end N6.Center

namespace N6

/-- **Krawczyk** (realfp Krawczyk.lean): (E1, E2, D) has exactly one zero in StarBox. -/
theorem antiprismParam_existsUnique : ∃! p, IsAntiprismParam p :=
  Center.existsUnique_of_check Center.cert64 Center.cert64_ok Center.dom12_ok

end N6
