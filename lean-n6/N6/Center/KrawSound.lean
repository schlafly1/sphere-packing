/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
From a realfp Krawczyk check on (E1, E2, D) over the box StarBox to
`∃! p, IsAntiprismParam p`. The check itself is in N6/Center/Kraw.lean.
-/
import N6.Center.Exprs

namespace N6.Center

open Real SphereTriangles Interval64.KF RealFP RealFP.Roots

set_option linter.concreteInstances false

/-- The system F = (E1, E2, D). -/
def Fs : List IExpr := [e1, e2, dE]

/-- The box StarBox as rational bounds. -/
def bs : List (ℚ × ℚ) := [(1675520060317 / 10 ^ 12, 1675520060320 / 10 ^ 12),
  (1027863342291 / 10 ^ 12, 1027863342294 / 10 ^ 12), (454251462301 / 10 ^ 12, 454251462304 / 10 ^ 12)]

section
variable [ExtTbl] [ExtSem]

theorem deriv_t (e : IExpr) {θ t φ : ℝ} (h : Dom [θ, t, φ] e) :
    deriv (fun s => e.denote [θ, s, φ]) t = (e.deriv 1).denote [θ, t, φ] := by
  have := hasDerivAt_denote (xs := [θ, t, φ]) (i := 1) (by simp) e h
  rw [denote_deriv]; exact this.deriv

theorem deriv_φ (e : IExpr) {θ t φ : ℝ} (h : Dom [θ, t, φ] e) :
    deriv (fun s => e.denote [θ, t, s]) φ = (e.deriv 2).denote [θ, t, φ] := by
  have := hasDerivAt_denote (xs := [θ, t, φ]) (i := 2) (by simp) e h
  rw [denote_deriv]; exact this.deriv

/-- The symbolic D denotes the fold determinant Dfold (defined with Mathlib's `deriv`). -/
theorem dE_denote {θ t φ : ℝ} (h1 : Dom [θ, t, φ] e1) (h2 : Dom [θ, t, φ] e2) :
    dE.denote [θ, t, φ] = Dfold θ t φ := by
  have f1 : (fun s => E1 θ s φ) = fun s => e1.denote [θ, s, φ] := by
    funext s; rw [e1_denote]
  have f2 : (fun s => E2 θ t s) = fun s => e2.denote [θ, t, s] := by
    funext s; rw [e2_denote]
  have f3 : (fun s => E1 θ t s) = fun s => e1.denote [θ, t, s] := by
    funext s; rw [e1_denote]
  have f4 : (fun s => E2 θ s φ) = fun s => e2.denote [θ, s, φ] := by
    funext s; rw [e2_denote]
  rw [Dfold, f1, f2, f3, f4, deriv_t e1 h1, deriv_φ e2 h2, deriv_φ e1 h1, deriv_t e2 h2]
  rfl

theorem inBoxes_iff_starBox (p : ℝ × ℝ × ℝ) : InBoxes [p.1, p.2.1, p.2.2] bs ↔ StarBox p := by
  simp only [InBoxes, bs, List.forall₂_cons, List.Forall₂.nil, and_true, StarBox]
  push_cast
  simp only [List.forall₂_nil_left_iff, and_true, and_assoc]

theorem existsUnique_of_check (c : KCert) (h : krawCheck Fs bs c = true)
    (hd : domOK (boxes bs) e1 = true ∧ domOK (boxes bs) e2 = true) :
    ∃! p, IsAntiprismParam p := by
  have hu := kraw_existsUnique Fs bs c (fun p : ℝ × ℝ × ℝ => [p.1, p.2.1, p.2.2])
    (fun xs => (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0)) (fun xs hx => coords3_to xs hx)
    coords3_inj h
  refine (existsUnique_congr fun p => ?_).1 hu
  have dom : InBoxes [p.1, p.2.1, p.2.2] bs →
      Dom [p.1, p.2.1, p.2.2] e1 ∧ Dom [p.1, p.2.1, p.2.2] e2 := fun hb =>
    ⟨domOK_sound (boxes_wf bs) (boxes_mem hb) e1 hd.1,
      domOK_sound (boxes_wf bs) (boxes_mem hb) e2 hd.2⟩
  constructor
  · rintro ⟨hb, hz⟩
    obtain ⟨d1, d2⟩ := dom hb
    simp only [AllZero, Fs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hz
    rw [e1_denote, e2_denote, dE_denote d1 d2] at hz
    exact ⟨(inBoxes_iff_starBox p).1 hb, hz⟩
  · rintro ⟨hs, hz⟩
    have hb := (inBoxes_iff_starBox p).2 hs
    obtain ⟨d1, d2⟩ := dom hb
    refine ⟨hb, ?_⟩
    simp only [AllZero, Fs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    rw [e1_denote, e2_denote, dE_denote d1 d2]
    exact hz

end

end N6.Center
