/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a5, first half: the family disjunct of the campaign claim. If the collar family holds at xs, then
some row of the 4,320 copy rows has all five centres within the collar of the five triangle centres:
cos(t_k - tc_k) - sin t_k sin tc_k (1 - cos(psi_k - pc_k)) >= collar, i.e. the dot product of the unit
vectors at (t_k, psi_k) and (tc_k, pc_k) is at least the collar constant. The row data are only
checked to be ten degenerate finite floats per row (native_decide).
-/
import N6.Global.Box

namespace N6.Global

open Real Interval64 Interval64.KF Interval64.Spec RealFP RealFP.Grid RealFP.N6.P6 Interval64Proofs

set_option linter.concreteInstances false

/-- The real value of a degenerate row entry. -/
noncomputable def rv (X : KI) : ℝ := (((bitsToRat? (toI X).lo.toBits).getD 0 : ℚ) : ℝ)

/-- Every row has ten degenerate finite entries. -/
def rowsOK : Bool :=
  rows.all fun row => row.length == 10 && row.all fun X => X.lo == X.hi && (bitsToRat? (toI X).lo.toBits).isSome

theorem rows_ok : rowsOK = true := by native_decide

theorem mem_rv (X : KI) (hX : X.lo = X.hi) (hs : (bitsToRat? (toI X).lo.toBits).isSome = true) :
    rv X ∈ (toI X).toSet := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hs
  have hh : (toI X).hi = (toI X).lo := by
    obtain ⟨a, b⟩ := X; simp only at hX; subst hX; rfl
  rw [toSet_eq_Icc hq (hh ▸ hq)]
  simp [rv, hq]

theorem row_facts_gen {R : Array (List KI)}
    (hok : (R.all fun row => row.length == 10 && row.all fun X => X.lo == X.hi &&
      (bitsToRat? (toI X).lo.toBits).isSome) = true) {r : Nat} {row : List KI} (hr : R[r]? = some row) :
    row.length = 10 ∧ ∀ X ∈ row, rv X ∈ (toI X).toSet := by
  obtain ⟨hlt, hrow⟩ := Array.getElem?_eq_some_iff.1 hr
  have h1 := Array.all_eq_true.1 hok r hlt
  rw [hrow] at h1
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
  refine ⟨h1.1, fun X hXm => ?_⟩
  have hx := h1.2 X hXm
  exact mem_rv X hx.1 hx.2

theorem row_facts {r : Nat} {row : List KI} (hr : rows[r]? = some row) :
    row.length = 10 ∧ ∀ X ∈ row, rv X ∈ (toI X).toSet :=
  row_facts_gen rows_ok hr

theorem collarFam_rows (g : Goals) : (collarFam g).rows = rows := rfl

/-- Unit vector at polar angle t, azimuth p. -/
noncomputable def sph (t p : ℝ) : Fin 3 → ℝ := ![sin t * cos p, sin t * sin p, cos t]

theorem sph_dot (t p t' p' : ℝ) :
    SphereTriangles.dot (sph t p) (sph t' p') = cos (t - t') - sin t * sin t' * (1 - cos (p - p')) := by
  simp [sph, SphereTriangles.dot, cos_sub]; ring

/-- **a5 (family reading)**: the collar family at xs gives a row whose k-th centre is within the
collar of the k-th triangle centre, for k < 5. -/
theorem fam_near (g : Goals) {xs : List ℝ} (hl : xs.length = 15) (h : FamHolds (collarFam g) xs) :
    ∃ (r : Nat) (row : List KI), rows[r]? = some row ∧ row.length = 10 ∧ ∀ k < 5,
      (g.collar : ℝ) ≤ SphereTriangles.dot (sph (xs.getD (3 * k) 0) (xs.getD (3 * k + 1) 0))
        (sph ((row.map rv).getD (2 * k) 0) ((row.map rv).getD (2 * k + 1) 0)) := by
  obtain ⟨r, row, hr, hall⟩ := h
  rw [collarFam_rows] at hr
  obtain ⟨hlen, hX⟩ := row_facts hr
  refine ⟨r, row, hr, hlen, fun k hk => ?_⟩
  have hF : List.Forall₂ (fun y Y => y ∈ (toI Y).toSet) (row.map rv) row := by
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    exact hX
  have ha := hall _ hF _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  rw [sph_dot]
  have g1 : (xs ++ row.map rv).getD (3 * k) 0 = xs.getD (3 * k) 0 :=
    List.getD_append xs _ 0 (3 * k) (by omega)
  have g2 : (xs ++ row.map rv).getD (3 * k + 1) 0 = xs.getD (3 * k + 1) 0 :=
    List.getD_append xs _ 0 (3 * k + 1) (by omega)
  have g3 : (xs ++ row.map rv).getD (15 + 2 * k) 0 = (row.map rv).getD (2 * k) 0 := by
    rw [List.getD_append_right xs _ 0 _ (by omega), hl, Nat.add_sub_cancel_left]
  have g4 : (xs ++ row.map rv).getD (16 + 2 * k) 0 = (row.map rv).getD (2 * k + 1) 0 := by
    rw [List.getD_append_right xs _ 0 _ (by omega), hl]; congr 1; omega
  simp only [GAtom.Holds, GAtom.P, Bool.false_eq_true, ↓reduceIte, IExpr.denote, g1, g2, g3, g4] at ha
  push_cast at ha
  linarith

end N6.Global
