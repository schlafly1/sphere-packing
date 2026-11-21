/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 15 (item 4): integer-scaled Cover9 check. All data are integers over
  N = 3·10⁶ (so t·2π/3 with π ∈ [3.141592, 3.141593] is exact: t·2·3141592 / N). The check is
  pure `Int` comparison, so `decide` reduces it; `cover9_of_checkI` is proved once.
-/
module

public import SphereTriangles.FarCover9Check
public meta import SphereTriangles.FarCover9Check


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

def Nsc : ℚ := 3000000

structure IBox where
  bl : ℤ
  bh : ℤ
  dl : ℤ
  dh : ℤ
  sl : ℤ
  sh : ℤ
  deriving DecidableEq

def IBox.toQ (B : IBox) : QBox :=
  ⟨B.bl / Nsc, B.bh / Nsc, B.dl / Nsc, B.dh / Nsc, B.sl / Nsc, B.sh / Nsc⟩

def shLoI (t : ℤ) : ℤ := if 0 ≤ t then t * 2 * 3141592 else t * 2 * 3141593
def shHiI (t : ℤ) : ℤ := if 0 ≤ t then t * 2 * 3141593 else t * 2 * 3141592

lemma shLo_eq (t : ℤ) : shLo t = (shLoI t : ℚ) / Nsc := by
  unfold shLo shLoI piLo piHi Nsc; split_ifs <;> push_cast <;> ring

lemma shHi_eq (t : ℤ) : shHi t = (shHiI t : ℚ) / Nsc := by
  unfold shHi shHiI piLo piHi Nsc; split_ifs <;> push_cast <;> ring

def boxOKI (B : IBox) (qb qd qs eb ed es : ℤ) (tb ts : ℤ) : Bool :=
  decide (B.bl ≤ qb + shLoI tb - eb) && decide (qb + shHiI tb + eb ≤ B.bh) &&
  decide (B.dl ≤ qd - ed) && decide (qd + ed ≤ B.dh) &&
  decide (B.sl ≤ qs + shLoI ts - es) && decide (qs + shHiI ts + es ≤ B.sh)

def cover9CheckI (Bs : List IBox) (qb qd qs eb ed es : ℤ) : Bool :=
  [(-1 : ℤ), 0, 1].all fun tb => [(-1 : ℤ), 0, 1].all fun ts =>
    Bs.any fun B => boxOKI B qb qd qs eb ed es tb ts

lemma div_le_div_N {x y : ℤ} (h : x ≤ y) : (x : ℚ) / Nsc ≤ (y : ℚ) / Nsc := by
  unfold Nsc; apply div_le_div_of_nonneg_right _ (by norm_num); exact_mod_cast h

lemma boxOK_of_I {B : IBox} {qb qd qs eb ed es tb ts : ℤ}
    (h : boxOKI B qb qd qs eb ed es tb ts = true) :
    boxOK B.toQ (qb / Nsc) (qd / Nsc) (qs / Nsc) (eb / Nsc) (ed / Nsc) (es / Nsc) tb ts = true := by
  simp only [boxOKI, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := h
  simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq]
  simp only [IBox.toQ, shLo_eq, shHi_eq]
  have e1 : ∀ a b c : ℤ, (a : ℚ) / Nsc + b / Nsc - c / Nsc = ((a + b - c : ℤ) : ℚ) / Nsc := by
    intros; push_cast; ring
  have e2 : ∀ a b c : ℤ, (a : ℚ) / Nsc + b / Nsc + c / Nsc = ((a + b + c : ℤ) : ℚ) / Nsc := by
    intros; push_cast; ring
  have e3 : ∀ a c : ℤ, (a : ℚ) / Nsc - c / Nsc = ((a - c : ℤ) : ℚ) / Nsc := by
    intros; push_cast; ring
  have e4 : ∀ a c : ℤ, (a : ℚ) / Nsc + c / Nsc = ((a + c : ℤ) : ℚ) / Nsc := by
    intros; push_cast; ring
  rw [e1, e2, e3, e4, e1, e2]
  exact ⟨⟨⟨⟨⟨div_le_div_N o1, div_le_div_N o2⟩, div_le_div_N o3⟩, div_le_div_N o4⟩,
    div_le_div_N o5⟩, div_le_div_N o6⟩

theorem cover9_of_checkI {Bs : List IBox} {qb qd qs eb ed es : ℤ}
    (h : cover9CheckI Bs qb qd qs eb ed es = true) :
    Cover9 (Bs.map IBox.toQ) ((qb / Nsc : ℚ) : ℝ) ((qd / Nsc : ℚ) : ℝ) ((qs / Nsc : ℚ) : ℝ)
      ((eb / Nsc : ℚ) : ℝ) ((ed / Nsc : ℚ) : ℝ) ((es / Nsc : ℚ) : ℝ) := by
  apply cover9_of_check
  unfold cover9Check cover9CheckI at *
  rw [List.all_eq_true] at h ⊢
  intro tb htb
  have h2 := h tb htb; rw [List.all_eq_true] at h2 ⊢
  intro ts hts
  obtain ⟨B, hB, hok⟩ := List.any_eq_true.1 (h2 ts hts)
  exact List.any_eq_true.2 ⟨B.toQ, List.mem_map_of_mem hB, boxOK_of_I hok⟩

/-- Smoke test: closed by `decide` on integers. -/
example : Cover9 ([⟨-15000000, 9000000, 3000000, 6000000, -9000000, 15000000⟩].map IBox.toQ)
    (((-3000000 : ℤ) / Nsc : ℚ) : ℝ) (((4500000 : ℤ) / Nsc : ℚ) : ℝ) (((3000000 : ℤ) / Nsc : ℚ) : ℝ)
    (((300000 : ℤ) / Nsc : ℚ) : ℝ) (((300000 : ℤ) / Nsc : ℚ) : ℝ) (((300000 : ℤ) / Nsc : ℚ) : ℝ) :=
  cover9_of_checkI (by decide)

end SphereTriangles.Far.G1
