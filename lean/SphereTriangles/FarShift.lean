/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 19: references shifted by multiples of 2π/3. A general ZYZ reference (A, D, B)
  need not satisfy -A ∈ [-2π/3, 0), B ∈ [0, 2π/3); with integers mA, mB the pair cover is taken
  at β₀ = -A + mA·2π/3, σ₀ = B + mB·2π/3 instead (`boxCoverMod_relS`, `boxCoverMod_refsS`).
  Integer checks: `cover9CheckIS` (windows shifted by mA, mB) and `rangeOKI` (the range side
  conditions, using π ∈ [3.141592, 3.141593]).
-/
module

public import SphereTriangles.FarRelClose
public meta import SphereTriangles.FarRelClose
public import SphereTriangles.FarCover9Int
public meta import SphereTriangles.FarCover9Int


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

variable {Cfg : Type} {n M : ℕ}

theorem boxCoverMod_relS (T : Table) (S : Poses Cfg n)
    (hdr : ∀ c i j, i ≠ j →
      1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤
        Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ∧
      Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ≤ 2 * Real.pi / 3)
    (ub : Fin n → Fin M → List QBox) (cb : Fin n → Fin n → Fin M → Fin M → List QBox)
    (bin : Cfg → Fin n → Fin M)
    (hu : ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ)
    (A D B w eb ed es : Fin n → Fin n → Fin M → Fin M → ℝ) (mA mB : Fin n → Fin n → Fin M → Fin M → ℤ)
    (hw : ∀ c i j, i ≠ j →
      Close (S.rel c i j) (zyz (A i j (bin c i) (bin c j)) (D i j (bin c i) (bin c j))
        (B i j (bin c i) (bin c j))) (w i j (bin c i) (bin c j)))
    (hpair : ∀ i j u v, i ≠ j →
      0 ≤ D i j u v ∧ D i j u v ≤ Real.pi ∧
      Real.pi * w i j u v / (2 / 3) ≤ eb i j u v ∧
      Real.pi * w i j u v / (2 / 3) ≤ es i j u v ∧ w i j u v ≤ ed i j u v ∧
      -(2 * Real.pi / 3) ≤ -A i j u v + mA i j u v * (2 * Real.pi / 3) ∧
      -A i j u v + mA i j u v * (2 * Real.pi / 3) < 0 ∧
      0 ≤ B i j u v + mB i j u v * (2 * Real.pi / 3) ∧
      B i j u v + mB i j u v * (2 * Real.pi / 3) < 2 * Real.pi / 3 ∧
      eb i j u v < 2 * Real.pi / 3 ∧ es i j u v < 2 * Real.pi / 3 ∧
      Cover9 (cb i j u v) (-A i j u v + mA i j u v * (2 * Real.pi / 3)) (D i j u v)
        (B i j u v + mB i j u v * (2 * Real.pi / 3)) (eb i j u v) (ed i j u v) (es i j u v)) :
    BoxCoverMod T (S.toFrame hdr) ub cb bin := by
  refine boxCoverMod_of T _ ub cb bin hu fun c i j hij => ?_
  obtain ⟨D0, D1, hb, hs, hd, a1, a2, a3, a4, a5, a6, hc⟩ := hpair i j (bin c i) (bin c j) hij
  have hdr' := (S.toFrame hdr).drange c i j hij
  have hsin : (2 / 3 : ℝ) ≤ Real.sin (S.ang c i j).2.1 := sin_d_lower hdr'.1 hdr'.2
  obtain ⟨⟨k, hk⟩, ⟨l, hl'⟩, hdd⟩ := rel_bounds S c i j _ _ _ _ (hw c i j hij) D0 D1 hsin
  refine ⟨-A i j (bin c i) (bin c j) + mA i j (bin c i) (bin c j) * (2 * Real.pi / 3),
    D i j (bin c i) (bin c j), B i j (bin c i) (bin c j) + mB i j (bin c i) (bin c j) * (2 * Real.pi / 3),
    eb i j (bin c i) (bin c j), ed i j (bin c i) (bin c j), es i j (bin c i) (bin c j),
    3 * (-k) - mA i j (bin c i) (bin c j), 3 * (-l) - mB i j (bin c i) (bin c j),
    ?_, le_trans hdd hd, ?_, a1, a2, a3, a4, a5, a6, hc⟩
  · show |-(S.ang c i j).1 - _| ≤ _
    have e : -(S.ang c i j).1 - ((-A i j (bin c i) (bin c j) + mA i j (bin c i) (bin c j) * (2 * Real.pi / 3)) +
        ((3 * (-k) - mA i j (bin c i) (bin c j) : ℤ) : ℝ) * (2 * Real.pi / 3)) =
        -((S.ang c i j).1 - (A i j (bin c i) (bin c j) + k * (2 * Real.pi))) := by push_cast; ring
    rw [e, abs_neg]; exact le_trans hk hb
  · show |(S.ang c i j).2.2 - _| ≤ _
    have e : (S.ang c i j).2.2 - ((B i j (bin c i) (bin c j) + mB i j (bin c i) (bin c j) * (2 * Real.pi / 3)) +
        ((3 * (-l) - mB i j (bin c i) (bin c j) : ℤ) : ℝ) * (2 * Real.pi / 3)) =
        -((Real.pi - (S.ang c i j).2.2) - ((Real.pi - B i j (bin c i) (bin c j)) + l * (2 * Real.pi))) := by
      push_cast; ring
    rw [e, abs_neg]; exact le_trans hl' hs

/-- Shifted Cover9 check over ℚ: windows at β₀ + (tb + m)·2π/3, σ₀ + (ts + m')·2π/3. -/
def cover9CheckS (Bs : List QBox) (β₀ : ℚ) (m : ℤ) (d₀ σ₀ : ℚ) (m' : ℤ) (eb ed es : ℚ) : Bool :=
  [(-1 : ℤ), 0, 1].all fun tb => [(-1 : ℤ), 0, 1].all fun ts =>
    Bs.any fun B => boxOK B β₀ d₀ σ₀ eb ed es (tb + m) (ts + m')

theorem cover9_of_checkS {Bs : List QBox} {β₀ d₀ σ₀ eb ed es : ℚ} {m m' : ℤ}
    (h : cover9CheckS Bs β₀ m d₀ σ₀ m' eb ed es = true) :
    Cover9 Bs ((β₀ : ℝ) + m * (2 * Real.pi / 3)) d₀ ((σ₀ : ℝ) + m' * (2 * Real.pi / 3)) eb ed es := by
  intro tb ts htb hts
  have tb3 : tb = -1 ∨ tb = 0 ∨ tb = 1 := by rw [abs_le] at htb; omega
  have ts3 : ts = -1 ∨ ts = 0 ∨ ts = 1 := by rw [abs_le] at hts; omega
  have hm : tb ∈ [(-1 : ℤ), 0, 1] := by rcases tb3 with rfl | rfl | rfl <;> simp
  have hn : ts ∈ [(-1 : ℤ), 0, 1] := by rcases ts3 with rfl | rfl | rfl <;> simp
  unfold cover9CheckS at h
  rw [List.all_eq_true] at h
  have h2 := h tb hm; rw [List.all_eq_true] at h2
  obtain ⟨B, hB, hok⟩ := List.any_eq_true.1 (h2 ts hn)
  simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := hok
  obtain ⟨b1, b2⟩ := sh_bounds (tb + m); obtain ⟨s1, s2⟩ := sh_bounds (ts + m')
  have q1 : ((B.bl : ℚ) : ℝ) ≤ ((β₀ + shLo (tb + m) - eb : ℚ) : ℝ) := by exact_mod_cast o1
  have q2 : ((β₀ + shHi (tb + m) + eb : ℚ) : ℝ) ≤ ((B.bh : ℚ) : ℝ) := by exact_mod_cast o2
  have q3 : ((B.dl : ℚ) : ℝ) ≤ ((d₀ - ed : ℚ) : ℝ) := by exact_mod_cast o3
  have q4 : ((d₀ + ed : ℚ) : ℝ) ≤ ((B.dh : ℚ) : ℝ) := by exact_mod_cast o4
  have q5 : ((B.sl : ℚ) : ℝ) ≤ ((σ₀ + shLo (ts + m') - es : ℚ) : ℝ) := by exact_mod_cast o5
  have q6 : ((σ₀ + shHi (ts + m') + es : ℚ) : ℝ) ≤ ((B.sh : ℚ) : ℝ) := by exact_mod_cast o6
  push_cast at q1 q2 q3 q4 q5 q6 b1 b2 s1 s2
  exact ⟨B, hB, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

def cover9CheckIS (Bs : List IBox) (qb : ℤ) (m : ℤ) (qd qs : ℤ) (m' : ℤ) (eb ed es : ℤ) : Bool :=
  [(-1 : ℤ), 0, 1].all fun tb => [(-1 : ℤ), 0, 1].all fun ts =>
    Bs.any fun B => boxOKI B qb qd qs eb ed es (tb + m) (ts + m')

theorem cover9_of_checkIS {Bs : List IBox} {qb qd qs eb ed es m m' : ℤ}
    (h : cover9CheckIS Bs qb m qd qs m' eb ed es = true) :
    Cover9 (Bs.map IBox.toQ) (((qb / Nsc : ℚ) : ℝ) + m * (2 * Real.pi / 3)) ((qd / Nsc : ℚ) : ℝ)
      (((qs / Nsc : ℚ) : ℝ) + m' * (2 * Real.pi / 3))
      ((eb / Nsc : ℚ) : ℝ) ((ed / Nsc : ℚ) : ℝ) ((es / Nsc : ℚ) : ℝ) := by
  apply cover9_of_checkS
  unfold cover9CheckS cover9CheckIS at *
  rw [List.all_eq_true] at h ⊢
  intro tb htb
  have h2 := h tb htb; rw [List.all_eq_true] at h2 ⊢
  intro ts hts
  obtain ⟨B, hB, hok⟩ := List.any_eq_true.1 (h2 ts hts)
  exact List.any_eq_true.2 ⟨B.toQ, List.mem_map_of_mem hB, boxOK_of_I hok⟩

/-- Range side conditions of `boxCoverMod_relS` for β₀ = qb/N + m·2π/3, σ₀ = qs/N + m'·2π/3. -/
def rangeOKI (qb m qs m' eb es : ℤ) : Bool :=
  decide (-(2 * 3141592) ≤ qb + shLoI m) && decide (qb + shHiI m < 0) &&
  decide (0 ≤ qs + shLoI m') && decide (qs + shHiI m' < 2 * 3141592) &&
  decide (eb < 2 * 3141592) && decide (es < 2 * 3141592)

lemma pi_lo' : (((2 * 3141592 : ℤ) / Nsc : ℚ) : ℝ) ≤ 2 * Real.pi / 3 := by
  have := Real.pi_gt_d6; unfold Nsc; push_cast; linarith

theorem range_of_OKI {qb m qs m' eb es : ℤ} (h : rangeOKI qb m qs m' eb es = true) :
    -(2 * Real.pi / 3) ≤ ((qb / Nsc : ℚ) : ℝ) + m * (2 * Real.pi / 3) ∧
    ((qb / Nsc : ℚ) : ℝ) + m * (2 * Real.pi / 3) < 0 ∧
    0 ≤ ((qs / Nsc : ℚ) : ℝ) + m' * (2 * Real.pi / 3) ∧
    ((qs / Nsc : ℚ) : ℝ) + m' * (2 * Real.pi / 3) < 2 * Real.pi / 3 ∧
    ((eb / Nsc : ℚ) : ℝ) < 2 * Real.pi / 3 ∧ ((es / Nsc : ℚ) : ℝ) < 2 * Real.pi / 3 := by
  simp only [rangeOKI, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := h
  have p := pi_lo'
  obtain ⟨b1, b2⟩ := sh_bounds m; obtain ⟨s1, s2⟩ := sh_bounds m'
  rw [shLo_eq] at b1 s1; rw [shHi_eq] at b2 s2
  have c : ∀ x y : ℤ, x ≤ y → (((x : ℚ) / Nsc : ℚ) : ℝ) ≤ (((y : ℚ) / Nsc : ℚ) : ℝ) := fun x y h => by
    exact_mod_cast div_le_div_N h
  have c' : ∀ x y : ℤ, x < y → (((x : ℚ) / Nsc : ℚ) : ℝ) < (((y : ℚ) / Nsc : ℚ) : ℝ) := fun x y h => by
    have : (x : ℚ) / Nsc < (y : ℚ) / Nsc := by
      unfold Nsc; apply div_lt_div_of_pos_right _ (by norm_num); exact_mod_cast h
    exact_mod_cast this
  have add : ∀ x y : ℤ, (((x + y : ℤ) : ℚ) / Nsc : ℚ) = (x : ℚ) / Nsc + (y : ℚ) / Nsc := fun x y => by
    push_cast; ring
  have k1 := c _ _ o1; have k2 := c' _ _ o2; have k3 := c _ _ o3; have k4 := c' _ _ o4
  have k5 := c' _ _ o5; have k6 := c' _ _ o6
  rw [add] at k1 k2 k3 k4
  have z : (((0 : ℤ) : ℚ) / Nsc : ℚ) = 0 := by simp
  have ng : (((-(2 * 3141592) : ℤ) : ℚ) / Nsc : ℚ) = -(((2 * 3141592 : ℤ) : ℚ) / Nsc) := by push_cast; ring
  rw [ng] at k1; rw [z] at k2 k3
  push_cast at k1 k2 k3 k4 k5 k6 b1 b2 s1 s2 p ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end SphereTriangles.Far.G1
