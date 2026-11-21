/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Loc.Final
import N5Pilot.Seam
/-!
# Loc.Glue: from the 2.65° cube to `x = 0`

`x_zero_of_cube`: if all twelve n5_local Euler coordinates lie in the cube `|x i| ≤ rad_2p65deg_ub` (= 0.04625123,
the cube of the old local certificate) and all twelve incidence inequalities `gEuler k x ≥ 0` hold, then `x i = 0`
for all `i < 12`.  This replaces the old local certificate's Taylor/hub input by exact polynomial reasoning:
1. half-angle tangents: `|x| ≤ 2.651°` gives `|tan(x/2)| ≤ 0.02315` (`Step1.tan_half_le`);
2. Cayley coordinates `z = zE x`: `|z_i| ≤ (U + U²)/(1 - U³) ≤ 0.0237` and all three weights `1 + abc > 0`
   (so `AngOK x`, and `contact k (zE x) = gEuler k x ≥ 0` by `contact_euler`);
3. scaled coordinates `y = z / RHO` meet the local box `|y_i|·rhoNum_i ≤ 237` and `evp (gC k) y ≥ 0`, so the exact
   kernel-checked certificate `Loc.zero_of_local` gives `y = 0`, i.e. `z = 0`;
4. `z = 0` with small tangents forces all tangents to vanish, hence `x = 0`.
-/
namespace N5Pilot.Loc
open N5Pilot N5Pilot.Geom N5Pilot.Step1 N5Pilot.Seam

noncomputable section

lemma tri_small (a b c : ℝ) (ha : |a| ≤ 2315 / 100000) (hb : |b| ≤ 2315 / 100000) (hc : |c| ≤ 2315 / 100000) :
    0 < 1 + a * b * c ∧ |(a - b * c) / (1 + a * b * c)| ≤ 237 / 10000 ∧
    |(b + a * c) / (1 + a * b * c)| ≤ 237 / 10000 ∧ |(c - a * b) / (1 + a * b * c)| ≤ 237 / 10000 := by
  have m2 : ∀ u v : ℝ, |u| ≤ 2315 / 100000 → |v| ≤ 2315 / 100000 →
      |u * v| ≤ 2315 / 100000 * (2315 / 100000) := fun u v hu hv => by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) (by norm_num)
  have hbc := m2 b c hb hc; have hac := m2 a c ha hc; have hab := m2 a b ha hb
  have habc : |a * b * c| ≤ 2315 / 100000 * (2315 / 100000) * (2315 / 100000) := by
    rw [abs_mul]; exact mul_le_mul hab hc (abs_nonneg _) (by norm_num)
  have hw : 1 - 2315 / 100000 * (2315 / 100000) * (2315 / 100000) ≤ 1 + a * b * c := by
    linarith [neg_abs_le (a * b * c)]
  have hw0 : 0 < 1 + a * b * c := by linarith
  have key : ∀ N : ℝ, |N| ≤ 2315 / 100000 + 2315 / 100000 * (2315 / 100000) →
      |N / (1 + a * b * c)| ≤ 237 / 10000 := by
    intro N hN; rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0]; linarith
  have tri : ∀ u v : ℝ, |u| ≤ 2315 / 100000 → |v| ≤ 2315 / 100000 * (2315 / 100000) →
      |u + v| ≤ 2315 / 100000 + 2315 / 100000 * (2315 / 100000) := fun u v hu hv =>
    (abs_add_le u v).trans (add_le_add hu hv)
  refine ⟨hw0, key _ ?_, key _ ?_, key _ ?_⟩
  · have := tri a (-(b * c)) ha (by rwa [abs_neg]); rwa [← sub_eq_add_neg] at this
  · exact tri b (a * c) hb hac
  · have := tri c (-(a * b)) hc (by rwa [abs_neg]); rwa [← sub_eq_add_neg] at this

lemma tri_zero (a b c : ℝ) (hb : |b| ≤ 2315 / 100000) (hw : 0 < 1 + a * b * c)
    (h0 : (a - b * c) / (1 + a * b * c) = 0) (h1 : (b + a * c) / (1 + a * b * c) = 0)
    (h2 : (c - a * b) / (1 + a * b * c) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [div_eq_zero_iff] at h0 h1 h2
  have e0 := h0.resolve_right hw.ne'; have e1 := h1.resolve_right hw.ne'; have e2 := h2.resolve_right hw.ne'
  have hb2 : b ^ 2 < 1 := by
    have : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
    rw [this]; nlinarith [abs_nonneg b]
  have ha : a * (1 - b ^ 2) = 0 := by linear_combination e0 + b * e2
  have a0 : a = 0 := (mul_eq_zero.mp ha).resolve_right (by linarith)
  subst a0
  have c0 : c = 0 := by linear_combination e2
  subst c0
  exact ⟨rfl, by linear_combination e1, rfl⟩

lemma tan_half_zero (t : ℝ) (h : |t| ≤ rad_2p65deg_ub) (h0 : Real.tan (t / 2) = 0) : t = 0 := by
  have hp := Real.pi_gt_three
  have hm : t / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    unfold rad_2p65deg_ub at h; rw [abs_le] at h; constructor <;> linarith
  have hz : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by constructor <;> linarith
  have := Real.strictMonoOn_tan.injOn hm hz (by rw [h0, Real.tan_zero])
  linarith

lemma scale_box (z r : ℝ) (hr : 0 < r) (hz : |z| ≤ 237 / 10000) : |z / (r / 10000)| * r ≤ 237 := by
  have e : |z / (r / 10000)| * r = 10000 * |z| := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < r / 10000)]; field_simp
  rw [e]; linarith

lemma tan_cube (t : ℝ) (h : |t| ≤ rad_2p65deg_ub) : |Real.tan (t / 2)| ≤ 2315 / 100000 :=
  tan_half_le t (2651 / 1000) _ (by norm_num)
    (by unfold deg; unfold rad_2p65deg_ub at h; linarith [Real.pi_gt_d6]) (by norm_num) (by norm_num)

lemma RHO_pos (j : ℕ) : 0 < RHO j := by
  by_cases hj : j < 12
  · interval_cases j <;> simp only [RHO, rhoNum, List.getD_cons_zero, List.getD_cons_succ] <;> norm_num
  · rw [RHO, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rhoNum]; omega)]; norm_num

/-- **From the 2.65° cube to `x = 0`** (exact; no Taylor or hub input). -/
theorem x_zero_of_cube (x : ℕ → ℝ) (hcube : ∀ i < 12, |x i| ≤ rad_2p65deg_ub)
    (hg : ∀ k < 12, 0 ≤ gEuler k x) : ∀ i < 12, x i = 0 := by
  have ht : ∀ i < 12, |th x i| ≤ 2315 / 100000 := fun i hi => tan_cube _ (hcube i hi)
  have tri : ∀ o ∈ [0, 3, 6, 9], 0 < 1 + th x o * th x (o + 1) * th x (o + 2) ∧ |zE x o| ≤ 237 / 10000 ∧
      |zE x (o + 1)| ≤ 237 / 10000 ∧ |zE x (o + 2)| ≤ 237 / 10000 := by
    intro o ho
    have hmod : o % 3 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl | rfl <;> rfl
    have ho12 : o + 2 < 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    obtain ⟨z0, z1, z2⟩ := zE_tri x o hmod
    obtain ⟨w, b0, b1, b2⟩ := tri_small _ _ _ (ht o (by omega)) (ht (o + 1) (by omega)) (ht (o + 2) ho12)
    exact ⟨w, by rw [z0]; exact b0, by rw [z1]; exact b1, by rw [z2]; exact b2⟩
  have hz : ∀ i < 12, |zE x i| ≤ 237 / 10000 := by
    intro i hi
    interval_cases i <;>
    first
    | exact (tri 0 (by simp)).2.1 | exact (tri 0 (by simp)).2.2.1 | exact (tri 0 (by simp)).2.2.2
    | exact (tri 3 (by simp)).2.1 | exact (tri 3 (by simp)).2.2.1 | exact (tri 3 (by simp)).2.2.2
    | exact (tri 6 (by simp)).2.1 | exact (tri 6 (by simp)).2.2.1 | exact (tri 6 (by simp)).2.2.2
    | exact (tri 9 (by simp)).2.1 | exact (tri 9 (by simp)).2.2.1 | exact (tri 9 (by simp)).2.2.2
  have hang : AngOK x := ⟨fun i hi => lt_of_le_of_lt (hcube i hi)
    (by unfold rad_2p65deg_ub; linarith [Real.pi_gt_three]), fun o ho => (tri o ho).1.ne'⟩
  -- scaled coordinates
  have hRr : ∀ i < 12, RHO i =
      (([1710, 613, 614, 588, 587, 1215, 588, 587, 1215, 588, 587, 1215].getD i 0 : ℕ) : ℝ) / 10000 := by
    intro i hi; interval_cases i <;> simp [RHO, rhoNum]
  have hrpos : ∀ i < 12,
      (0 : ℝ) < (([1710, 613, 614, 588, 587, 1215, 588, 587, 1215, 588, 587, 1215].getD i 0 : ℕ) : ℝ) := by
    intro i hi; interval_cases i <;> simp
  have hzy : (fun i => RHO i * (zE x i / RHO i)) = zE x := by
    funext i; field_simp [(RHO_pos i).ne']
  have hy := zero_of_local (fun i => zE x i / RHO i)
    (fun i hi => by
      show |zE x i / RHO i| * _ ≤ 237
      rw [hRr i hi]; exact scale_box _ _ (hrpos i hi) (hz i hi))
    (fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi12 : i < 12 := by simpa [Common.gsC] using hi
      have hgd : Common.gsC.getD i [] = Common.gsC[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hh : 0 ≤ evp (Common.gsC.getD i []) (fun i => zE x i / RHO i) := by
        refine (gC_nonneg_iff i hi12 _).mpr ?_
        rw [hzy, contact_euler i hi12 x hang]; exact hg i hi12
      rw [hgd] at hh; exact hh)
  have hz0 : ∀ i < 12, zE x i = 0 := fun i hi => by
    have := hy i hi
    simp only [div_eq_zero_iff] at this
    exact this.resolve_right (RHO_pos i).ne'
  have tz : ∀ o ∈ [0, 3, 6, 9], th x o = 0 ∧ th x (o + 1) = 0 ∧ th x (o + 2) = 0 := by
    intro o ho
    have hmod : o % 3 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl | rfl <;> rfl
    have ho12 : o + 2 < 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    obtain ⟨z0, z1, z2⟩ := zE_tri x o hmod
    exact tri_zero _ _ _ (ht (o + 1) (by omega)) (tri o ho).1
      (by rw [← z0]; exact hz0 o (by omega)) (by rw [← z1]; exact hz0 (o + 1) (by omega))
      (by rw [← z2]; exact hz0 (o + 2) ho12)
  have hth : ∀ i < 12, th x i = 0 := by
    intro i hi
    interval_cases i <;>
    first
    | exact (tz 0 (by simp)).1 | exact (tz 0 (by simp)).2.1 | exact (tz 0 (by simp)).2.2
    | exact (tz 3 (by simp)).1 | exact (tz 3 (by simp)).2.1 | exact (tz 3 (by simp)).2.2
    | exact (tz 6 (by simp)).1 | exact (tz 6 (by simp)).2.1 | exact (tz 6 (by simp)).2.2
    | exact (tz 9 (by simp)).1 | exact (tz 9 (by simp)).2.1 | exact (tz 9 (by simp)).2.2
  intro i hi
  exact tan_half_zero _ (hcube i hi) (hth i hi)

end
#print axioms x_zero_of_cube
end N5Pilot.Loc
