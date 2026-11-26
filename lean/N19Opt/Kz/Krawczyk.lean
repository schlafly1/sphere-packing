/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  A Krawczyk-type existence theorem: if `F` has slope matrices `Jm` on the box `|z - m|∞ ≤ r`, the
  preconditioned map `z ↦ z - C F z` contracts with factor `κ < 1` and maps the box into itself, and
  `C` is injective, then `F` has a zero in the box. Proof: Banach's fixed point theorem for
  `y ↦ clamp y - C F (clamp y)` on `Fin N → ℝ` (sup metric).
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Finset

noncomputable section

/-- The box `|z i - m i| ≤ r` for `i < N`. -/
def boxR (N : ℕ) (m : ℕ → ℝ) (r : ℝ) (z : ℕ → ℝ) : Prop := ∀ i < N, |z i - m i| ≤ r

def clampR (m : ℕ → ℝ) (r : ℝ) (i : ℕ) (t : ℝ) : ℝ := max (m i - r) (min (m i + r) t)

lemma clamp_mem {m : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (i : ℕ) (t : ℝ) : |clampR m r i t - m i| ≤ r := by
  unfold clampR; rw [abs_le]
  constructor
  · have := le_max_left (m i - r) (min (m i + r) t); linarith
  · apply sub_le_iff_le_add.2; rw [add_comm]
    exact max_le (by linarith) (min_le_left _ _)

lemma clamp_lip (m : ℕ → ℝ) (r : ℝ) (i : ℕ) (s t : ℝ) :
    |clampR m r i s - clampR m r i t| ≤ |s - t| := by
  unfold clampR
  have h1 := abs_max_sub_max_le_max (m i - r) (min (m i + r) s) (m i - r) (min (m i + r) t)
  have h2 := abs_min_sub_min_le_max (m i + r) s (m i + r) t
  simp only [sub_self, abs_zero] at h1 h2
  have h3 : max 0 |s - t| = |s - t| := max_eq_right (abs_nonneg _)
  rw [h3] at h2
  have h4 : max 0 |min (m i + r) s - min (m i + r) t| = |min (m i + r) s - min (m i + r) t| :=
    max_eq_right (abs_nonneg _)
  rw [h4] at h1
  linarith

lemma clamp_id {m : ℕ → ℝ} {r : ℝ} {i : ℕ} {t : ℝ} (h : |t - m i| ≤ r) : clampR m r i t = t := by
  unfold clampR; rw [abs_le] at h
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Row-sum bound turned into a Lipschitz-type estimate. -/
lemma row_bound (N : ℕ) (K : ℕ → ℝ) (d : ℕ → ℝ) (κ D : ℝ) (hK : ∑ c ∈ range N, |K c| ≤ κ)
    (hd : ∀ c < N, |d c| ≤ D) (hD : 0 ≤ D) : |∑ c ∈ range N, K c * d c| ≤ κ * D := by
  calc |∑ c ∈ range N, K c * d c| ≤ ∑ c ∈ range N, |K c * d c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ range N, |K c| * D := by
        refine sum_le_sum fun c hc => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd c (mem_range.1 hc)) (abs_nonneg _)
    _ = (∑ c ∈ range N, |K c|) * D := by rw [sum_mul]
    _ ≤ κ * D := mul_le_mul_of_nonneg_right hK hD

/-- Linear identity behind both estimates. -/
lemma pre_ident (N : ℕ) (C : ℕ → ℕ → ℝ) (Jm : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) (Fa Fb : ℕ → ℝ)
    (hF : ∀ k < N, Fa k - Fb k = ∑ c ∈ range N, Jm k c * (a c - b c)) (i : ℕ) (hi : i < N) :
    (a i - ∑ k ∈ range N, C i k * Fa k) - (b i - ∑ k ∈ range N, C i k * Fb k) =
      ∑ c ∈ range N, ((if i = c then 1 else 0) - ∑ k ∈ range N, C i k * Jm k c) * (a c - b c) := by
  have e1 : ∑ k ∈ range N, C i k * Fa k - ∑ k ∈ range N, C i k * Fb k =
      ∑ c ∈ range N, (∑ k ∈ range N, C i k * Jm k c) * (a c - b c) := by
    rw [← sum_sub_distrib]
    rw [sum_congr rfl fun k hk => by rw [← mul_sub, hF k (mem_range.1 hk), mul_sum]]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun k _ => ?_; ring
  have e2 : a i - b i = ∑ c ∈ range N, (if i = c then (1 : ℝ) else 0) * (a c - b c) := by
    simp [sum_ite_eq, hi]
  simp only [sub_mul, sum_sub_distrib]
  rw [← e1, ← e2]; ring

theorem krawczyk (N : ℕ) (F : (ℕ → ℝ) → ℕ → ℝ) (Jm : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℕ → ℝ)
    (m : ℕ → ℝ) (r κ : ℝ) (C : ℕ → ℕ → ℝ) (hr : 0 ≤ r) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hF : ∀ z z', boxR N m r z → boxR N m r z' → ∀ i < N,
      F z i - F z' i = ∑ c ∈ range N, Jm z z' i c * (z c - z' c))
    (hK : ∀ z z', boxR N m r z → boxR N m r z' → ∀ i < N,
      ∑ c ∈ range N, |(if i = c then 1 else 0) - ∑ k ∈ range N, C i k * Jm z z' k c| ≤ κ)
    (hm : ∀ i < N, |∑ k ∈ range N, C i k * F m k| + κ * r ≤ r)
    (hinj : ∀ x : ℕ → ℝ, (∀ i < N, ∑ k ∈ range N, C i k * x k = 0) → ∀ k < N, x k = 0) :
    ∃ z, boxR N m r z ∧ ∀ i < N, F z i = 0 := by
  let ext : (Fin N → ℝ) → ℕ → ℝ := fun y i => if h : i < N then clampR m r i (y ⟨i, h⟩) else m i
  have hext : ∀ y, boxR N m r (ext y) := by
    intro y i hi; simp only [ext, dif_pos hi]; exact clamp_mem hr i _
  have hbm : boxR N m r m := by intro i _; simp [hr]
  let T : (Fin N → ℝ) → (Fin N → ℝ) := fun y i => ext y i - ∑ k ∈ range N, C i k * F (ext y) k
  -- contraction
  have hlip : ∀ y y', dist (T y) (T y') ≤ κ * dist y y' := by
    intro y y'
    refine (dist_pi_le_iff (mul_nonneg hκ0 dist_nonneg)).2 fun i => ?_
    rw [Real.dist_eq]
    have e := pre_ident N C (Jm (ext y) (ext y')) (ext y) (ext y') (F (ext y)) (F (ext y'))
      (hF _ _ (hext y) (hext y')) i i.isLt
    simp only [T]; rw [e]
    refine row_bound N _ _ κ _ (hK _ _ (hext y) (hext y') i i.isLt) (fun c hc => ?_) dist_nonneg
    simp only [ext, dif_pos hc]
    exact (clamp_lip m r c _ _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist y y' ⟨c, hc⟩)
  have hcon : ContractingWith ⟨κ, hκ0⟩ T :=
    ⟨by exact_mod_cast hκ1, LipschitzWith.of_dist_le_mul fun y y' => hlip y y'⟩
  obtain ⟨y, hy⟩ : ∃ y, T y = y := ⟨_, hcon.fixedPoint_isFixedPt⟩
  -- T maps into the box
  have hTbox : ∀ y' (i : Fin N), |T y' i - m i| ≤ r := by
    intro y' i
    have e := pre_ident N C (Jm (ext y') m) (ext y') m (F (ext y')) (F m)
      (hF _ _ (hext y') hbm) i i.isLt
    have e' : T y' i - m i = ((ext y' i - ∑ k ∈ range N, C i k * F (ext y') k) -
        (m i - ∑ k ∈ range N, C i k * F m k)) - ∑ k ∈ range N, C i k * F m k := by simp only [T]; ring
    rw [e', e]
    have h1 := row_bound N _ (fun c => ext y' c - m c) κ r (hK _ _ (hext y') hbm i i.isLt)
      (fun c hc => hext y' c hc) hr
    have h2 := hm i i.isLt
    calc _ ≤ |∑ c ∈ range N, ((if (i : ℕ) = c then 1 else 0) - ∑ k ∈ range N, C i k * Jm (ext y') m k c) *
          (ext y' c - m c)| + |∑ k ∈ range N, C i k * F m k| := abs_sub _ _
      _ ≤ κ * r + |∑ k ∈ range N, C i k * F m k| := by linarith
      _ ≤ r := by linarith
  have hyb : ∀ i : Fin N, |y i - m i| ≤ r := fun i => by rw [← hy]; exact hTbox y i
  have hexty : ∀ i : Fin N, ext y i = y i := fun i => by
    simp only [ext, dif_pos i.isLt]; exact clamp_id (hyb i)
  refine ⟨ext y, hext y, hinj _ fun i hi => ?_⟩
  have := congrFun hy ⟨i, hi⟩
  simp only [T] at this
  have h2 := hexty ⟨i, hi⟩
  simp only at h2
  linarith

/-- Injectivity of `C` from an approximate left inverse `P`. -/
lemma inj_of_left (N : ℕ) (C P : ℕ → ℕ → ℝ) (κ : ℝ) (hκ : κ < 1)
    (hP : ∀ i < N, ∑ c ∈ range N, |(if i = c then 1 else 0) - ∑ k ∈ range N, P i k * C k c| ≤ κ)
    (x : ℕ → ℝ) (hx : ∀ i < N, ∑ k ∈ range N, C i k * x k = 0) : ∀ k < N, x k = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨k0, hk0, hx0⟩ := hne
  have hne' : (range N).Nonempty := ⟨k0, mem_range.2 hk0⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (range N) (fun c => |x c|) hne'
  have hD : 0 < |x j| := lt_of_lt_of_le (abs_pos.2 hx0) (hjmax k0 (mem_range.2 hk0))
  have e : x j = ∑ c ∈ range N, ((if j = c then 1 else 0) - ∑ k ∈ range N, P j k * C k c) * x c := by
    have h0 : ∑ k ∈ range N, P j k * ∑ c ∈ range N, C k c * x c = 0 := by
      rw [sum_eq_zero]; intro k hk; rw [hx k (mem_range.1 hk), mul_zero]
    have h1 : ∑ k ∈ range N, P j k * ∑ c ∈ range N, C k c * x c =
        ∑ c ∈ range N, (∑ k ∈ range N, P j k * C k c) * x c := by
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_; rw [sum_mul]; refine sum_congr rfl fun k _ => ?_; ring
    simp only [sub_mul, sum_sub_distrib]
    rw [← h1, h0]; simp [sum_ite_eq, mem_range.1 hj]
  have hb := row_bound N _ x κ |x j| (hP j (mem_range.1 hj)) (fun c hc => hjmax c (mem_range.2 hc))
    (abs_nonneg _)
  rw [← e] at hb
  nlinarith

/-- Injectivity of `C` from `‖I - C A‖ < 1` (via determinants). -/
lemma inj_of_right (N : ℕ) (C A : ℕ → ℕ → ℝ) (κ : ℝ) (hκ : κ < 1)
    (hA : ∀ i < N, ∑ c ∈ range N, |(if i = c then 1 else 0) - ∑ k ∈ range N, C i k * A k c| ≤ κ)
    (x : ℕ → ℝ) (hx : ∀ i < N, ∑ k ∈ range N, C i k * x k = 0) : ∀ k < N, x k = 0 := by
  let M : ℕ → ℕ → ℝ := fun i c => ∑ k ∈ range N, C i k * A k c
  have hM : ∀ y : ℕ → ℝ, (∀ i < N, ∑ c ∈ range N, M i c * y c = 0) → ∀ k < N, y k = 0 := by
    intro y hy
    refine inj_of_left N M (fun i k => if i = k then 1 else 0) κ hκ (fun i hi => ?_) y hy
    have e : ∀ c, ∑ k ∈ range N, (if i = k then (1 : ℝ) else 0) * M k c = M i c := by
      intro c; simp [ite_mul, sum_ite_eq, hi]
    simp only [e]; exact hA i hi
  let Cm : Matrix (Fin N) (Fin N) ℝ := fun i k => C i k
  let Am : Matrix (Fin N) (Fin N) ℝ := fun i k => A i k
  have hfin : ∀ (f : ℕ → ℝ), ∑ k ∈ range N, f k = ∑ k : Fin N, f k := fun f =>
    (Fin.sum_univ_eq_sum_range f N).symm
  have hinjM : Function.Injective (Cm * Am).mulVec := by
    intro v v' hvv
    have hz : (Cm * Am).mulVec (v - v') = 0 := by rw [Matrix.mulVec_sub, hvv, sub_self]
    let y : ℕ → ℝ := fun c => if h : c < N then (v - v') ⟨c, h⟩ else 0
    have hy := hM y (fun i hi => by
      have := congrFun hz ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.zero_apply] at this
      rw [hfin]; simp only [M, y, Fin.is_lt, dif_pos, Fin.eta]
      rw [← this]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [hfin, Finset.sum_mul])
    funext c; have := hy c c.isLt; simp only [y, dif_pos c.isLt, Fin.eta, Pi.sub_apply] at this
    linarith
  have hu : IsUnit (Cm * Am) := (Matrix.mulVec_injective_iff_isUnit).1 hinjM
  have hdet : IsUnit Cm.det := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu; exact isUnit_of_mul_isUnit_left hu
  have hinjC : Function.Injective Cm.mulVec :=
    (Matrix.mulVec_injective_iff_isUnit).2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet)
  let xv : Fin N → ℝ := fun k => x k
  have h0 : Cm.mulVec xv = 0 := by
    funext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Cm, xv]
    rw [← hfin (fun k => C i k * x k)]; exact hx i i.isLt
  have := hinjC (h0.trans (Matrix.mulVec_zero Cm).symm)
  intro k hk; exact congrFun this ⟨k, hk⟩

/-- `krawczyk` with the injectivity of `C` derived from the contraction bound at `(m, m)`. -/
theorem krawczyk' (N : ℕ) (F : (ℕ → ℝ) → ℕ → ℝ) (Jm : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℕ → ℝ)
    (m : ℕ → ℝ) (r κ : ℝ) (C : ℕ → ℕ → ℝ) (hr : 0 ≤ r) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hF : ∀ z z', boxR N m r z → boxR N m r z' → ∀ i < N,
      F z i - F z' i = ∑ c ∈ range N, Jm z z' i c * (z c - z' c))
    (hK : ∀ z z', boxR N m r z → boxR N m r z' → ∀ i < N,
      ∑ c ∈ range N, |(if i = c then 1 else 0) - ∑ k ∈ range N, C i k * Jm z z' k c| ≤ κ)
    (hm : ∀ i < N, |∑ k ∈ range N, C i k * F m k| + κ * r ≤ r) :
    ∃ z, boxR N m r z ∧ ∀ i < N, F z i = 0 := by
  have hbm : boxR N m r m := by intro i _; simp [hr]
  exact krawczyk N F Jm m r κ C hr hκ0 hκ1 hF hK hm
    (inj_of_right N C (Jm m m) κ hκ1 (hK m m hbm hbm))

end

end Kz
end N19Opt
end SphereTriangles
