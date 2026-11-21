/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Geom.Contact
import N5Pilot.Geom.Euler
import Mathlib.Tactic.IntervalCases
/-!
# Link to the Euler-angle model of n5_local

`poseR n x` is the pose of triangle n in the n5_local coordinates x (N fixed; S: `Rz(x0) Ry(x1) Rx(x2)`;
E_m: `K_m Rz Ry Rx K_mᵀ` with angles `x_{3m+3..3m+5}`), and `gEuler k x = (R_j n_k) · (R_i v_k)` is the
incidence function k of model.py (`g_inc`, unnormalized cross normal). `zE x` are the Cayley coordinates
(half-angle map of step 1). Main result `contact_euler`: `contact k (zE x) = gEuler k x` whenever all angles
satisfy `|x_i| < π` and the half-angle weights `1 + ta tb tc` are nonzero.
-/
namespace N5Pilot.Geom
open N5Pilot

noncomputable section
def Rz (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨Real.cos t * v.x - Real.sin t * v.y, Real.sin t * v.x + Real.cos t * v.y, v.z⟩
def Ry (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨Real.cos t * v.x + Real.sin t * v.z, v.y, - Real.sin t * v.x + Real.cos t * v.z⟩
def Rx (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨v.x, Real.cos t * v.y - Real.sin t * v.z, Real.sin t * v.y + Real.cos t * v.z⟩

/-- transpose (= inverse) of `axis n` -/
def axisT (n : ℕ) : V3 ℝ → V3 ℝ := match n with
  | 3 => axis 4
  | 4 => axis 3
  | m => axis m

def poseR (n : ℕ) (x : ℕ → ℝ) (v : V3 ℝ) : V3 ℝ :=
  if n = 0 then v else
    axis n (Rz (x (offTab.getD n 0)) (Ry (x (offTab.getD n 0 + 1)) (Rx (x (offTab.getD n 0 + 2)) (axisT n v))))

def gEuler (k : ℕ) (x : ℕ → ℝ) : ℝ := match inc k with
  | (i, p, j, _, _) => dot (poseR j x (nrm k)) (poseR i x (vtx i p))

def th (x : ℕ → ℝ) (i : ℕ) : ℝ := Real.tan (x i / 2)
/-- Cayley coordinates from Euler angles (step-1 map), triangle by triangle -/
def zE (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  let o := i / 3 * 3
  let ta := th x o; let tb := th x (o + 1); let tc := th x (o + 2)
  let w := 1 + ta * tb * tc
  if i % 3 = 0 then (ta - tb * tc) / w else if i % 3 = 1 then (tb + ta * tc) / w else (tc - ta * tb) / w

lemma s3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3p3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, s3sq]
lemma s3p4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s3sq]; norm_num

/-- ring normalization modulo `√3² = 3` -/
macro "ring3" : tactic => `(tactic| (ring_nf; try (simp only [s3sq, s3p3, s3p4]; ring_nf)))

lemma axis_axisT (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 4) (v : V3 ℝ) : axis n (axisT n v) = v := by
  rcases v with ⟨a, b, c⟩
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp only [axis, axisT, V3.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring3

lemma dot_axis (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 4) (u v : V3 ℝ) : dot (axis n u) (axis n v) = dot u v := by
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp only [axis, dot] <;> ring3

lemma axis_smul (n : ℕ) (c : ℝ) (v : V3 ℝ) : axis n (smul c v) = smul c (axis n v) := by
  rcases n with _ | _ | _ | _ | _ | n <;> simp only [axis, smul, V3.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

/-- conjugation equivariance of the Cayley numerator: `Cnum(K r) = K Cnum(r) Kᵀ` -/
lemma cay_axis (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 4) (r v : V3 ℝ) :
    cayleyNum (axis n r) v = axis n (cayleyNum r (axisT n v)) := by
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp only [cayleyNum, axis, axisT, vadd, smul, dot, cross, V3.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring3

lemma RzT_eq (t : ℝ) (h : |t| < Real.pi) (v : V3 ℝ) : RzT (Real.tan (t / 2)) v = Rz t v := by
  simp only [RzT, Rz, ← cos_half t h, ← sin_half t h]
lemma RyT_eq (t : ℝ) (h : |t| < Real.pi) (v : V3 ℝ) : RyT (Real.tan (t / 2)) v = Ry t v := by
  simp only [RyT, Ry, ← cos_half t h, ← sin_half t h]
lemma RxT_eq (t : ℝ) (h : |t| < Real.pi) (v : V3 ℝ) : RxT (Real.tan (t / 2)) v = Rx t v := by
  simp only [RxT, Rx, ← cos_half t h, ← sin_half t h]

lemma rotC_euler (a b c : ℝ) (ha : |a| < Real.pi) (hb : |b| < Real.pi) (hc : |c| < Real.pi)
    (hw : 1 + Real.tan (a / 2) * Real.tan (b / 2) * Real.tan (c / 2) ≠ 0) (v : V3 ℝ) :
    rotC (eulerCay (Real.tan (a / 2)) (Real.tan (b / 2)) (Real.tan (c / 2))) v = Rz a (Ry b (Rx c v)) := by
  unfold rotC
  rw [cayley_euler _ _ _ hw, RxT_eq c hc, RyT_eq b hb, RzT_eq a ha]
  have hp : 0 < 1 + dot (eulerCay (Real.tan (a / 2)) (Real.tan (b / 2)) (Real.tan (c / 2)))
      (eulerCay (Real.tan (a / 2)) (Real.tan (b / 2)) (Real.tan (c / 2))) := by linarith [dot_self_nonneg (eulerCay (Real.tan (a / 2)) (Real.tan (b / 2)) (Real.tan (c / 2)))]
  generalize Rz a (Ry b (Rx c v)) = U
  generalize 1 + dot (eulerCay (Real.tan (a / 2)) (Real.tan (b / 2)) (Real.tan (c / 2)))
      (eulerCay (Real.tan (a / 2)) (Real.tan (b / 2)) (Real.tan (c / 2))) = D at hp ⊢
  rcases U with ⟨u1, u2, u3⟩
  simp only [smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- angle hypotheses: all angles in (-π, π), all half-angle weights nonzero -/
def AngOK (x : ℕ → ℝ) : Prop :=
  (∀ i < 12, |x i| < Real.pi) ∧ ∀ o ∈ [0, 3, 6, 9], 1 + th x o * th x (o + 1) * th x (o + 2) ≠ 0

lemma rvec_zE (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 4) (x : ℕ → ℝ) :
    rvec n (zE x) = axis n (eulerCay (th x (offTab.getD n 0)) (th x (offTab.getD n 0 + 1)) (th x (offTab.getD n 0 + 2))) := by
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp [rvec, zE, eulerCay, offTab]

lemma rotC_pose (n : ℕ) (hn : n ≤ 4) (x : ℕ → ℝ) (hx : AngOK x) (v : V3 ℝ) :
    rotC (rvec n (zE x)) v = poseR n x v := by
  obtain ⟨ha, hw⟩ := hx
  by_cases h0 : n = 0
  · subst h0
    simp [rotC, rvec, axis, poseR, cayleyNum, dot, smul, vadd, cross]
  · have hn' : 1 ≤ n ∧ n ≤ 4 := ⟨Nat.one_le_iff_ne_zero.mpr h0, hn⟩
    have ho : offTab.getD n 0 + 2 < 12 ∧ offTab.getD n 0 ∈ [0, 3, 6, 9] := by
      obtain ⟨h1, h2⟩ := hn'; interval_cases n <;> simp [offTab]
    set o := offTab.getD n 0
    rw [rvec_zE n hn' x, poseR, if_neg h0]
    unfold rotC
    rw [cay_axis n hn', dot_axis n hn', ← axis_smul]
    congr 1
    have := rotC_euler (x o) (x (o + 1)) (x (o + 2)) (ha _ (by omega)) (ha _ (by omega)) (ha _ (by omega))
      (hw o ho.2) (axisT n v)
    unfold rotC at this; exact this

/-- **Euler link.** For angles in (-π, π) with nonzero half-angle weights, the contact function in Cayley
coordinates at `z = zE x` equals the n5_local incidence function in Euler coordinates. -/
theorem contact_euler (k : ℕ) (hk : k < 12) (x : ℕ → ℝ) (hx : AngOK x) : contact k (zE x) = gEuler k x := by
  have hi : ∀ k < 12, (inc k).1 ≤ 4 ∧ (inc k).2.2.1 ≤ 4 := by
    intro k hk; interval_cases k <;> simp [inc, incTab]
  unfold contact gEuler
  obtain ⟨h1, h2⟩ := hi k hk
  rcases e : inc k with ⟨i, p, j, a, σ⟩
  rw [e] at h1 h2
  simp only at h1 h2 ⊢
  rw [rotC_pose j h2 x hx, rotC_pose i h1 x hx]
end

end N5Pilot.Geom
