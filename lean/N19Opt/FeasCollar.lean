/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The explicit feasible packing lies in the collar: `InNbhd wF`, `ConfigDisjoint uFeas wF`.
  `wF i = v_i / s_i` from the Cayley quaternions `sv i = (s_i, v_i)` of `FCData.lean`.
-/
module

public import N19Opt.FCData
public meta import N19Opt.FCData

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace FC

open Real

noncomputable section

/-- Size parameter of the feasible packing: `refv uFeas k` is proportional to its reference vertex. -/
def uFeas : ℝ := (fB : ℝ) / (fA - fB)

/-- Cayley coordinates of the feasible packing. -/
def wF (i : Fin 19) : Vec3 := fun m => (sv i m.succ : ℝ) / sv i 0

lemma fAB_pos : (0 : ℝ) < fA - fB := by exact_mod_cast chk_pos.2

lemma sv0_pos (i : Fin 19) : (0 : ℝ) < sv i 0 := by exact_mod_cast (chk_pos.1 i).1

lemma qapply_div (s b c d : ℝ) (hs : s ≠ 0) (z : Vec3) :
    qapply 1 (b / s) (c / s) (d / s) z = fun m => qapply s b c d z m / s ^ 2 := by
  funext m; fin_cases m <;> simp [qapply] <;> field_simp

lemma qapply_comp (a b c d e f g h : ℝ) (z : Vec3) :
    qapply a b c d (qapply e f g h z) =
      qapply (a*e - b*f - c*g - d*h) (a*f + b*e + c*h - d*g) (a*g - b*h + c*e + d*f)
        (a*h + b*g - c*f + d*e) z := by
  funext m; fin_cases m <;> simp [qapply] <;> ring

lemma qapply_smul (t a b c d : ℝ) (z : Vec3) :
    qapply (t * a) (t * b) (t * c) (t * d) z = fun m => t ^ 2 * qapply a b c d z m := by
  funext m; fin_cases m <;> simp [qapply] <;> ring

lemma qapply_lin (a b c d r : ℝ) (z : Vec3) :
    qapply a b c d (fun m => r * z m) = fun m => r * qapply a b c d z m := by
  funext m; fin_cases m <;> simp [qapply] <;> ring

lemma qapply_cast (q : Fin 4 → ℤ) (x : Fin 3 → ℤ) :
    qapply (q 0 : ℝ) (q 1) (q 2) (q 3) (fun m => (x m : ℝ)) = fun m => (qapI q x m : ℝ) := by
  funext m; fin_cases m <;> simp [qapply, qapI]

lemma refv_uFeas (k : Fin 3) : refv uFeas k = fun m => (1 / ((fA : ℝ) - fB)) * (refI k m : ℝ) := by
  have h := fAB_pos.ne'
  funext m
  by_cases hm : m = k
  · simp [refv, refI, hm, uFeas]; field_simp; ring
  · simp [refv, refI, hm, uFeas]; field_simp

/-- The vertices of the feasible packing are positive multiples of the integer vectors `NI`. -/
lemma vert_eq (i : Fin 19) (k : Fin 3) :
    vert uFeas wF i k =
      fun m => ((Mq i : ℝ) ^ 2 / ((sv i 0 : ℝ) ^ 2 * ((fA : ℝ) - fB))) * (NI i k m : ℝ) := by
  have hs := (sv0_pos i).ne'
  obtain ⟨h0, h1, h2, h3⟩ := chk_mul i
  have e0 : (sv i 0 : ℝ) * quat i 0 - (sv i 1 : ℝ) * quat i 1 - (sv i 2 : ℝ) * quat i 2 -
      (sv i 3 : ℝ) * quat i 3 = (Mq i : ℝ) * qp i 0 := by exact_mod_cast h0
  have e1 : (sv i 0 : ℝ) * quat i 1 + (sv i 1 : ℝ) * quat i 0 + (sv i 2 : ℝ) * quat i 3 -
      (sv i 3 : ℝ) * quat i 2 = (Mq i : ℝ) * qp i 1 := by exact_mod_cast h1
  have e2 : (sv i 0 : ℝ) * quat i 2 - (sv i 1 : ℝ) * quat i 3 + (sv i 2 : ℝ) * quat i 0 +
      (sv i 3 : ℝ) * quat i 1 = (Mq i : ℝ) * qp i 2 := by exact_mod_cast h2
  have e3 : (sv i 0 : ℝ) * quat i 3 + (sv i 1 : ℝ) * quat i 2 - (sv i 2 : ℝ) * quat i 1 +
      (sv i 3 : ℝ) * quat i 0 = (Mq i : ℝ) * qp i 3 := by exact_mod_cast h3
  have hv : vert uFeas wF i k = qapply 1 ((sv i 1 : ℝ) / sv i 0) ((sv i 2 : ℝ) / sv i 0)
      ((sv i 3 : ℝ) / sv i 0) (qapply (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refv uFeas k)) :=
    rfl
  rw [hv, qapply_div _ _ _ _ hs, qapply_comp, e0, e1, e2, e3, qapply_smul, refv_uFeas, qapply_lin]
  rw [qapply_cast]
  funext m
  rw [chk_N i k m]
  field_simp

/-- Positive rescaling of all three directions does not change the open cone. -/
lemma coneInt_smul (c : ℝ) (hc : 0 < c) (P : Fin 3 → Vec3) :
    coneInt (fun k => fun m => c * P k m) = coneInt P := by
  ext x
  simp only [coneInt, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  have e : dot (cross (fun m => c * P (k + 1) m) (fun m => c * P (k + 2) m)) x =
      c ^ 2 * dot (cross (P (k + 1)) (P (k + 2))) x := by
    simp [dot, cross]; ring
  rw [e]
  have hp : 0 < c ^ 2 := by positivity
  constructor
  · intro h; exact pos_of_mul_pos_right h hp.le
  · intro h; exact mul_pos hp h

/-- Real vector of an integer vector. -/
def Wz (x : Fin 3 → ℤ) : Vec3 := fun m => (x m : ℝ)

lemma dot_Wz (a b : Fin 3 → ℤ) : dot (Wz a) (Wz b) = (dotZ a b : ℝ) := by
  simp [dot, Wz, dotZ]

lemma det_Wz (a b c : Fin 3 → ℤ) : det3 (Wz a) (Wz b) (Wz c) = (dotZ (crossZ a b) c : ℝ) := by
  simp [det3, dot, cross, Wz, dotZ, crossZ]

/-- A plane through the origin with normal `n`: positive on the vertices gives positive on the cone. -/
lemma dot_pos_of_coneInt (P : Fin 3 → Vec3) (hdet : 0 < det3 (P 0) (P 1) (P 2)) (n : Vec3)
    (hn : ∀ k, 0 < dot n (P k)) {x : Vec3} (hx : x ∈ coneInt P) : 0 < dot n x := by
  have hid := cramer3_identity (P 0) (P 1) (P 2) n x
  have t0 : 0 < dot (cross (P 1) (P 2)) x := hx.2 0
  have t1 : 0 < dot (cross (P 2) (P 0)) x := hx.2 1
  have t2 : 0 < dot (cross (P 0) (P 1)) x := hx.2 2
  have : 0 < det3 (P 0) (P 1) (P 2) * dot n x := by
    rw [hid]
    have := mul_pos t0 (hn 0); have := mul_pos t1 (hn 1); have := mul_pos t2 (hn 2); linarith
  exact pos_of_mul_pos_right this hdet.le

lemma dot_neg_of_coneInt (P : Fin 3 → Vec3) (hdet : 0 < det3 (P 0) (P 1) (P 2)) (n : Vec3)
    (hn : ∀ k, dot n (P k) < 0) {x : Vec3} (hx : x ∈ coneInt P) : dot n x < 0 := by
  have h := dot_pos_of_coneInt P hdet (fun m => -n m) (fun k => by
    have := hn k; simp only [dot] at this ⊢; linarith) hx
  simp only [dot] at h ⊢; linarith

lemma coneInt_vert (i : Fin 19) : coneInt (vert uFeas wF i) = coneInt (fun k => Wz (NI i k)) := by
  have hc : 0 < (Mq i : ℝ) ^ 2 / ((sv i 0 : ℝ) ^ 2 * ((fA : ℝ) - fB)) := by
    have := (chk_pos.1 i).2
    have hM : (0 : ℝ) < Mq i := by exact_mod_cast this
    have := sv0_pos i; have := fAB_pos; positivity
  have : vert uFeas wF i = fun k => fun m =>
      ((Mq i : ℝ) ^ 2 / ((sv i 0 : ℝ) ^ 2 * ((fA : ℝ) - fB))) * Wz (NI i k) m := by
    funext k; rw [vert_eq]; simp only [Wz]
  rw [this, coneInt_smul _ hc]

/-- **The feasible packing has pairwise disjoint open triangles.** -/
theorem configDisjoint_feas : ConfigDisjoint uFeas wF := by
  intro i j hij
  show Disjoint (coneInt (vert uFeas wF i)) (coneInt (vert uFeas wF j))
  rw [coneInt_vert, coneInt_vert, Set.disjoint_left]
  intro x hxi hxj
  have hdi : ∀ l : Fin 19, 0 < det3 (Wz (NI l 0)) (Wz (NI l 1)) (Wz (NI l 2)) := fun l => by
    rw [det_Wz]; exact_mod_cast chk_det l
  have h1 := dot_pos_of_coneInt (fun k => Wz (NI i k)) (hdi i) (Wz (nrm i j)) (fun k => by
    rw [dot_Wz]; exact_mod_cast (chk_sep i j hij k).1) hxi
  have h2 := dot_neg_of_coneInt (fun k => Wz (NI j k)) (hdi j) (Wz (nrm i j)) (fun k => by
    rw [dot_Wz]; exact_mod_cast (chk_sep i j hij k).2) hxj
  linarith

lemma uFeas_gt : -1 / 3 < uFeas := by
  have h := fAB_pos
  have hB : (0 : ℝ) < fB := by unfold fB; norm_num
  unfold uFeas
  have : 0 < (fB : ℝ) / (fA - fB) := div_pos hB h
  linarith

lemma wF_zero : wF 0 = 0 := by
  obtain ⟨h1, h2, h3⟩ := chk_sv0
  funext m; fin_cases m <;> simp [wF, h1, h2, h3]

lemma dw_le (i : Fin 19) (m : Fin 3) : |wF i m - what i m| ≤ 1 / 10 ^ 30 := by
  have hs := sv0_pos i
  have h : |(10 : ℝ) ^ 45 * sv i m.succ - sv i 0 * whatZ i m| ≤ sv i 0 * 10 ^ 15 := by
    exact_mod_cast chk_collar i m
  have e : wF i m - what i m =
      ((10 : ℝ) ^ 45 * sv i m.succ - sv i 0 * whatZ i m) / (sv i 0 * 10 ^ 45) := by
    simp only [wF, what]; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < sv i 0 * 10 ^ 45),
    div_le_iff₀ (by positivity)]
  calc _ ≤ (sv i 0 : ℝ) * 10 ^ 15 := h
    _ = 1 / 10 ^ 30 * (sv i 0 * 10 ^ 45) := by ring

/-- **The feasible packing lies in the collar.** In fact `|wF i m - what i m| ≤ 10⁻³⁰`. -/
theorem inNbhd_feas : InNbhd wF := by
  refine ⟨wF_zero, ?_⟩
  have hsq : ∀ i m, (wF i m - what i m) ^ 2 ≤ (1 / 10 ^ 30 : ℝ) ^ 2 := fun i m => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (dw_le i m) 2
  calc ∑ i, ((wF i 0 - what i 0) ^ 2 + (wF i 1 - what i 1) ^ 2 + (wF i 2 - what i 2) ^ 2)
      ≤ ∑ _i : Fin 19, 3 * (1 / 10 ^ 30 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        have := hsq i 0; have := hsq i 1; have := hsq i 2; linarith
    _ ≤ Rsq := by simp [Rsq]; norm_num

end

end FC
end N19Opt
end SphereTriangles
