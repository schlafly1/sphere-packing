/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Bridge between `(u, w)` and the global coordinate vector `P` (`P 0 = u`,
  `P (1 + 3 (i - 1) + m) = w i m` for `i ≠ 0`): the constraint expressions evaluate to the
  constraints of `Glue.Constraints`, and the localization ball lies in the region box `RG`.
-/
module

public import N19Opt.Kz.Tab
public meta import N19Opt.Kz.Tab
public import N19Opt.Sh.Strict
public meta import N19Opt.Sh.Strict

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv Finset

lemma ev_congr (n : ℕ) (p q : ℕ → ℝ) (hpq : ∀ t < n, p t = q t) : ∀ e : Ex, wf n e → ev e p = ev e q
  | .var j, h => by simp only [ev]; exact hpq j h
  | .cst _, _ => rfl
  | .add a b, h => by simp only [ev, ev_congr n p q hpq a h.1, ev_congr n p q hpq b h.2]
  | .sub a b, h => by simp only [ev, ev_congr n p q hpq a h.1, ev_congr n p q hpq b h.2]
  | .mul a b, h => by simp only [ev, ev_congr n p q hpq a h.1, ev_congr n p q hpq b h.2]

noncomputable section

/-- Global coordinates of `(u, w)`. -/
def Pv (u : ℝ) (w : Fin 19 → Vec3) (c : ℕ) : ℝ :=
  if c = 0 then u else w (Fin.ofNat 19 ((c - 1) / 3 + 1)) (Fin.ofNat 3 ((c - 1) % 3))

/-- Rotation coordinates from a global vector (gauge `w 0 = 0`). -/
def wOf (z : ℕ → ℝ) (i : Fin 19) (m : Fin 3) : ℝ := if i.val = 0 then 0 else z (1 + 3 * (i.val - 1) + m.val)

lemma Pv_gI (u : ℝ) (w : Fin 19 → Vec3) (i : Fin 19) (hi : i.val ≠ 0) (m : Fin 3) :
    Pv u w (gI i m.val) = w i m := by
  unfold Pv gI
  rw [if_neg hi, if_neg (by omega)]
  congr 1
  · ext; simp only [Fin.val_ofNat]; have := i.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · ext; simp only [Fin.val_ofNat]; have := m.isLt; omega

lemma loc_cnOf (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3) (u : ℝ) (w : Fin 19 → Vec3)
    (hw0 : w 0 = 0) (t : ℕ) (ht : t < 7) :
    loc (cnOf J E I A) (Pv u w) t = locP u (w J) (w I) t := by
  have side : ∀ (i : Fin 19) (m : Fin 3), (if gI i m.val < 55 then Pv u w (gI i m.val) else 0) = w i m := by
    intro i m
    by_cases hi : i.val = 0
    · have : i = 0 := Fin.ext hi
      subst this
      simp [gI, hw0]
    · have hlt : gI i m.val < 55 := by unfold gI; rw [if_neg hi]; have := i.isLt; have := m.isLt; omega
      rw [if_pos hlt, Pv_gI u w i hi m]
  have side' : ∀ (i : Fin 19) (k : ℕ) (hk : k < 3),
      (if gI i k < 55 then Pv u w (gI i k) else 0) = w i (Fin.ofNat 3 k) := by
    intro i k hk
    have h := side i ⟨k, hk⟩
    have e : (Fin.ofNat 3 k : Fin 3) = ⟨k, hk⟩ := Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt hk])
    rw [e]; exact h
  unfold loc gli cnOf locP
  interval_cases t
  · simp [Pv]
  · have := side' J 0 (by norm_num); simpa using this
  · have := side' J 1 (by norm_num); simpa using this
  · have := side' J 2 (by norm_num); simpa using this
  · have := side' I 0 (by norm_num); simpa using this
  · have := side' I 1 (by norm_num); simpa using this
  · have := side' I 2 (by norm_num); simpa using this

theorem ev_cnOf (J : Fin 19) (E : Fin 3) (I : Fin 19) (A : Fin 3) (u : ℝ) (w : Fin 19 → Vec3)
    (hw0 : w 0 = 0) (hwf : wf 7 (cnOf J E I A).e) :
    ev (cnOf J E I A).e (loc (cnOf J E I A) (Pv u w)) = dot (nrmD (vert u w J) E) (vert u w I A) := by
  rw [ev_congr 7 _ _ (loc_cnOf J E I A u w hw0) _ hwf]
  exact ev_cons u w J E I A

lemma Pv_wOf (z : ℕ → ℝ) (c : ℕ) (hc : c < 55) : Pv (z 0) (wOf z) c = z c := by
  unfold Pv wOf
  split_ifs with h0 h1
  · rw [h0]
  · simp only [Fin.val_ofNat] at h1; omega
  · simp only [Fin.val_ofNat]
    congr 1
    have h3 : ((c - 1) / 3 + 1) % 19 = (c - 1) / 3 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h3]; omega

lemma wOf_zero (z : ℕ → ℝ) : wOf z 0 = 0 := by funext m; simp [wOf]

end

end Kz
end N19Opt
end SphereTriangles
