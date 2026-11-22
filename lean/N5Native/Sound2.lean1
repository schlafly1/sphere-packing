/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Sound
import N5Native.GenAndChk2
/-!
# Soundness of `gc2` (same argument as `gc_sound`; the second-chance proposals are re-decided like `plan`'s)
-/
set_option autoImplicit false

namespace N5Native
open N5F64

theorem gc2_sound : ∀ (f : Nat) (s : Bool) (box : Box) (dom : Dom), gc2 f s box dom = true →
    ∃ T, chkWith inCollar killOK s box dom T = true
  | 0, s, box, dom, h => by simp [gc2] at h
  | f + 1, s, box, dom, h => by
    have ih : ∀ (b : Box) (d : Dom), gc2 f s b d = true → ∃ T, chkWith inCollar killOK s b d T = true :=
      fun b d => gc2_sound f s b d
    simp only [gc2] at h
    by_cases hc : inCollar box = true
    · exact ex_collar hc
    rw [if_neg hc] at h
    split at h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hok, hfin⟩ | ⟨⟨⟨hd, _⟩, hl⟩, hr⟩
      · exact ex_ac (runStepsK_ok dom _ hok) (ex_fin hfin)
      · obtain ⟨st, hst⟩ := runStepsK_reach (s := s) (box := box) (dom := dom) (acP s box dom).1
        exact ex_ac hst (ex_split hd (ih _ _ hl) (ih _ _ hr))
    · next r a b d m _ =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hok, hfin⟩ | ⟨⟨hd, hl⟩, hr⟩
      · exact ex_kill h
      · exact ex_ac (runStepsK_ok dom _ hok) (ex_fin hfin)
      · obtain ⟨st, hst⟩ := runStepsK_reach (s := s) (box := box) (dom := dom) (acP s box dom).1
        exact ex_ac hst (ex_split hd (ih _ _ hl) (ih _ _ hr))
    · next d m low r a b _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hd, h⟩ := h
      split at h
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hl, hr⟩ := h
        refine ex_split hd ?_ (ih _ _ hr)
        rcases hl with hl | hl
        · exact ex_kill hl
        · exact ih _ _ hl
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hl, hr⟩ := h
        refine ex_split hd (ih _ _ hl) ?_
        rcases hr with hr | hr
        · exact ex_kill hr
        · exact ih _ _ hr
    · next steps fin d m _ =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hok, hfin⟩ | ⟨⟨hd, hl⟩, hr⟩
      · exact ex_ac (runStepsK_ok dom steps hok) (ex_fin hfin)
      · obtain ⟨st, hst⟩ := runStepsK_reach (s := s) (box := box) (dom := dom) steps
        exact ex_ac hst (ex_split hd (ih _ _ hl) (ih _ _ hr))
    · next d m _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hd, hl⟩, hr⟩ := h
      exact ex_split hd (ih _ _ hl) (ih _ _ hr)

theorem genAndChk2_acc (u : UnitB) (h : genAndChk2 u = true) : Acc u := gc2_sound FUEL u.south u.box dom0s h

#print axioms gc2_sound
#print axioms genAndChk2_acc

end N5Native
