/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Driver
import N5F64.Proof.Main
import N5Native.GenAndChk
/-!
# Soundness of the fused generator + checker

`gc_sound`: `gc f s box dom = true → ∃ T, chkWith inCollar killOK s box dom T = true`, for **any** proposer
(`plan` is never unfolded: each proposal is re-decided by `inCollar`, `killOKd`/`killOK` or `runStepsK`/`runSteps`).
So `gc` composes with `chk_sound` exactly like a materialized tree, and at the root with
`farSearchClaimRoot_of_chk`.
-/
set_option autoImplicit false

namespace N5Native
open N5F64

section
variable {s : Bool} {box : Box} {dom : Dom}

lemma ex_collar (h : inCollar box = true) : ∃ T, chkWith inCollar killOK s box dom T = true :=
  ⟨.collar, by simpa [chkWith] using h⟩

lemma ex_kill {r a b : Nat} (h : killOKd (kdata box) box r a b = true) :
    ∃ T, chkWith inCollar killOK s box dom T = true :=
  ⟨.kill r a b, by rw [← killPiece_eq]; exact h⟩

lemma ex_split {d : Nat} {m : Int64} (hd : d < 8)
    (hl : ∃ T, chkWith inCollar killOK s (setHi box d m) dom T = true)
    (hr : ∃ T, chkWith inCollar killOK s (setLo box d m) dom T = true) :
    ∃ T, chkWith inCollar killOK s box dom T = true := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  exact ⟨.split d m l r, by simp [chkWith, hd, hl, hr]⟩

lemma ex_ac {st : List Step} {d' : Dom} (h : runSteps s box dom st = some d')
    (ht : ∃ T, chkWith inCollar killOK s box d' T = true) : ∃ T, chkWith inCollar killOK s box dom T = true := by
  obtain ⟨t, ht⟩ := ht
  exact ⟨.ac st t, by simp only [chkWith, h]; exact ht⟩

lemma ex_fin {fin : Option Nat} (h : finOK fin dom = true) : ∃ T, chkWith inCollar killOK s box dom T = true := by
  cases fin with
  | none => simp [finOK] at h
  | some i => exact ⟨.empty i, by simpa [chkWith, finOK] using h⟩

/-- the domain `runStepsK` returns is reached by `runSteps` on some step list (all steps, or the passing prefix) -/
lemma runStepsK_reach (steps : List Step) :
    ∃ st, runSteps s box dom st = some (runStepsK s box dom steps).2.1 := by
  cases h : (runStepsK s box dom steps).2.2
  · exact ⟨_, (runStepsK_fail dom steps h).2⟩
  · exact ⟨steps, runStepsK_ok dom steps h⟩

end

/-- **Soundness of `gc`** (no `Tree` is built; one is shown to exist). -/
theorem gc_sound : ∀ (f : Nat) (s : Bool) (box : Box) (dom : Dom), gc f s box dom = true →
    ∃ T, chkWith inCollar killOK s box dom T = true
  | 0, s, box, dom, h => by simp [gc] at h
  | f + 1, s, box, dom, h => by
    have ih : ∀ (b : Box) (d : Dom), gc f s b d = true → ∃ T, chkWith inCollar killOK s b d T = true :=
      fun b d => gc_sound f s b d
    simp only [gc] at h
    by_cases hc : inCollar box = true
    · exact ex_collar hc
    rw [if_neg hc] at h
    split at h
    · simp at h
    · next r a b d m _ =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨hd, hl⟩, hr⟩
      · exact ex_kill h
      · exact ex_split hd (ih _ _ hl) (ih _ _ hr)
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

/-- a unit accepted by `genAndChk` has an accepting tree (as a fresh-domain subtree: `.fresh u.south T`) -/
theorem genAndChk_sound (u : UnitB) (h : genAndChk u = true) :
    ∃ T, chkWith inCollar killOK u.south u.box dom0s T = true :=
  gc_sound FUEL u.south u.box dom0s h

/-- **Root form**: the fused search accepting the whole root box proves the far-search claim. -/
theorem farSearchClaimRoot_of_gc (f : Nat) (h : gc f false rootBox dom0s = true) :
    N5Pilot.AC.FarSearchClaimRoot :=
  let ⟨T, hT⟩ := gc_sound f false rootBox dom0s h
  farSearchClaimRoot_of_chk T hT

/-! ## delegation / sharding -/

/-- a unit is *accepted* if some tree checks its box from the fresh domain -/
def Acc (u : UnitB) : Prop := ∃ T, chkWith inCollar killOK u.south u.box dom0s T = true

lemma boxEq_eq : ∀ (a b : Box), boxEq a b = true → a = b
  | [], [], _ => rfl
  | I :: a, J :: b, h => by
    simp only [boxEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases I; cases J
    simp only at h1 h2
    rw [h1, h2, boxEq_eq a b h3]
  | [], _ :: _, h => by simp [boxEq] at h
  | _ :: _, [], h => by simp [boxEq] at h

/-- **Soundness of `gcD`**: given trees for the delegated units, the node has a tree. -/
theorem gcD_sound (dl : List UnitB) (hdl : ∀ u ∈ dl, Acc u) : ∀ (f : Nat) (s : Bool) (box : Box) (dom : Dom),
    gcD dl f s box dom = true → ∃ T, chkWith inCollar killOK s box dom T = true
  | 0, s, box, dom, h => by simp [gcD] at h
  | f + 1, s, box, dom, h => by
    have ih : ∀ (b : Box) (d : Dom), gcD dl f s b d = true → ∃ T, chkWith inCollar killOK s b d T = true :=
      fun b d => gcD_sound dl hdl f s b d
    simp only [gcD] at h
    by_cases hd0 : (dl.any fun u => boxEq u.box box) = true
    · obtain ⟨u, hu, he⟩ := List.any_eq_true.mp hd0
      obtain ⟨T, hT⟩ := hdl u hu
      rw [boxEq_eq _ _ he] at hT
      exact ⟨.fresh u.south T, by simpa [chkWith] using hT⟩
    rw [if_neg hd0] at h
    by_cases hc : inCollar box = true
    · exact ex_collar hc
    rw [if_neg hc] at h
    split at h
    · simp at h
    · next r a b d m _ =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨hd, hl⟩, hr⟩
      · exact ex_kill h
      · exact ex_split hd (ih _ _ hl) (ih _ _ hr)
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

/-- a shard theorem (`shardOK u dl = true`, by `native_decide`) turns trees of its delegated units into a tree
of `u` -/
theorem shard_acc (u : UnitB) (dl : List UnitB) (h : shardOK u dl = true) (hdl : ∀ v ∈ dl, Acc v) : Acc u :=
  gcD_sound dl hdl FUEL u.south u.box dom0s h

theorem genAndChk_acc (u : UnitB) (h : genAndChk u = true) : Acc u := genAndChk_sound u h

/-- **Root assembly**: the root box split at `t₄` (`d = 6`, point `m`) into the std half `u0` and the south half
`u1` (both from the fresh domain; the boxes are checked by `boxEq`, a closed `decide`) proves the far-search claim. -/
theorem farSearchClaimRoot_of_halves (m : Int64) (u0 u1 : UnitB) (h0 : u0.south = false) (h1 : u1.south = true)
    (hb0 : boxEq (setHi rootBox 6 m) u0.box = true) (hb1 : boxEq (setLo rootBox 6 m) u1.box = true)
    (a0 : Acc u0) (a1 : Acc u1) : N5Pilot.AC.FarSearchClaimRoot := by
  obtain ⟨T0, hT0⟩ := a0
  obtain ⟨T1, hT1⟩ := a1
  refine farSearchClaimRoot_of_chk (.split 6 m (.fresh false T0) (.fresh true T1)) ?_
  rw [← boxEq_eq _ _ hb0, h0] at hT0
  rw [← boxEq_eq _ _ hb1, h1] at hT1
  simp [chk, chkWith, hT0, hT1]

end N5Native
