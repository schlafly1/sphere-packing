/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Tree
/-!
# Driver equalities: the cached helpers used by `checker/N5Check.lean` decide the same pieces as `chkWith`

* `killOKd_eq`: `killOKd (kdata box) box r a b = killOK box r a b` (the shared centre / `sincosM` thunks).
* `runStepsKT_*`, `runStepsK_ok`, `runStepsK_fail`: `runStepsK` is `runSteps` with a step counter:
  `ok = true` ↔ `runSteps … = some d`; on failure at step `k` the returned domain is the result of the first `k`
  steps (`runSteps … (steps.take k) = some d`), which is what the driver's push-down uses.
* `runStepsT_tab`: any two correct cell tables give the same step results (so `mkTab` of a prefix agrees).
* `acPiece_eq`: the driver's leaf test equals `chkWith … (.ac st (.empty i))`.
-/
set_option autoImplicit false

namespace N5F64

lemma KD_cen_eq (box : Box) (n : Nat) : (kdata box).cen box n = centreI box n := by
  match n with
  | 0 => simp [KD.cen, centreI]
  | 1 => simp only [KD.cen, kdata]; rfl
  | 2 => simp only [KD.cen, kdata]; rfl
  | 3 => simp only [KD.cen, kdata]; rfl
  | 4 => simp only [KD.cen, kdata]; rfl
  | n + 5 => simp only [KD.cen]

/-- (proved by splitting the match: a direct `rfl` makes the kernel compare the other branches and blow up) -/
theorem killOKd_eq (box : Box) (r a b : Nat) : killOKd (kdata box) box r a b = killOK box r a b := by
  unfold killOKd
  split
  · rfl
  · unfold killOK; simp only [KD_cen_eq]
  · unfold killOK; simp only [KD_cen_eq]; rfl
  · unfold killOK; simp only [KD_cen_eq]; rfl
  · next x h1 h2 h3 h4 =>
    unfold killOK; split <;> simp_all

section
variable {south : Bool} {box : Box}

lemma runStepsKT_ok (tab : Tab) :
    ∀ (sts : List Step) (k : Nat) (d : Dom), (runStepsKT south box tab k d sts).2.2 = true →
      runStepsT south box tab d sts = some (runStepsKT south box tab k d sts).2.1 ∧
      (runStepsKT south box tab k d sts).1 = k + sts.length
  | [], k, d, _ => by simp [runStepsKT, runStepsT]
  | st :: sts, k, d, h => by
    simp only [runStepsKT] at h
    split at h
    · next d' hd' =>
      obtain ⟨h1, h2⟩ := runStepsKT_ok tab sts (k + 1) d' h
      simp only [runStepsKT, runStepsT, hd']
      exact ⟨h1, by rw [h2]; simp only [List.length_cons]; omega⟩
    · simp at h

lemma runStepsKT_fail (tab : Tab) :
    ∀ (sts : List Step) (k : Nat) (d : Dom), (runStepsKT south box tab k d sts).2.2 = false →
      runStepsT south box tab d sts = none ∧
      k ≤ (runStepsKT south box tab k d sts).1 ∧
      runStepsT south box tab d (sts.take ((runStepsKT south box tab k d sts).1 - k)) =
        some (runStepsKT south box tab k d sts).2.1
  | [], k, d, h => by simp [runStepsKT] at h
  | st :: sts, k, d, h => by
    simp only [runStepsKT] at h
    split at h
    · next d' hd' =>
      obtain ⟨h1, h2, h3⟩ := runStepsKT_fail tab sts (k + 1) d' h
      simp only [runStepsKT, runStepsT, hd']
      refine ⟨h1, by omega, ?_⟩
      have e : (runStepsKT south box tab (k + 1) d' sts).1 - k =
          ((runStepsKT south box tab (k + 1) d' sts).1 - (k + 1)) + 1 := by omega
      rw [e, List.take_succ_cons]
      simp only [runStepsT, hd']
      exact h3
    · next hn =>
      simp only [runStepsKT, runStepsT, hn, Nat.sub_self, List.take_zero, le_refl, true_and]

/-- the step results do not depend on which correct cell table is used -/
lemma runStep_tab {tab tab' : Tab} (hT : TabOK south box tab) (hT' : TabOK south box tab') (dom : Dom)
    (st : Step) : runStep south box tab dom st = runStep south box tab' dom st := by
  have e1 : ∀ i b, look south box tab i b = cdataOf south box i b := hT
  have e2 : ∀ i b, look south box tab' i b = cdataOf south box i b := hT'
  have hp : ∀ i bi j bj w, pairOK south box tab i bi j bj w = pairOK south box tab' i bi j bj w := by
    intro i bi j bj w; cases w <;> simp only [pairOK, e1, e2]
  have ha : ∀ i bi j bs ws, allPairs south box tab i bi j bs ws = allPairs south box tab' i bi j bs ws := by
    intro i bi j bs ws
    induction bs generalizing ws with
    | nil => cases ws <;> rfl
    | cons c bs ih => cases ws with
      | nil => rfl
      | cons w ws => simp only [allPairs, hp, ih]
  have h0 : ∀ i bi w, t0OK south box tab i bi w = t0OK south box tab' i bi w := by
    intro i bi w; cases w <;> simp only [t0OK, e1, e2]
  cases st <;> simp only [runStep, h0, ha]

lemma runStepsT_tab {tab tab' : Tab} (hT : TabOK south box tab) (hT' : TabOK south box tab') :
    ∀ (sts : List Step) (dom : Dom), runStepsT south box tab dom sts = runStepsT south box tab' dom sts
  | [], _ => rfl
  | st :: sts, dom => by
    simp only [runStepsT, runStep_tab hT hT' dom st]
    split <;> [exact runStepsT_tab hT hT' sts _; rfl]

theorem runStepsK_ok (dom : Dom) (sts : List Step) (h : (runStepsK south box dom sts).2.2 = true) :
    runSteps south box dom sts = some (runStepsK south box dom sts).2.1 :=
  (runStepsKT_ok _ sts 0 dom h).1

theorem runStepsK_fail (dom : Dom) (sts : List Step) (h : (runStepsK south box dom sts).2.2 = false) :
    runSteps south box dom sts = none ∧
      runSteps south box dom (sts.take (runStepsK south box dom sts).1) = some (runStepsK south box dom sts).2.1 := by
  obtain ⟨h1, -, h3⟩ := runStepsKT_fail _ sts 0 dom h
  refine ⟨h1, ?_⟩
  unfold runSteps
  rw [runStepsT_tab (mkTab_ok south box dom _) (mkTab_ok south box dom sts)]
  simpa [runStepsK] using h3

/-- **`runStepsK ≈ runSteps`** -/
theorem runStepsK_eq (dom : Dom) (sts : List Step) :
    runSteps south box dom sts =
      if (runStepsK south box dom sts).2.2 then some (runStepsK south box dom sts).2.1 else none := by
  cases h : (runStepsK south box dom sts).2.2
  · exact (runStepsK_fail dom sts h).1
  · exact runStepsK_ok dom sts h

/-- the driver's `acFix` leaf test is the `chkWith` piece `.ac st (.empty i)` -/
theorem acPiece_eq (inC : Box → Bool) (kO : Box → Nat → Nat → Nat → Bool) (dom : Dom) (st : List Step)
    (i : Nat) :
    ((runStepsK south box dom st).2.2 && decide (1 ≤ i) && decide (i ≤ 4) &&
        (getD' (runStepsK south box dom st).2.1 (i - 1)).isEmpty) =
      chkWith inC kO south box dom (.ac st (.empty i)) := by
  simp only [chkWith, runStepsK_eq dom st]
  cases (runStepsK south box dom st).2.2 <;> simp

/-- the driver's kill piece is the `chkWith` piece `.kill r a b` -/
theorem killPiece_eq (dom : Dom) (r a b : Nat) :
    killOKd (kdata box) box r a b = chkWith inCollar killOK south box dom (.kill r a b) := by
  rw [killOKd_eq]; rfl

end

end N5F64
