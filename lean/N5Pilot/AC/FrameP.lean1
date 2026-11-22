/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Frame
/-! Item 1, layer 5': the AC frame with exclusions supplied as PROOFS (one theorem per witness, built from
per-node Taylor-model theorems), so the kernel checks each node's TMs once.  The Bool step check only does
membership and coverage. -/
namespace N5Pilot
namespace AC

structure ProblemP where
  gS : Fin 3 → ℝ
  gE : Fin 3 → Fin 3 → ℝ
  CSE : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop
  CU : Fin 3 → (Fin 3 → ℝ) → Prop

def ProblemP.ExSE (P : ProblemP) (m : Fin 3) (b c : Box) : Prop :=
  ∀ tS tE, InBox P.gS b tS → InBox (P.gE m) c tE → ¬ P.CSE m tS tE
def ProblemP.ExU (P : ProblemP) (m : Fin 3) (c : Box) : Prop := ∀ tE, InBox (P.gE m) c tE → ¬ P.CU m tE

def applyP (st : State) : Step → Option State
  | .splitS b d mid => if b ∈ st.S then some ⟨setHi b d mid :: setLo b d mid :: st.S.erase b, st.E⟩ else none
  | .splitE m b d mid => if b ∈ st.E m then some ⟨st.S, updE st.E m (setHi b d mid :: setLo b d mid :: (st.E m).erase b)⟩
      else none
  | .remU m b => some ⟨st.S, updE st.E m ((st.E m).erase b)⟩
  | .remS b m cover hints => if covered (st.E m) cover hints then some ⟨st.S.erase b, st.E⟩ else none
  | .remE m b cover hints => if covered st.S cover hints then some ⟨st.S, updE st.E m ((st.E m).erase b)⟩ else none

def runP : State → List Step → Option State
  | st, [] => some st
  | st, s :: ss => match applyP st s with
    | some st' => runP st' ss
    | none => none

/-- the exclusion facts a step needs. -/
def StepOK (P : ProblemP) : Step → Prop
  | .remU m b => P.ExU m b
  | .remS b m cover _ => ∀ c ∈ cover, P.ExSE m b c
  | .remE m b cover _ => ∀ c ∈ cover, P.ExSE m c b
  | _ => True

def FeasP (P : ProblemP) (tS : Fin 3 → ℝ) (tE : Fin 3 → Fin 3 → ℝ) : Prop := ∀ m, P.CSE m tS (tE m) ∧ P.CU m (tE m)
def InvP (P : ProblemP) (st : State) (tS : Fin 3 → ℝ) (tE : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∃ b ∈ st.S, InBox P.gS b tS) ∧ ∀ m, ∃ b ∈ st.E m, InBox (P.gE m) b (tE m)

structure ProblemP.Sound (P : ProblemP) : Prop where
  gS_nn : ∀ d, 0 ≤ P.gS d
  gE_nn : ∀ m d, 0 ≤ P.gE m d

theorem applyP_sound (P : ProblemP) (hP : P.Sound) (st st' : State) (s : Step) (h : applyP st s = some st')
    (hs : StepOK P s) (tS : Fin 3 → ℝ) (tE : Fin 3 → Fin 3 → ℝ) (hF : FeasP P tS tE) (hI : InvP P st tS tE) :
    InvP P st' tS tE := by
  obtain ⟨⟨bS, hbS, hS⟩, hE⟩ := hI
  cases s with
  | splitS b d mid =>
    simp only [applyP] at h; split_ifs at h with hb; cases h
    refine ⟨?_, hE⟩
    by_cases e : bS = b
    · subst e; rcases inBox_split _ _ d mid _ hS with h1 | h1
      · exact ⟨_, List.mem_cons_self .., h1⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩
    · exact ⟨bS, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).mpr hbS)), hS⟩
  | splitE m b d mid =>
    simp only [applyP] at h; split_ifs at h with hb; cases h
    refine ⟨⟨bS, hbS, hS⟩, fun m' => ?_⟩
    by_cases em : m' = m
    · subst em; simp only [updE, Function.update_self]
      obtain ⟨c, hc, hct⟩ := hE m'
      by_cases e : c = b
      · subst e; rcases inBox_split _ _ d mid _ hct with h1 | h1
        · exact ⟨_, List.mem_cons_self .., h1⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩
      · exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).mpr hc)), hct⟩
    · simp only [updE, Function.update_of_ne em]; exact hE m'
  | remU m b =>
    simp only [applyP, Option.some.injEq] at h; subst h
    refine ⟨⟨bS, hbS, hS⟩, fun m' => ?_⟩
    by_cases em : m' = m
    · subst em; simp only [updE, Function.update_self]
      exact mem_erase_of_inBox _ _ _ _ (hE m') (fun hin => hs _ hin (hF m').2)
    · simp only [updE, Function.update_of_ne em]; exact hE m'
  | remS b m cover hints =>
    simp only [applyP] at h; split_ifs at h with hcov; cases h
    refine ⟨mem_erase_of_inBox _ _ _ _ ⟨bS, hbS, hS⟩ (fun hin => ?_), hE⟩
    obtain ⟨c, hc, hct⟩ := covered_sound _ (hP.gE_nn m) _ _ _ hcov _ (hE m)
    exact hs c hc _ _ hin hct (hF m).1
  | remE m b cover hints =>
    simp only [applyP] at h; split_ifs at h with hcov; cases h
    refine ⟨⟨bS, hbS, hS⟩, fun m' => ?_⟩
    by_cases em : m' = m
    · subst em; simp only [updE, Function.update_self]
      refine mem_erase_of_inBox _ _ _ _ (hE m') (fun hin => ?_)
      obtain ⟨c, hc, hct⟩ := covered_sound _ hP.gS_nn _ _ _ hcov _ ⟨bS, hbS, hS⟩
      exact hs c hc _ _ hct hin (hF m').1
    · simp only [updE, Function.update_of_ne em]; exact hE m'

theorem runP_sound (P : ProblemP) (hP : P.Sound) (steps : List Step) (hs : ∀ s ∈ steps, StepOK P s) :
    ∀ (st st' : State), runP st steps = some st' →
    ∀ tS tE, FeasP P tS tE → InvP P st tS tE → InvP P st' tS tE := by
  induction steps with
  | nil => intro st st' h; simp only [runP, Option.some.injEq] at h; subst h; exact fun _ _ _ h => h
  | cons s ss ih =>
    intro st st' h tS tE hF hI
    simp only [runP] at h
    split at h
    · next st1 h1 =>
      exact ih (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')) st1 st' h tS tE hF
        (applyP_sound P hP st st1 s h1 (hs s (List.mem_cons_self ..)) tS tE hF hI)
    · simp at h

def resOK (init : State) (steps : List Step) (fS fE0 fE1 fE2 : List Box) : Bool :=
  match runP init steps with
  | some st => st.S == fS && st.E 0 == fE0 && st.E 1 == fE1 && st.E 2 == fE2
  | none => false

theorem runP_final (P : ProblemP) (hP : P.Sound) (steps : List Step) (hs : ∀ s ∈ steps, StepOK P s)
    (init : State) (fS fE0 fE1 fE2 : List Box) (h : resOK init steps fS fE0 fE1 fE2 = true)
    (tS : Fin 3 → ℝ) (tE : Fin 3 → Fin 3 → ℝ) (hF : FeasP P tS tE) (hI : InvP P init tS tE) :
    InvP P ⟨fS, ![fE0, fE1, fE2]⟩ tS tE := by
  unfold resOK at h
  split at h
  · next st hst =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have := runP_sound P hP steps hs init st hst tS tE hF hI
    obtain ⟨hS, hE⟩ := this
    refine ⟨h1 ▸ hS, fun m => ?_⟩
    fin_cases m
    · simpa [h2] using hE 0
    · simpa [h3] using hE 1
    · simpa [h4] using hE 2
  · simp at h

end AC
end N5Pilot
