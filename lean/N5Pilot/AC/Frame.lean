/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
/-! Item 1, layer 5 (logic): a generic arc-consistency certificate checker over integer boxes, with abstract
exclusion tests.  Steps are applied sequentially, so every removal is justified against the sets AT THAT TIME.
Invariant: the S-part of the point lies in some S box and each E_m part lies in some E_m box. -/
namespace N5Pilot
namespace AC

structure Box where
  lo : Fin 3 → ℤ
  hi : Fin 3 → ℤ

/-- kernel-friendly decidable equality (componentwise; avoids `Fintype` pi instances). -/
instance : DecidableEq Box := fun a b =>
  decidable_of_iff (a.lo 0 = b.lo 0 ∧ a.lo 1 = b.lo 1 ∧ a.lo 2 = b.lo 2 ∧ a.hi 0 = b.hi 0 ∧ a.hi 1 = b.hi 1 ∧ a.hi 2 = b.hi 2)
    (by
      obtain ⟨al, ah⟩ := a; obtain ⟨bl, bh⟩ := b
      simp only [Box.mk.injEq]
      constructor
      · rintro ⟨h0, h1, h2, h3, h4, h5⟩
        exact ⟨funext fun d => by fin_cases d <;> assumption, funext fun d => by fin_cases d <;> assumption⟩
      · rintro ⟨rfl, rfl⟩; simp)

/-- point `t` lies in box `b` (integer endpoints times the per-axis grid `g d > 0`). -/
def InBox (g : Fin 3 → ℝ) (b : Box) (t : Fin 3 → ℝ) : Prop := ∀ d, (b.lo d : ℝ) * g d ≤ t d ∧ t d ≤ b.hi d * g d

def subBox (b c : Box) : Bool := decide (∀ d : Fin 3, c.lo d ≤ b.lo d ∧ b.hi d ≤ c.hi d)

lemma inBox_mono (g : Fin 3 → ℝ) (hg : ∀ d, 0 ≤ g d) (b c : Box) (h : subBox b c = true) (t : Fin 3 → ℝ)
    (ht : InBox g b t) : InBox g c t := by
  simp only [subBox, decide_eq_true_eq] at h
  intro d; obtain ⟨h1, h2⟩ := ht d; obtain ⟨k1, k2⟩ := h d
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast k1) (hg d)) h1
  · exact le_trans h2 (mul_le_mul_of_nonneg_right (by exact_mod_cast k2) (hg d))

def setLo (b : Box) (d : Fin 3) (m : ℤ) : Box := ⟨Function.update b.lo d m, b.hi⟩
def setHi (b : Box) (d : Fin 3) (m : ℤ) : Box := ⟨b.lo, Function.update b.hi d m⟩

lemma inBox_split (g : Fin 3 → ℝ) (b : Box) (d : Fin 3) (m : ℤ) (t : Fin 3 → ℝ) (ht : InBox g b t) :
    InBox g (setHi b d m) t ∨ InBox g (setLo b d m) t := by
  rcases le_total (t d) (m * g d) with h | h
  · left; intro d'; by_cases e : d' = d
    · subst e; simp [setHi, (ht d').1, h]
    · simp [setHi, Function.update_of_ne e, ht d']
  · right; intro d'; by_cases e : d' = d
    · subst e; simp [setLo, (ht d').2, h]
    · simp [setLo, Function.update_of_ne e, ht d']

/-- the abstract problem: grids, compatibility relations and their sound Bool exclusion tests. -/
structure Problem where
  gS : Fin 3 → ℝ
  gE : Fin 3 → Fin 3 → ℝ
  CSE : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop   -- VX between S and E_m
  CU : Fin 3 → (Fin 3 → ℝ) → Prop                  -- VX between N and E_m
  exSE : Fin 3 → Box → Box → Bool
  exU : Fin 3 → Box → Bool

structure Problem.Sound (P : Problem) : Prop where
  gS_nn : ∀ d, 0 ≤ P.gS d
  gE_nn : ∀ m d, 0 ≤ P.gE m d
  exSE_ok : ∀ m b c, P.exSE m b c = true → ∀ tS tE, InBox P.gS b tS → InBox (P.gE m) c tE → ¬ P.CSE m tS tE
  exU_ok : ∀ m c, P.exU m c = true → ∀ tE, InBox (P.gE m) c tE → ¬ P.CU m tE

structure State where
  S : List Box
  E : Fin 3 → List Box

inductive Step where
  | splitS (b : Box) (d : Fin 3) (mid : ℤ)
  | splitE (m : Fin 3) (b : Box) (d : Fin 3) (mid : ℤ)
  | remU (m : Fin 3) (b : Box)
  /-- remove S box `b`: every box of `E m` lies in `cover[hint]`, and every cover box is excluded against `b`. -/
  | remS (b : Box) (m : Fin 3) (cover : List Box) (hints : List ℕ)
  /-- remove E_m box `b`: every S box lies in `cover[hint]`, each cover box excluded against `b`. -/
  | remE (m : Fin 3) (b : Box) (cover : List Box) (hints : List ℕ)

def covered (L cover : List Box) (hints : List ℕ) : Bool :=
  decide (L.length = hints.length) &&
  (L.zip hints).all fun p => decide (p.2 < cover.length) && subBox p.1 (cover.getD p.2 p.1)

def updE (E : Fin 3 → List Box) (m : Fin 3) (L : List Box) : Fin 3 → List Box := Function.update E m L

def apply (P : Problem) (st : State) : Step → Option State
  | .splitS b d mid => if b ∈ st.S then some ⟨setHi b d mid :: setLo b d mid :: st.S.erase b, st.E⟩ else none
  | .splitE m b d mid => if b ∈ st.E m then some ⟨st.S, updE st.E m (setHi b d mid :: setLo b d mid :: (st.E m).erase b)⟩
      else none
  | .remU m b => if P.exU m b then some ⟨st.S, updE st.E m ((st.E m).erase b)⟩ else none
  | .remS b m cover hints =>
      if covered (st.E m) cover hints && cover.all (fun c => P.exSE m b c) then some ⟨st.S.erase b, st.E⟩ else none
  | .remE m b cover hints =>
      if covered st.S cover hints && cover.all (fun c => P.exSE m c b) then some ⟨st.S, updE st.E m ((st.E m).erase b)⟩
      else none

def run (P : Problem) : State → List Step → Option State
  | st, [] => some st
  | st, s :: ss => match apply P st s with
    | some st' => run P st' ss
    | none => none

/-- the point `(tS, tE)` satisfies all VX constraints. -/
def Feas (P : Problem) (tS : Fin 3 → ℝ) (tE : Fin 3 → Fin 3 → ℝ) : Prop := ∀ m, P.CSE m tS (tE m) ∧ P.CU m (tE m)

def Inv (P : Problem) (st : State) (tS : Fin 3 → ℝ) (tE : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∃ b ∈ st.S, InBox P.gS b tS) ∧ ∀ m, ∃ b ∈ st.E m, InBox (P.gE m) b (tE m)

lemma covered_sound (g : Fin 3 → ℝ) (hg : ∀ d, 0 ≤ g d) (L cover : List Box) (hints : List ℕ)
    (h : covered L cover hints = true) (t : Fin 3 → ℝ) (ht : ∃ b ∈ L, InBox g b t) : ∃ c ∈ cover, InBox g c t := by
  simp only [covered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨b, hb, hbt⟩ := ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < hints.length := hlen ▸ hi
  have hm : (L[i], hints[i]) ∈ L.zip hints := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi, hi'], by simp⟩
  have := hall _ hm
  obtain ⟨hk, hsub⟩ := this
  refine ⟨cover.getD hints[i] L[i], ?_, inBox_mono g hg _ _ hsub t hbt⟩
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

lemma mem_erase_of_inBox (g : Fin 3 → ℝ) (L : List Box) (b : Box) (t : Fin 3 → ℝ) (h : ∃ c ∈ L, InBox g c t)
    (hn : ¬ InBox g b t) : ∃ c ∈ L.erase b, InBox g c t := by
  obtain ⟨c, hc, hct⟩ := h
  exact ⟨c, (List.mem_erase_of_ne (fun (e : c = b) => hn (e ▸ hct))).mpr hc, hct⟩

theorem apply_sound (P : Problem) (hP : P.Sound) (st st' : State) (s : Step) (h : apply P st s = some st')
    (tS : Fin 3 → ℝ) (tE : Fin 3 → Fin 3 → ℝ) (hF : Feas P tS tE) (hI : Inv P st tS tE) : Inv P st' tS tE := by
  obtain ⟨⟨bS, hbS, hS⟩, hE⟩ := hI
  cases s with
  | splitS b d mid =>
    simp only [apply] at h; split_ifs at h with hb; cases h
    refine ⟨?_, hE⟩
    by_cases e : bS = b
    · subst e; rcases inBox_split _ _ d mid _ hS with h1 | h1
      · exact ⟨_, List.mem_cons_self .., h1⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩
    · exact ⟨bS, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).mpr hbS)), hS⟩
  | splitE m b d mid =>
    simp only [apply] at h; split_ifs at h with hb; cases h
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
    simp only [apply] at h; split_ifs at h with hb; cases h
    refine ⟨⟨bS, hbS, hS⟩, fun m' => ?_⟩
    by_cases em : m' = m
    · subst em; simp only [updE, Function.update_self]
      exact mem_erase_of_inBox _ _ _ _ (hE m') (fun hin => hP.exU_ok m' b hb _ hin (hF m').2)
    · simp only [updE, Function.update_of_ne em]; exact hE m'
  | remS b m cover hints =>
    simp only [apply, Bool.and_eq_true, List.all_eq_true] at h; split_ifs at h with hb; cases h
    obtain ⟨hcov, hex⟩ := hb
    refine ⟨mem_erase_of_inBox _ _ _ _ ⟨bS, hbS, hS⟩ (fun hin => ?_), hE⟩
    obtain ⟨c, hc, hct⟩ := covered_sound _ (hP.gE_nn m) _ _ _ hcov _ (hE m)
    exact hP.exSE_ok m b c (hex c hc) _ _ hin hct (hF m).1
  | remE m b cover hints =>
    simp only [apply, Bool.and_eq_true, List.all_eq_true] at h; split_ifs at h with hb; cases h
    obtain ⟨hcov, hex⟩ := hb
    refine ⟨⟨bS, hbS, hS⟩, fun m' => ?_⟩
    by_cases em : m' = m
    · subst em; simp only [updE, Function.update_self]
      refine mem_erase_of_inBox _ _ _ _ (hE m') (fun hin => ?_)
      obtain ⟨c, hc, hct⟩ := covered_sound _ hP.gS_nn _ _ _ hcov _ ⟨bS, hbS, hS⟩
      exact hP.exSE_ok m' c b (hex c hc) _ _ hct hin (hF m').1
    · simp only [updE, Function.update_of_ne em]; exact hE m'

theorem run_sound (P : Problem) (hP : P.Sound) (steps : List Step) :
    ∀ (st st' : State), run P st steps = some st' →
    ∀ tS tE, Feas P tS tE → Inv P st tS tE → Inv P st' tS tE := by
  induction steps with
  | nil => intro st st' h; simp only [run, Option.some.injEq] at h; subst h; exact fun _ _ _ h => h
  | cons s ss ih =>
    intro st st' h tS tE hF hI
    simp only [run] at h
    split at h
    · next st1 h1 => exact ih st1 st' h tS tE hF (apply_sound P hP st st1 s h1 tS tE hF hI)
    · simp at h

end AC
end N5Pilot
