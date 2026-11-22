/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.QChk
import N5Far.Tree
/-!
# The box tree, the spin-domain elimination, and the generic soundness theorem (64-bit port of `N5Far.Tree`)

* `split_cover`: a split at **any** `m : Int64` covers the parent box (the stored end is `clamp m`; when `m` is
  out of range the child end is `±∞`, still a correct enclosure).
* the cell tables (`mkTab`, `pvRoot`, `findT`) return the direct evaluation `cdataOf` (`mkTab_ok`), so caching is
  invisible to the proof.
* `chk_sound`: as in production. A leaf only accepts through `inCollar` (hypothesis), `killOK` (must be
  contradictory), or an emptied spin domain; every spin-domain removal is justified by `pairOK_sound` /
  `t0OK_sound`, which go through `cellOKd_sound` / `qPair_sound` (infinite radii there only reject).
The real-geometry notions `SpinOK`, `Geo` are the production ones (`N5Far.SpinOK`, `N5Far.Geo`).
-/
set_option autoImplicit false

namespace N5F64
open Real SphereTriangles Iv

lemma getAt_setAt {α : Type} (d : α) :
    ∀ (l : List α) (n : Nat) (x : α) (j : Nat),
      getAt d (setAt l n x) j = if j = n ∧ n < l.length then x else getAt d l j
  | [], n, x, j => by simp [setAt, getAt]
  | a :: l, 0, x, 0 => by simp [setAt, getAt]
  | a :: l, 0, x, j + 1 => by simp [setAt, getAt]
  | a :: l, n + 1, x, 0 => by simp [setAt, getAt]
  | a :: l, n + 1, x, j + 1 => by
      simp only [setAt, getAt, getAt_setAt d l n x j, List.length_cons, Nat.add_right_cancel_iff,
        Nat.add_lt_add_iff_right]

/-! ### boxes -/

/-- `xs` lies in the box (coordinates `0..7`) -/
def BoxMem (box : Box) (xs : Nat → ℝ) : Prop := ∀ j, j < 8 → (getB box j).Mem (xs j)

/-- **Coverage of a split** (any `m`, stored as `clamp m`) -/
theorem split_cover {box : Box} {xs : Nat → ℝ} (h : BoxMem box xs) (d : Nat) (m : Int64) :
    BoxMem (setHi box d m) xs ∨ BoxMem (setLo box d m) xs := by
  rcases le_total (xs d) (R m) with hm | hm
  · left; intro j hj
    unfold setHi getB; rw [getAt_setAt]
    split_ifs with c
    · obtain ⟨rfl, -⟩ := c
      obtain ⟨b1, -, l1, -⟩ := h j hj
      exact ⟨b1, bd_clamp m, l1, hib_clamp (Or.inr hm)⟩
    · exact h j hj
  · right; intro j hj
    unfold setLo getB; rw [getAt_setAt]
    split_ifs with c
    · obtain ⟨rfl, -⟩ := c
      obtain ⟨-, b2, -, h2⟩ := h j hj
      exact ⟨bd_clamp m, b2, lob_clamp (Or.inr hm), h2⟩
    · exact h j hj

/-! ### cells of a node -/

lemma mem_T0N : NMem T0N 0 0 0 := by
  have := mem_cellN (mem_frameI false mem_zero' mem_zero') mem_zero'
  have hs : (frameI false (pt 0) (pt 0)).south = false := by simp only [frameI, Bool.false_eq_true, ite_false]
  rw [hs] at this; unfold T0N; simpa [N5Far.beta] using this

/-- the direct (uncached) cell data of triangle `i`, bin `b` -/
def cdataOf (south : Bool) (box : Box) (i : Nat) (b : Nat × Nat) : CD :=
  cdata (south && i == 4) (getB box (2 * i - 2)) (getB box (2 * i - 1)) (binIv b)

lemma cellOK_sound {south : Bool} {box : Box} {xs : Nat → ℝ} (hb : BoxMem box xs) {i : Nat} (hi : i ≤ 4)
    {φ : ℝ} {b : Nat × Nat} (hφ : InBin φ b) {w : WA} (h : cellOKd (cdataOf south box i b) w = true) :
    ∀ k, 0 < dot (N5Far.fnorm (xs (2 * i - 2)) (xs (2 * i - 1))
      (φ + N5Far.beta (south && i == 4) (xs (2 * i - 1))) k) (wv w.w) :=
  cellOKd_sound (hb _ (by omega)) (hb _ (by omega)) (mem_binIv hφ) h

/-! ### spin-domain elimination -/

/-- every spin lies in a live bin -/
def DomOK (dom : Dom) (φs : Nat → ℝ) : Prop := ∀ i, 1 ≤ i → i ≤ 4 → ∃ b ∈ getD' dom (i - 1), InBin (φs i) b

lemma getD'_setAt (dom : Dom) (n : Nat) (x : List (Nat × Nat)) (k : Nat) :
    getD' (setAt dom n x) k = if k = n ∧ n < dom.length then x else getD' dom k := getAt_setAt _ _ _ _ _

lemma findT_eq {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × Thunk β)) (f : α → β)
    (h : ∀ e ∈ l, e.2.get = f e.1) (a : α) (d : Unit → β) (hd : d () = f a) : findT l a d = f a := by
  unfold findT
  split
  · next e he =>
    have hm := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [beq_iff_eq] at hp
    rw [h e hm, hp]
  · exact hd

/-- every node of a cache tree holds the value of its key -/
def PTGood : PT → Prop
  | .leaf => True
  | .node k v l r => v.get = pvOf k ∧ PTGood l ∧ PTGood r

lemma mkPT_good : ∀ (d L idx : Nat), PTGood (mkPT L idx d)
  | 0, _, _ => trivial
  | d + 1, L, idx => ⟨rfl, mkPT_good d _ _, mkPT_good d _ _⟩

lemma ptFind_good (b : Nat × Nat) : ∀ (t : PT), PTGood t → ∀ v, ptFind b t = some v → v.get = pvOf b
  | .leaf, _, v, h => by simp [ptFind] at h
  | .node k w l r, hg, v, h => by
    simp only [ptFind] at h
    split_ifs at h with h1 h2 h3
    · simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at h2
      subst h2
      exact hg.1
    · exact ptFind_good b l hg.2.1 v h
    · exact ptFind_good b r hg.2.2 v h

lemma pvOfC_eq (b : Nat × Nat) : pvOfC b = pvOf b := by
  unfold pvOfC
  split
  · next t ht => exact ptFind_good b pvRoot (mkPT_good _ _ _) t ht
  · rfl

/-- a cell table is correct if every lookup equals the direct evaluation -/
def TabOK (south : Bool) (box : Box) (tab : Tab) : Prop := ∀ i b, look south box tab i b = cdataOf south box i b

lemma cdataT_eq (south : Bool) (box : Box) (F : List (Nat × Thunk FD))
    (hF : ∀ e ∈ F, e.2.get = fdataOf south box e.1) (i : Nat) (b : Nat × Nat) :
    cdataT south box F i b = cdataOf south box i b := by
  unfold cdataT lookF
  rw [findT_eq F (fdataOf south box) hF i _ rfl, pvOfC_eq]
  rfl

lemma mkF_good (south : Bool) (box : Box) (ks : List (Nat × (Nat × Nat))) :
    ∀ e ∈ mkF south box ks, e.2.get = fdataOf south box e.1 := by
  intro e he
  simp only [mkF, List.mem_map] at he
  obtain ⟨i, -, rfl⟩ := he
  rfl

lemma mkC_good (south : Bool) (box : Box) (F : List (Nat × Thunk FD))
    (hF : ∀ e ∈ F, e.2.get = fdataOf south box e.1)
    (ks : List (Nat × (Nat × Nat))) : ∀ e ∈ mkC south box F ks, e.2.get = cdataOf south box e.1.1 e.1.2 := by
  intro e he
  simp only [mkC, List.mem_map] at he
  obtain ⟨k, -, rfl⟩ := he
  exact cdataT_eq south box F hF k.1 k.2

lemma mkTab_ok (south : Bool) (box : Box) (dom : Dom) (steps : List Step) :
    TabOK south box (mkTab south box dom steps) := by
  intro i b
  have hF := mkF_good south box (stepKeys dom steps [])
  simp only [look, mkTab]
  exact findT_eq (mkC south box (mkF south box (stepKeys dom steps [])) (stepKeys dom steps []))
    (fun k => cdataOf south box k.1 k.2) (mkC_good south box _ hF _) (i, b)
    (fun _ => cdataT south box (mkF south box (stepKeys dom steps [])) i b) (cdataT_eq south box _ hF i b)

lemma allPairs_mem {south : Bool} {box : Box} {tab : Tab} {i : Nat} {bi : Nat × Nat} {j : Nat} :
    ∀ (bs : List (Nat × Nat)) (ws : List Wit), allPairs south box tab i bi j bs ws = true → ∀ b ∈ bs,
      ∃ w, pairOK south box tab i bi j b w = true
  | [], [], _, b, hb => by simp at hb
  | [], _ :: _, h, _, _ => by simp [allPairs] at h
  | _ :: _, [], h, _, _ => by simp [allPairs] at h
  | c :: bs, w :: ws, h, b, hb => by
    simp only [allPairs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨w, h.1⟩
    · exact allPairs_mem bs ws h.2 b hb

/-- a passing pair test gives a common direction seen positively by both cells' normals -/
lemma pairOK_sound {south : Bool} {box : Box} {tab : Tab} (hT : TabOK south box tab) {xs : Nat → ℝ}
    (hb : BoxMem box xs) {i j : Nat} (hi : i ≤ 4)
    (hj : j ≤ 4) {φi φj : ℝ} {bi bj : Nat × Nat} (hφi : InBin φi bi) (hφj : InBin φj bj) {w : Wit}
    (h : pairOK south box tab i bi j bj w = true) :
    ∃ y, (∀ k, 0 < dot (N5Far.fnorm (xs (2 * i - 2)) (xs (2 * i - 1))
        (φi + N5Far.beta (south && i == 4) (xs (2 * i - 1))) k) y) ∧
      (∀ k, 0 < dot (N5Far.fnorm (xs (2 * j - 2)) (xs (2 * j - 1))
        (φj + N5Far.beta (south && j == 4) (xs (2 * j - 1))) k) y) := by
  cases w with
  | a w =>
    simp only [pairOK, hT i bi, hT j bj, Bool.and_eq_true] at h
    exact ⟨wv w.w, cellOK_sound hb hi hφi h.1, cellOK_sound hb hj hφj h.2⟩
  | q Q =>
    simp only [pairOK, hT i bi, hT j bj, cdataOf, Bool.and_eq_true] at h
    exact qPair_sound (hb _ (by omega)) (hb _ (by omega)) (mem_binIv hφi) (hb _ (by omega)) (hb _ (by omega))
      (mem_binIv hφj) h.1 h.2

lemma t0OK_sound {south : Bool} {box : Box} {tab : Tab} (hT : TabOK south box tab) {xs : Nat → ℝ}
    (hb : BoxMem box xs) {i : Nat} (hi : i ≤ 4)
    {φi : ℝ} {bi : Nat × Nat} (hφi : InBin φi bi) {w : Wit} (h : t0OK south box tab i bi w = true) :
    ∃ y, (∀ k, 0 < dot (N5Far.fnorm 0 0 0 k) y) ∧
      (∀ k, 0 < dot (N5Far.fnorm (xs (2 * i - 2)) (xs (2 * i - 1))
        (φi + N5Far.beta (south && i == 4) (xs (2 * i - 1))) k) y) := by
  cases w with
  | a w =>
    simp only [t0OK, hT i bi, Bool.and_eq_true] at h
    exact ⟨wv w.w, posN_sound mem_T0N h.1, cellOK_sound hb hi hφi h.2⟩
  | q Q =>
    simp only [t0OK, t0D, hT i bi, cdataOf, Bool.and_eq_true] at h
    obtain ⟨y, h0, h1⟩ := qPair_sound mem_zero' mem_zero' mem_zero' (hb _ (by omega)) (hb _ (by omega))
      (mem_binIv hφi) h.1 h.2
    refine ⟨y, fun k => ?_, h1⟩
    have := h0 k; simpa [N5Far.beta] using this

/-- removing a bin that provably cannot contain the spin keeps `DomOK` -/
lemma domOK_erase {dom : Dom} {φs : Nat → ℝ} (hd : DomOK dom φs) {i : Nat} (hi : 1 ≤ i) {c : Nat × Nat}
    (hc : InBin (φs i) c → False) :
    DomOK (setAt dom (i - 1) ((getD' dom (i - 1)).erase c)) φs := by
  intro k h1 h4
  obtain ⟨b, hb, hφ⟩ := hd k h1 h4
  rw [getD'_setAt]
  split_ifs with e
  · obtain ⟨e1, -⟩ := e
    have hki : k = i := by omega
    subst hki
    have hbc : b ≠ c := fun h => hc (h ▸ hφ)
    exact ⟨b, (List.mem_erase_of_ne hbc).2 (e1 ▸ hb), hφ⟩
  · exact ⟨b, hb, hφ⟩

lemma domOK_refine {dom : Dom} {φs : Nat → ℝ} (hd : DomOK dom φs) (i : Nat) (_hi : 1 ≤ i) :
    DomOK (setAt dom (i - 1) ((getD' dom (i - 1)).flatMap refineB)) φs := by
  intro k h1 h4
  obtain ⟨b, hb, hφ⟩ := hd k h1 h4
  rw [getD'_setAt]
  split_ifs with e
  · obtain ⟨e1, -⟩ := e
    obtain ⟨c, hc, hφc⟩ := inBin_refine hφ
    exact ⟨c, List.mem_flatMap.2 ⟨b, e1 ▸ hb, hc⟩, hφc⟩
  · exact ⟨b, hb, hφ⟩

section sound
variable {south : Bool} {box : Box} {xs : Nat → ℝ} {tri : Nat → SphericalTriangle} {φs : Nat → ℝ}

lemma runStep_sound {tab : Tab} (hT : TabOK south box tab) (hb : BoxMem box xs) (hg : N5Far.Geo tri)
    (hs : N5Far.SpinOK south tri xs φs) {dom dom' : Dom}
    (hd : DomOK dom φs) (st : Step) (h : runStep south box tab dom st = some dom') : DomOK dom' φs := by
  cases st with
  | u i L idx w =>
    simp only [runStep] at h
    split_ifs at h with c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨h1, h4⟩, hw⟩ := c
    cases h
    refine domOK_erase hd h1 (fun hin => ?_)
    obtain ⟨y, hy0, hyi⟩ := t0OK_sound hT hb h4 hin hw
    exact N5Far.not_disjoint (hg.t0 _ hy0) (hs i h1 h4 _ hyi) (hg.disj 0 i (by omega) h4 (by omega))
  | b i L idx j ws =>
    simp only [runStep] at h
    split_ifs at h with c
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at c
    obtain ⟨⟨⟨⟨⟨h1, h4⟩, j1⟩, j4⟩, hij⟩, hall⟩ := c
    cases h
    refine domOK_erase hd h1 (fun hin => ?_)
    obtain ⟨b', hb', hφj⟩ := hd j j1 j4
    obtain ⟨w, hw⟩ := allPairs_mem _ ws hall b' hb'
    obtain ⟨y, hyi, hyj⟩ := pairOK_sound hT hb h4 j4 hin hφj hw
    exact N5Far.not_disjoint (hs i h1 h4 _ hyi) (hs j j1 j4 _ hyj) (hg.disj i j h4 j4 hij)
  | r i =>
    simp only [runStep] at h
    split_ifs at h with c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    cases h
    exact domOK_refine hd i c.1

lemma runStepsT_sound {tab : Tab} (hT : TabOK south box tab) (hb : BoxMem box xs) (hg : N5Far.Geo tri)
    (hs : N5Far.SpinOK south tri xs φs) :
    ∀ (sts : List Step) {dom dom' : Dom}, DomOK dom φs → runStepsT south box tab dom sts = some dom' →
      DomOK dom' φs
  | [], _, _, hd, h => by simp only [runStepsT, Option.some.injEq] at h; exact h ▸ hd
  | st :: sts, dom, dom', hd, h => by
    simp only [runStepsT] at h
    split at h
    · next d' hd' => exact runStepsT_sound hT hb hg hs sts (runStep_sound hT hb hg hs hd st hd') h
    · simp at h

lemma runSteps_sound (hb : BoxMem box xs) (hg : N5Far.Geo tri) (hs : N5Far.SpinOK south tri xs φs)
    (sts : List Step) {dom dom' : Dom} (hd : DomOK dom φs) (h : runSteps south box dom sts = some dom') :
    DomOK dom' φs :=
  runStepsT_sound (mkTab_ok south box dom sts) hb hg hs sts hd h

end sound

/-! ### the tree and its checker -/

lemma domOK_dom0s {φs : Nat → ℝ} (h : ∀ i, 1 ≤ i → i ≤ 4 → 0 ≤ φs i ∧ φs i ≤ 2 * π / 3) : DomOK dom0s φs := by
  intro i h1 h4
  have e : getD' dom0s (i - 1) = dom0 := by
    interval_cases i <;> rfl
  rw [e]; exact inBin_dom0 (h i h1 h4).1 (h i h1 h4).2

/-- **Generic soundness** (64-bit). -/
theorem chk_sound {Goal : Prop} {inCollar : Box → Bool} {killOK : Box → Nat → Nat → Nat → Bool}
    {xs : Nat → ℝ} {tri : Nat → SphericalTriangle} (hg : N5Far.Geo tri)
    (hspin : ∀ s : Bool, ∃ φs, N5Far.SpinOK s tri xs φs ∧ ∀ i, 1 ≤ i → i ≤ 4 → 0 ≤ φs i ∧ φs i ≤ 2 * π / 3)
    (hcol : ∀ box, BoxMem box xs → inCollar box = true → Goal)
    (hkill : ∀ box r a b, BoxMem box xs → killOK box r a b = true → False) :
    ∀ (T : Tree) (s : Bool) (box : Box) (dom : Dom) (φs : Nat → ℝ),
      chkWith inCollar killOK s box dom T = true → BoxMem box xs → N5Far.SpinOK s tri xs φs → DomOK dom φs → Goal
  | .collar, s, box, dom, φs, h, hb, _, _ => hcol box hb h
  | .kill r a b, s, box, dom, φs, h, hb, _, _ => (hkill box r a b hb h).elim
  | .ac steps t, s, box, dom, φs, h, hb, hs, hd => by
    simp only [chkWith] at h
    split at h
    · next d hd' => exact chk_sound hg hspin hcol hkill t s box d φs h hb hs (runSteps_sound hb hg hs steps hd hd')
    · simp at h
  | .empty i, s, box, dom, φs, h, hb, hs, hd => by
    simp only [chkWith, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨h1, h4⟩, he⟩ := h
    obtain ⟨b, hb', -⟩ := hd i h1 h4
    rw [he] at hb'; simp at hb'
  | .split d m l r, s, box, dom, φs, h, hb, hs, hd => by
    simp only [chkWith, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, hl⟩, hr⟩ := h
    rcases split_cover hb d m with h' | h'
    · exact chk_sound hg hspin hcol hkill l s _ dom φs hl h' hs hd
    · exact chk_sound hg hspin hcol hkill r s _ dom φs hr h' hs hd
  | .fresh s' t, s, box, dom, φs, h, hb, _, _ => by
    simp only [chkWith] at h
    obtain ⟨φs', hs', hr⟩ := hspin s'
    exact chk_sound hg hspin hcol hkill t s' box dom0s φs' h hb hs' (domOK_dom0s hr)

/-- **Coverage (standalone form).** The leaves of a tree cover its root box. -/
def leafBoxes : Box → Tree → List (Box × Tree)
  | box, .ac _ t => leafBoxes box t
  | box, .fresh _ t => leafBoxes box t
  | box, .split d m l r => leafBoxes (setHi box d m) l ++ leafBoxes (setLo box d m) r
  | box, t => [(box, t)]

theorem leaves_cover : ∀ (T : Tree) (box : Box) (xs : Nat → ℝ), BoxMem box xs →
    ∃ p ∈ leafBoxes box T, BoxMem p.1 xs
  | .collar, box, xs, h => ⟨(box, .collar), by simp [leafBoxes], h⟩
  | .kill r a b, box, xs, h => ⟨(box, .kill r a b), by simp [leafBoxes], h⟩
  | .empty i, box, xs, h => ⟨(box, .empty i), by simp [leafBoxes], h⟩
  | .ac _ t, box, xs, h => by simpa [leafBoxes] using leaves_cover t box xs h
  | .fresh _ t, box, xs, h => by simpa [leafBoxes] using leaves_cover t box xs h
  | .split d m l r, box, xs, h => by
    rcases split_cover h d m with h' | h'
    · obtain ⟨p, hp, hm⟩ := leaves_cover l _ xs h'
      exact ⟨p, by simp [leafBoxes, hp], hm⟩
    · obtain ⟨p, hp, hm⟩ := leaves_cover r _ xs h'
      exact ⟨p, by simp [leafBoxes, hp], hm⟩

end N5F64
