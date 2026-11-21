/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.QChk
/-!
# The box tree, the spin-domain elimination, and the generic soundness theorem

* `Tree`: a certificate tree. `split d m l r` bisects coordinate `d` at the fixed-point value `m` (children
  `[lo, m]` and `[m, hi]`; any `m` is allowed, so collar clipping and midpoint bisection are both covered);
  leaves are `collar` (box inside the 6° collar), `kill r a b` (a spin-free test), and `empty i` (the spin domain
  of triangle `i` has been emptied by the `ac` steps above it); `ac steps t` runs spin eliminations (inherited by
  the subtree, as in `rfar`), `fresh s t` resets the spin domains and selects the standard (`s = false`) or south
  frame.
* **Coverage** (`split_cover`, `chk_sound`): every point of a box lies in one of the two children of a split.
* `chk_sound`: the generic soundness theorem. Its hypotheses are exactly the geometric facts the leaves use (the
  collar test and the spin-free tests are discharged in `N5Far.Main`).
-/
namespace N5Far
open Real SphereTriangles Iv

/-! ### list helpers (structural, kernel friendly) -/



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


/-- **Coverage of a split**: a point of the parent box lies in the lower or the upper child. -/
theorem split_cover {box : Box} {xs : Nat → ℝ} (h : BoxMem box xs) (d : Nat) (m : Int) :
    BoxMem (setHi box d m) xs ∨ BoxMem (setLo box d m) xs := by
  rcases le_total (xs d) (R m) with hm | hm
  · left; intro j hj
    unfold setHi getB; rw [getAt_setAt]
    split_ifs with c
    · obtain ⟨rfl, -⟩ := c; exact ⟨(h j hj).1, hm⟩
    · exact h j hj
  · right; intro j hj
    unfold setLo getB; rw [getAt_setAt]
    split_ifs with c
    · obtain ⟨rfl, -⟩ := c; exact ⟨hm, (h j hj).2⟩
    · exact h j hj

/-! ### cells of a node -/



lemma frameI_south (s : Bool) (T Ψ : Iv) : (frameI s T Ψ).south = s := by cases s <;> rfl

lemma mem_T0N : NMem T0N 0 0 0 := by
  have h0 : (pt 0).Mem 0 := (mem_pt 0).of_eq R_zero
  have := mem_cellN (mem_frameI false h0 h0) h0
  rw [frameI_south] at this; unfold T0N; simpa [beta] using this

lemma cellOK_sound {south : Bool} {box : Box} {xs : Nat → ℝ} (hb : BoxMem box xs) {i : Nat} (hi : i ≤ 4)
    {φ : ℝ} {b : Nat × Nat} (hφ : InBin φ b) {w : W} (h : cellOK south box i b w = true) :
    ∀ k, 0 < dot (fnorm (xs (2 * i - 2)) (xs (2 * i - 1)) (φ + beta (south && i == 4) (xs (2 * i - 1))) k) (wv w) :=
  cellOKc_sound (hb _ (by omega)) (hb _ (by omega)) (mem_binIv hφ) h

/-! ### spin-domain elimination -/







/-- the spins `φs` place the triangles `tri i` (`i = 1..4`) at the box point `xs` -/
def SpinOK (south : Bool) (tri : Nat → SphericalTriangle) (xs : Nat → ℝ) (φs : Nat → ℝ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 4 →
    Covered (tri i) (xs (2 * i - 2)) (xs (2 * i - 1)) (φs i + beta (south && i == 4) (xs (2 * i - 1)))

/-- every spin lies in a live bin -/
def DomOK (dom : Dom) (φs : Nat → ℝ) : Prop := ∀ i, 1 ≤ i → i ≤ 4 → ∃ b ∈ getD' dom (i - 1), InBin (φs i) b

/-- the geometric context: `T₀` is the gauge cell, and distinct triangles have disjoint interiors -/
structure Geo (tri : Nat → SphericalTriangle) : Prop where
  t0 : Covered (tri 0) 0 0 0
  disj : ∀ a b, a ≤ 4 → b ≤ 4 → a ≠ b → DisjointInteriors (tri a) (tri b)

lemma getD'_setAt (dom : Dom) (n : Nat) (x : List (Nat × Nat)) (k : Nat) :
    getD' (setAt dom n x) k = if k = n ∧ n < dom.length then x else getD' dom k := getAt_setAt _ _ _ _ _

/-- the cell data, written with the separate definitions -/
def cdRef (s : Bool) (T Ψ Φ : Iv) : CD :=
  let N := cellN (frameI s (pt (midr T).1) (pt (midr Ψ).1)) (pt (midr Φ).1)
  let C := qCen (pt (midr T).1) (pt (midr Ψ).1)
  let At := qAt (pt (midr Ψ).1)
  let Ap := if s then addV ezI C else ezI
  ⟨N, Thunk.mk fun _ => ((crossI At N.1, crossI Ap N.1, crossI C N.1), (crossI At N.2.1, crossI Ap N.2.1, crossI C N.2.1),
      (crossI At N.2.2, crossI Ap N.2.2, crossI C N.2.2)),
    qRad T Ψ Φ, rhoI s (midr T).1 (qRad T Ψ Φ), ballD s T Ψ Φ⟩

/-- the shared-evaluation cell data agree with the separate definitions -/
lemma cdata_eq (s : Bool) (T Ψ Φ : Iv) : cdata s T Ψ Φ = cdRef s T Ψ Φ := by
  cases s <;> rfl

lemma cellOKd_cdata (s : Bool) (T Ψ Φ : Iv) (w : W) : cellOKd (cdata s T Ψ Φ) w = cellOKc s T Ψ Φ w := by
  rw [cdata_eq]; rfl

lemma qOKd_cdata (s : Bool) (T Ψ Φ : Iv) (rT : I3) (Q : QW) : qOKd (cdata s T Ψ Φ) rT Q = qOK s T Ψ Φ rT Q := by
  rw [cdata_eq]; rfl

lemma cdata_r (s : Bool) (T Ψ Φ : Iv) : (cdata s T Ψ Φ).r = qRad T Ψ Φ := by
  rw [cdata_eq]; rfl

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

lemma mkC_good (south : Bool) (box : Box) (F : List (Nat × Thunk FD)) (hF : ∀ e ∈ F, e.2.get = fdataOf south box e.1)
    (ks : List (Nat × (Nat × Nat))) : ∀ e ∈ mkC south box F ks, e.2.get = cdataOf south box e.1.1 e.1.2 := by
  intro e he
  simp only [mkC, List.mem_map] at he
  obtain ⟨k, -, rfl⟩ := he
  exact cdataT_eq south box F hF k.1 k.2

lemma mkTab_ok (south : Bool) (box : Box) (dom : Dom) (steps : List Step) : TabOK south box (mkTab south box dom steps) := by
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
    ∃ y, (∀ k, 0 < dot (fnorm (xs (2 * i - 2)) (xs (2 * i - 1)) (φi + beta (south && i == 4) (xs (2 * i - 1))) k) y) ∧
      (∀ k, 0 < dot (fnorm (xs (2 * j - 2)) (xs (2 * j - 1)) (φj + beta (south && j == 4) (xs (2 * j - 1))) k) y) := by
  cases w with
  | a w =>
    simp only [pairOK, hT i bi, hT j bj, cdataOf, cellOKd_cdata, Bool.and_eq_true] at h
    exact ⟨wv w, cellOK_sound hb hi hφi h.1, cellOK_sound hb hj hφj h.2⟩
  | q Q =>
    simp only [pairOK, hT i bi, hT j bj, cdataOf, qOKd_cdata, cdata_r, Bool.and_eq_true] at h
    exact qPair_sound (hb _ (by omega)) (hb _ (by omega)) (mem_binIv hφi) (hb _ (by omega)) (hb _ (by omega))
      (mem_binIv hφj) h.1 h.2

lemma t0OK_sound {south : Bool} {box : Box} {tab : Tab} (hT : TabOK south box tab) {xs : Nat → ℝ}
    (hb : BoxMem box xs) {i : Nat} (hi : i ≤ 4)
    {φi : ℝ} {bi : Nat × Nat} (hφi : InBin φi bi) {w : Wit} (h : t0OK south box tab i bi w = true) :
    ∃ y, (∀ k, 0 < dot (fnorm 0 0 0 k) y) ∧
      (∀ k, 0 < dot (fnorm (xs (2 * i - 2)) (xs (2 * i - 1)) (φi + beta (south && i == 4) (xs (2 * i - 1))) k) y) := by
  cases w with
  | a w =>
    simp only [t0OK, hT i bi, cdataOf, cellOKd_cdata, Bool.and_eq_true] at h
    exact ⟨wv w, posN_sound mem_T0N h.1, cellOK_sound hb hi hφi h.2⟩
  | q Q =>
    simp only [t0OK, t0D, hT i bi, cdataOf, qOKd_cdata, cdata_r, Bool.and_eq_true] at h
    obtain ⟨y, h0, h1⟩ := qPair_sound mem_zero' mem_zero' mem_zero' (hb _ (by omega)) (hb _ (by omega))
      (mem_binIv hφi) h.1 h.2
    refine ⟨y, fun k => ?_, h1⟩
    have := h0 k; simpa [beta] using this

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

lemma runStep_sound {tab : Tab} (hT : TabOK south box tab) (hb : BoxMem box xs) (hg : Geo tri)
    (hs : SpinOK south tri xs φs) {dom dom' : Dom}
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
    exact not_disjoint (hg.t0 _ hy0) (hs i h1 h4 _ hyi) (hg.disj 0 i (by omega) h4 (by omega))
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
    exact not_disjoint (hs i h1 h4 _ hyi) (hs j j1 j4 _ hyj) (hg.disj i j h4 j4 hij)
  | r i =>
    simp only [runStep] at h
    split_ifs at h with c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    cases h
    exact domOK_refine hd i c.1

lemma runStepsT_sound {tab : Tab} (hT : TabOK south box tab) (hb : BoxMem box xs) (hg : Geo tri)
    (hs : SpinOK south tri xs φs) :
    ∀ (sts : List Step) {dom dom' : Dom}, DomOK dom φs → runStepsT south box tab dom sts = some dom' → DomOK dom' φs
  | [], _, _, hd, h => by simp only [runStepsT, Option.some.injEq] at h; exact h ▸ hd
  | st :: sts, dom, dom', hd, h => by
    simp only [runStepsT] at h
    split at h
    · next d' hd' => exact runStepsT_sound hT hb hg hs sts (runStep_sound hT hb hg hs hd st hd') h
    · simp at h

lemma runSteps_sound (hb : BoxMem box xs) (hg : Geo tri) (hs : SpinOK south tri xs φs)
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

/-- **Generic soundness.** If the checker accepts a tree on a box containing `xs`, with spins `φs` that cover the
triangles and lie in live bins, then the goal holds, provided the collar test implies the goal and the spin-free
tests are sound, and spins in `[0, 2π/3]` exist in either frame (`tri_param`). -/
theorem chk_sound {Goal : Prop} {inCollar : Box → Bool} {killOK : Box → Nat → Nat → Nat → Bool}
    {xs : Nat → ℝ} {tri : Nat → SphericalTriangle} (hg : Geo tri)
    (hspin : ∀ s : Bool, ∃ φs, SpinOK s tri xs φs ∧ ∀ i, 1 ≤ i → i ≤ 4 → 0 ≤ φs i ∧ φs i ≤ 2 * π / 3)
    (hcol : ∀ box, BoxMem box xs → inCollar box = true → Goal)
    (hkill : ∀ box r a b, BoxMem box xs → killOK box r a b = true → False) :
    ∀ (T : Tree) (s : Bool) (box : Box) (dom : Dom) (φs : Nat → ℝ),
      chkWith inCollar killOK s box dom T = true → BoxMem box xs → SpinOK s tri xs φs → DomOK dom φs → Goal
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

/-- **Coverage (theorem 2, standalone form).** The leaves of a tree cover its root box: every point of the root
box lies in the box of some leaf reached by following the splits. -/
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

end N5Far
