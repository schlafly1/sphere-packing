/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Sound
/-!
# Soundness of the E-form, diagonal dominance, and one chain link (`part_sound`)
-/
namespace N5Pilot

noncomputable section

def Aoff (x : ℕ × ℤ × ℤ) : ℝ := val (abs3 (x.2.1, x.2.2)).1 (abs3 (x.2.1, x.2.2)).2

lemma Aoff_ge (x : ℕ × ℤ × ℤ) : |val x.2.1 x.2.2| ≤ Aoff x := abs3_ge (x.2.1, x.2.2)
lemma Aoff_nonneg (x : ℕ × ℤ × ℤ) : 0 ≤ Aoff x := abs3_nonneg _

def mg (bs : List ℕ) (y : ℕ → ℝ) (j : ℕ) : ℝ := mon (getN bs j) y

/-- value of one E row: `d m_i^2 + Σ 2 e_x m_i m_{j_x}` -/
def Fr (bs : List ℕ) (y : ℕ → ℝ) (r : ERow) : ℝ :=
  val r.d.1 r.d.2 * mg bs y r.i ^ 2 +
    (r.offs.map (fun x => 2 * val x.2.1 x.2.2 * mg bs y r.i * mg bs y x.1)).sum

lemma val_add3 (x z : ℤ × ℤ) : val (add3 x z).1 (add3 x z).2 = val x.1 x.2 + val z.1 z.2 :=
  val_add _ _ _ _

lemma val_sumAbs : ∀ offs : List (ℕ × ℤ × ℤ),
    val (sumAbs offs).1 (sumAbs offs).2 = (offs.map Aoff).sum := by
  intro offs; induction offs with
  | nil => exact val_zero
  | cons x xs ih =>
    have e : sumAbs (x :: xs) = add3 (abs3 (x.2.1, x.2.2)) (sumAbs xs) := rfl
    rw [e, val_add3, ih]; rfl

lemma val_colLoad (j : ℕ) : ∀ R : List ERow, val (colLoad R j).1 (colLoad R j).2 =
    (R.map (fun r => ((r.offs.filter (fun x => x.1 == j)).map Aoff).sum)).sum := by
  intro R; induction R with
  | nil => exact val_zero
  | cons r R ih =>
    have e : colLoad (r :: R) j = add3 (sumAbs (r.offs.filter (fun x => x.1 == j))) (colLoad R j) := rfl
    rw [e, val_add3, ih, val_sumAbs]; rfl

lemma getN_ds : ∀ (bs : List ℕ) (j : ℕ), ds 12 (getN bs j) ≤ maxds bs := by
  intro bs; induction bs with
  | nil => intro j; show ds 12 0 ≤ _; simp [ds]
  | cons b bs ih =>
    intro j
    cases j with
    | zero => show ds 12 b ≤ _; exact ds_le_maxds _ _ (List.mem_cons_self ..)
    | succ j =>
      show ds 12 (getN bs j) ≤ _
      refine le_trans (ih j) ?_
      simp only [maxds, List.foldr_cons]; exact le_max_right _ _

lemma addOff_sound (bs : List ℕ) (y : ℕ → ℝ) (bi : ℕ) (hbi : ds 12 bi ≤ maxds bs)
    (hM : 2 * maxds bs ≤ 7) : ∀ (offs : List (ℕ × ℤ × ℤ)) (t : Tr), noBad (addOff bs bi offs t) →
    noBad t ∧ ev 12 (addOff bs bi offs t) y =
      ev 12 t y + (offs.map (fun x => 2 * val x.2.1 x.2.2 * mon bi y * mg bs y x.1)).sum := by
  intro offs; induction offs with
  | nil => intro t h; exact ⟨h, by simp [addOff]⟩
  | cons x xs ih =>
    intro t h
    have e : addOff bs bi (x :: xs) t = addOff bs bi xs (upd t (bi + getN bs x.1) (2 * x.2.1) (2 * x.2.2)) := rfl
    rw [e] at h ⊢
    obtain ⟨h1, r1⟩ := ih _ h
    obtain ⟨h2, r2⟩ := upd_sound t _ _ _ y h1
    refine ⟨h2, ?_⟩
    have := getN_ds bs x.1
    rw [r1, r2, val_smul, mon_add y (by omega)]
    simp only [List.map_cons, List.sum_cons, mg]; push_cast; ring

lemma addE_sound (bs : List ℕ) (y : ℕ → ℝ) (hM : 2 * maxds bs ≤ 7) :
    ∀ (rows : List ERow) (t : Tr), noBad (addE bs rows t) →
    noBad t ∧ ev 12 (addE bs rows t) y = ev 12 t y + (rows.map (Fr bs y)).sum := by
  intro rows; induction rows with
  | nil => intro t h; exact ⟨h, by simp [addE]⟩
  | cons r R ih =>
    intro t h
    have e : addE bs (r :: R) t =
        addE bs R (addOff bs (getN bs r.i) r.offs (upd t (getN bs r.i + getN bs r.i) r.d.1 r.d.2)) := rfl
    rw [e] at h ⊢
    obtain ⟨h1, r1⟩ := ih _ h
    have hg := getN_ds bs r.i
    obtain ⟨h2, r2⟩ := addOff_sound bs y (getN bs r.i) hg hM r.offs _ h1
    obtain ⟨h3, r3⟩ := upd_sound t _ _ _ y h2
    refine ⟨h3, ?_⟩
    rw [r1, r2, r3, mon_add y (by omega)]
    simp only [List.map_cons, List.sum_cons, Fr, mg]; ring

/-! ### Diagonal dominance -/

/-- `ddOK n rows = goDD n rows rows 0` (definitionally) -/
def goDD (n : ℕ) (R0 : List ERow) : List ERow → ℕ → Bool
  | [], k => k == n
  | r :: R, k =>
    (r.i == k) && (r.offs.all (fun x => decide (r.i < x.1) && decide (x.1 < n))) &&
      (let l := add3 (sumAbs r.offs) (colLoad R0 r.i); nonneg3 (r.d.1 - l.1) (r.d.2 - l.2)) &&
      goDD n R0 R (k + 1)

lemma ddOK_eq (n : ℕ) (R0 : List ERow) : ∀ (R : List ERow) (k : ℕ),
    (List.rec (motive := fun _ => ℕ → Bool) (fun k => k == n)
      (fun r _ ih k =>
        (r.i == k) && (r.offs.all (fun x => decide (r.i < x.1) && decide (x.1 < n))) &&
        (let l := add3 (sumAbs r.offs) (colLoad R0 r.i); nonneg3 (r.d.1 - l.1) (r.d.2 - l.2)) && ih (k + 1))
      R k : Bool) = goDD n R0 R k := by
  intro R; induction R with
  | nil => intro k; rfl
  | cons r R ih => intro k; simp only [goDD]; rw [← ih]

lemma goDD_spec (n : ℕ) (R0 : List ERow) : ∀ (R : List ERow) (k : ℕ), goDD n R0 R k = true →
    (∀ r ∈ R, ∀ x ∈ r.offs, x.1 < n) ∧ (∀ j, k ≤ j → j < n → ∃ r ∈ R, r.i = j) ∧
    (∀ r ∈ R, 0 ≤ val r.d.1 r.d.2 - (r.offs.map Aoff).sum -
        (R0.map (fun r' => ((r'.offs.filter (fun x => x.1 == r.i)).map Aoff).sum)).sum) := by
  intro R; induction R with
  | nil =>
    intro k h
    simp only [goDD, beq_iff_eq] at h
    refine ⟨by simp, fun j h1 h2 => by omega, by simp⟩
  | cons r R ih =>
    intro k h
    simp only [goDD, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, ho⟩, hn⟩, hR⟩ := h
    obtain ⟨i1, i2, i3⟩ := ih _ hR
    have hv := nonneg3_sound hn
    rw [val_sub, val_add3, val_sumAbs, val_colLoad] at hv
    refine ⟨?_, ?_, ?_⟩
    · intro r' hr' x hx
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact (ho x hx).2
      · exact i1 r' hr' x hx
    · intro j h1 h2
      by_cases hj : j = k
      · exact ⟨r, List.mem_cons_self .., by rw [hi, hj]⟩
      · obtain ⟨r', hr', e⟩ := i2 j (by omega) h2
        exact ⟨r', List.mem_cons_of_mem _ hr', e⟩
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · linarith
      · exact i3 r' hr'

lemma two_mul_ge (v A a b : ℝ) (hA : |v| ≤ A) : -(A * (a ^ 2 + b ^ 2)) ≤ 2 * v * a * b := by
  have h1 : -(|v| * (a ^ 2 + b ^ 2)) ≤ 2 * v * a * b := by
    rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hv]; nlinarith [mul_nonneg hv (sq_nonneg (a + b))]
    · rw [abs_of_neg hv]; nlinarith [mul_nonneg (le_of_lt (neg_pos.mpr hv)) (sq_nonneg (a - b))]
  nlinarith [mul_le_mul_of_nonneg_right hA (add_nonneg (sq_nonneg a) (sq_nonneg b))]

lemma offs_lower (bs : List ℕ) (y : ℕ → ℝ) (a : ℝ) : ∀ offs : List (ℕ × ℤ × ℤ),
    -((offs.map Aoff).sum * a ^ 2) - (offs.map (fun x => Aoff x * mg bs y x.1 ^ 2)).sum ≤
      (offs.map (fun x => 2 * val x.2.1 x.2.2 * a * mg bs y x.1)).sum := by
  intro offs; induction offs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := two_mul_ge (val x.2.1 x.2.2) (Aoff x) a (mg bs y x.1) (Aoff_ge x)
    nlinarith

lemma Fr_lower (bs : List ℕ) (y : ℕ → ℝ) (r : ERow) :
    (val r.d.1 r.d.2 - (r.offs.map Aoff).sum) * mg bs y r.i ^ 2 -
      (r.offs.map (fun x => Aoff x * mg bs y x.1 ^ 2)).sum ≤ Fr bs y r := by
  have := offs_lower bs y (mg bs y r.i) r.offs
  unfold Fr; nlinarith

lemma sum_swap {α β : Type} (F : α → β → ℝ) : ∀ (l1 : List α) (l2 : List β),
    (l1.map (fun a => (l2.map (F a)).sum)).sum = (l2.map (fun b => (l1.map (fun a => F a b)).sum)).sum := by
  intro l1; induction l1 with
  | nil => intro l2; simp
  | cons a l1 ih => intro l2; simp only [List.map_cons, List.sum_cons]; rw [ih, ← List.sum_map_add]

lemma filter_mul (bs : List ℕ) (y : ℕ → ℝ) (j : ℕ) : ∀ offs : List (ℕ × ℤ × ℤ),
    ((offs.filter (fun x => x.1 == j)).map Aoff).sum * mg bs y j ^ 2 =
      ((offs.filter (fun x => x.1 == j)).map (fun x => Aoff x * mg bs y x.1 ^ 2)).sum := by
  intro offs; induction offs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x.1 = j
    · simp only [List.filter_cons, hx, beq_self_eq_true, ite_true, List.map_cons, List.sum_cons]
      rw [← ih]; ring
    · have : (x.1 == j) = false := by simpa using hx
      simp only [List.filter_cons, this, Bool.false_eq_true, ite_false]; exact ih

/-- each entry is counted at least once by the column loads -/
lemma col_cover (bs : List ℕ) (y : ℕ → ℝ) (rows : List ERow) : ∀ offs : List (ℕ × ℤ × ℤ),
    (∀ x ∈ offs, ∃ r ∈ rows, r.i = x.1) →
    (offs.map (fun x => Aoff x * mg bs y x.1 ^ 2)).sum ≤
      (rows.map (fun r => ((offs.filter (fun x => x.1 == r.i)).map
        (fun x => Aoff x * mg bs y x.1 ^ 2)).sum)).sum := by
  intro offs; induction offs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hc
    have hsplit : (rows.map (fun r => (((x :: xs).filter (fun z => z.1 == r.i)).map
        (fun z => Aoff z * mg bs y z.1 ^ 2)).sum)) =
        rows.map (fun r => (if x.1 = r.i then Aoff x * mg bs y x.1 ^ 2 else 0) +
          ((xs.filter (fun z => z.1 == r.i)).map (fun z => Aoff z * mg bs y z.1 ^ 2)).sum) := by
      apply List.map_congr_left; intro r _
      by_cases h : x.1 = r.i
      · simp [h]
      · have : (x.1 == r.i) = false := by simpa using h
        simp [this, h]
    rw [hsplit, List.sum_map_add]
    simp only [List.map_cons, List.sum_cons]
    have i1 := ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    obtain ⟨r, hr, e⟩ := hc x (List.mem_cons_self ..)
    have w0 : 0 ≤ Aoff x * mg bs y x.1 ^ 2 := mul_nonneg (Aoff_nonneg x) (sq_nonneg _)
    have i2 : Aoff x * mg bs y x.1 ^ 2 ≤
        (rows.map (fun r => if x.1 = r.i then Aoff x * mg bs y x.1 ^ 2 else 0)).sum := by
      have hmem : (if x.1 = r.i then Aoff x * mg bs y x.1 ^ 2 else 0) ∈
          rows.map (fun r => if x.1 = r.i then Aoff x * mg bs y x.1 ^ 2 else 0) := List.mem_map_of_mem hr
      have := List.single_le_sum (fun z hz => by
        obtain ⟨r', _, rfl⟩ := List.mem_map.mp hz
        split_ifs <;> simp [w0]) _ hmem
      simpa [e] using this
    linarith

lemma sum_nonneg_map {α : Type} (f : α → ℝ) : ∀ l : List α, (∀ a ∈ l, 0 ≤ f a) → 0 ≤ (l.map f).sum := by
  intro l h; exact List.sum_nonneg (fun z hz => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz; exact h a ha)

lemma sum_le_map {α : Type} (f g : α → ℝ) : ∀ l : List α, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
  intro l; induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h; simp only [List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)); linarith

lemma sum_add_sub {α : Type} (f g k : α → ℝ) : ∀ l : List α,
    (l.map f).sum + (l.map g).sum - (l.map k).sum = (l.map (fun a => f a + g a - k a)).sum := by
  intro l; induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

theorem dd_nonneg (bs : List ℕ) (y : ℕ → ℝ) (n : ℕ) (rows : List ERow) (h : ddOK n rows = true) :
    0 ≤ (rows.map (Fr bs y)).sum := by
  have h' : goDD n rows rows 0 = true := by rw [← ddOK_eq]; exact h
  obtain ⟨s1, s2, s3'⟩ := goDD_spec n rows rows 0 h'
  have cover : ∀ r ∈ rows, ∀ x ∈ r.offs, ∃ r' ∈ rows, r'.i = x.1 :=
    fun r hr x hx => s2 x.1 (Nat.zero_le _) (s1 r hr x hx)
  set W : ℕ × ℤ × ℤ → ℝ := fun x => Aoff x * mg bs y x.1 ^ 2 with hW
  set C : ERow → ℝ := fun r =>
    (rows.map (fun r' => ((r'.offs.filter (fun x => x.1 == r.i)).map Aoff).sum)).sum with hC
  -- step 1: rowwise lower bound
  have L1 := sum_le_map (fun r => (val r.d.1 r.d.2 - (r.offs.map Aoff).sum) * mg bs y r.i ^ 2 -
    (r.offs.map W).sum) (Fr bs y) rows (fun r _ => Fr_lower bs y r)
  -- step 2: total entry weight ≤ Σ_r C_r m_r^2
  have L2 : (rows.map (fun r => (r.offs.map W).sum)).sum ≤ (rows.map (fun r => C r * mg bs y r.i ^ 2)).sum := by
    have e1 : (rows.map (fun r => C r * mg bs y r.i ^ 2)) =
        rows.map (fun r => (rows.map (fun r' => ((r'.offs.filter (fun x => x.1 == r.i)).map W).sum)).sum) := by
      apply List.map_congr_left; intro r _
      simp only [hC]; rw [← List.sum_map_mul_right]
      congr 1; apply List.map_congr_left; intro r' _; exact filter_mul bs y r.i r'.offs
    have e3 : (rows.map (fun r => (rows.map (fun r' : ERow =>
          ((r'.offs.filter (fun x => x.1 == r.i)).map W).sum)).sum)).sum =
        (rows.map (fun r' : ERow => (rows.map (fun r : ERow =>
          ((r'.offs.filter (fun x => x.1 == r.i)).map W).sum)).sum)).sum :=
      sum_swap (fun (r r' : ERow) => ((r'.offs.filter (fun x => x.1 == r.i)).map W).sum) rows rows
    rw [e1, e3]
    exact sum_le_map _ _ rows (fun r' hr' => col_cover bs y rows r'.offs (cover r' hr'))
  -- step 3: diagonal dominance
  have L3 : 0 ≤ (rows.map (fun r => (val r.d.1 r.d.2 - (r.offs.map Aoff).sum - C r) * mg bs y r.i ^ 2)).sum :=
    sum_nonneg_map _ rows (fun r hr => mul_nonneg (s3' r hr) (sq_nonneg _))
  have e2 : (rows.map (fun r => (val r.d.1 r.d.2 - (r.offs.map Aoff).sum - C r) * mg bs y r.i ^ 2)).sum =
      (rows.map (fun r => (val r.d.1 r.d.2 - (r.offs.map Aoff).sum) * mg bs y r.i ^ 2 -
        (r.offs.map W).sum)).sum + (rows.map (fun r => (r.offs.map W).sum)).sum -
        (rows.map (fun r => C r * mg bs y r.i ^ 2)).sum := by
    rw [sum_add_sub]; congr 1; apply List.map_congr_left; intro r _; ring
  linarith

/-! ### One chain link -/

theorem part_sound (blocks : List Block) (bs : List ℕ) (erows : List ERow) (inH outH : Poly)
    (y : ℕ → ℝ) (hc : checkPart blocks bs erows inH outH = true) (hd : degOK blocks bs = true)
    (hp : ∀ B ∈ blocks, 0 ≤ evp B.p y) : evp inH y ≤ evp outH y := by
  simp only [checkPart, checkClique, Bool.and_eq_true] at hc
  simp only [degOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
  obtain ⟨hz, hdd⟩ := hc
  obtain ⟨hb, hM⟩ := hd
  obtain ⟨n1, z1⟩ := allZero_sound _ hz
  obtain ⟨n2, r2⟩ := addPoly_sound y _ _ n1
  obtain ⟨n3, r3⟩ := addE_sound bs y hM erows _ n2
  obtain ⟨_, r4⟩ := addBlocks_sound y blocks hb hp _ n3
  have h0 := z1 12 y
  have hF := dd_nonneg bs y _ erows hdd
  rw [r2, r3] at h0
  rw [ev_nil] at r4
  simp only [evp_append, evp_negP] at h0
  linarith

/-! ### Generic instantiation helpers (shared by all slabs) -/

lemma box_nonneg (d i : ℕ) (y : ℕ → ℝ) (hi : i < 12) (h : |y i| ≤ 1) : 0 ≤ evp (pBoxG d i) y := by
  rw [evp_pBoxG d i y hi]
  have : y i ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact h
  have : (0:ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

lemma slab_nonneg (d k : ℕ) (s An : ℤ) (A : ℝ) (y : ℕ → ℝ) (hk : k < 12) (hA : (An : ℝ) = d * A)
    (h : A ≤ s * y k) : 0 ≤ evp (pSlabG d k s An) y := by
  rw [evp_pSlabG d k s An y hk, hA]
  have : (0:ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

lemma one_nonneg' (d : ℕ) (y : ℕ → ℝ) : 0 ≤ evp (pOneG d) y := by
  rw [evp_pOneG]; exact Nat.cast_nonneg d

lemma blocks_nonneg (y : ℕ → ℝ) (blocks : List Block) (ps : List Poly) (hmap : blocks.map Block.p = ps)
    (h : List.Forall (fun p => 0 ≤ evp p y) ps) : ∀ B ∈ blocks, 0 ≤ evp B.p y := by
  intro B hB
  have hm : B.p ∈ ps := hmap ▸ List.mem_map_of_mem hB
  exact (List.forall_iff_forall_mem.mp h) _ hm

end

end N5Pilot
