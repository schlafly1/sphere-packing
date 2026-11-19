/-
  Per-row splitting of `Table.ok`: a table assembled from rows `(d₀, f)` (each row has its own
  cell-tree function `f b s`) is OK once the head checks (inradius, three axis covers) and every
  row's `rowOK` check pass. Each `rowOK` is proved in its own module by native_decide.
-/
module

public import SphereTriangles.TableCert
public meta import SphereTriangles.TableCert


@[expose] public section

namespace SphereTriangles.AtomGlue
open IV

def rowOK (hd w : ℚ) (bs ss : List ℚ) (d₀ : ℚ) (f : ℚ → ℚ → CT) : Bool :=
  bs.all (fun b₀ => ss.all (fun s₀ =>
    decide ((f b₀ s₀).cell = ⟨b₀, d₀, s₀, hd, w⟩) && (f b₀ s₀).check))

def headOK (k : ℕ) (q hd w : ℚ) (ds bs ss : List ℚ) : Bool :=
  decide (0 ≤ q) && decide (q ≤ 1) && decide (0 ≤ (csK k q).1.hi) &&
  decide ((csK k q).1.hi ^ 2 ≤ 3 / 7) &&
  coverOK hd tpu (13 / 10 * q) ds && coverOK w 0 (-tpu) bs && coverOK w tpu 0 ss

def lookup (rows : List (ℚ × (ℚ → ℚ → CT))) (d b s : ℚ) : CT :=
  match rows.find? (fun r => decide (r.1 = d)) with
  | some r => r.2 b s
  | none => .resid ⟨0, 0, 0, 0, 0⟩

def Table.ofRows (k : ℕ) (q hd w : ℚ) (bs ss : List ℚ) (rows : List (ℚ × (ℚ → ℚ → CT))) : Table :=
  ⟨k, q, hd, w, rows.map Prod.fst, bs, ss, lookup rows⟩

theorem Table.ofRows_ok (k : ℕ) (q hd w : ℚ) (bs ss : List ℚ) (rows : List (ℚ × (ℚ → ℚ → CT)))
    (hh : headOK k q hd w (rows.map Prod.fst) bs ss = true)
    (hr : ∀ r ∈ rows, rowOK hd w bs ss r.1 r.2 = true) :
    (Table.ofRows k q hd w bs ss rows).ok = true := by
  simp only [Table.ok, Table.ofRows, headOK, Bool.and_eq_true, List.all_eq_true] at hh ⊢
  refine ⟨hh, ?_⟩
  intro d₀ hd₀ b₀ hb₀ s₀ hs₀
  obtain ⟨r, hr0, rfl⟩ := List.mem_map.1 hd₀
  obtain ⟨r', hr'⟩ : ∃ r', rows.find? (fun x => decide (x.1 = r.1)) = some r' := by
    cases h : rows.find? (fun x => decide (x.1 = r.1)) with
    | none => exact absurd hr0 (by
        have := List.find?_eq_none.1 h r; simpa using this)
    | some r' => exact ⟨r', rfl⟩
  have hmem := List.mem_of_find?_eq_some hr'
  have hkey : r'.1 = r.1 := by simpa using List.find?_some hr'
  have hrow := hr r' hmem
  simp only [rowOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrow
  have := hrow b₀ hb₀ s₀ hs₀
  simp only [Table.gridOK, lookup, hr', Bool.and_eq_true, decide_eq_true_eq]
  rw [← hkey]; exact this

/-! Chunked rows: a row given as an explicit cell list, checked chunk by chunk. -/

def cellsOK (hd w d₀ : ℚ) (cells : List (ℚ × List (ℚ × CT))) : Bool :=
  cells.all (fun c => c.2.all (fun e => decide (e.2.cell = ⟨c.1, d₀, e.1, hd, w⟩) && e.2.check))

lemma cellsOK_append (hd w d₀ : ℚ) (a b : List (ℚ × List (ℚ × CT))) :
    cellsOK hd w d₀ (a ++ b) = (cellsOK hd w d₀ a && cellsOK hd w d₀ b) := by
  simp [cellsOK, List.all_append]

def keysOK (bs ss : List ℚ) (cells : List (ℚ × List (ℚ × CT))) : Bool :=
  decide (cells.map Prod.fst = bs) && cells.all (fun c => decide (c.2.map Prod.fst = ss))

def cellsF (cells : List (ℚ × List (ℚ × CT))) (b s : ℚ) : CT :=
  (((cells.find? (·.1 = b)).bind (fun r => r.2.find? (·.1 = s))).map (·.2)).getD
    (.resid ⟨0, 0, 0, 0, 0⟩)

lemma find_key {α : Type} {l : List (ℚ × α)} {x : ℚ} (hx : x ∈ l.map Prod.fst) :
    ∃ r, l.find? (fun r => decide (r.1 = x)) = some r ∧ r ∈ l ∧ r.1 = x := by
  cases h : l.find? (fun r => decide (r.1 = x)) with
  | none =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have := List.find?_eq_none.1 h r hr; simp at this
  | some r => exact ⟨r, rfl, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem rowOK_of_cells (hd w d₀ : ℚ) (bs ss : List ℚ) (cells : List (ℚ × List (ℚ × CT)))
    (hk : keysOK bs ss cells = true) (hc : cellsOK hd w d₀ cells = true) :
    rowOK hd w bs ss d₀ (cellsF cells) = true := by
  simp only [keysOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
  simp only [cellsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [rowOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro b hb s hs
  obtain ⟨r, hr, hrm, rfl⟩ := find_key (hk.1 ▸ hb)
  obtain ⟨e, he, hem, rfl⟩ := find_key ((hk.2 r hrm) ▸ hs)
  have := hc r hrm e hem
  simp only [cellsF, hr, he, Option.bind_some, Option.map_some, Option.getD_some]
  exact this

end SphereTriangles.AtomGlue
