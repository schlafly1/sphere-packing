/-
  Compact string encoding of row chunks. Large `List (ℚ × CT)` literals are very expensive to
  elaborate and compile; instead a chunk is a String of integers decoded by `decodeCells`
  (a plain Lean function, so `native_decide` on `cellsOK … (decodeCells str)` checks exactly the
  decoded data; a malformed string decodes to `[]`, which then fails `keysOK`).
  Format: per column `bn bd m`, then m cells `sn sd tree`; tree = `0 cell(10) ZV×7(21) D Dp E`
  | `1 cell(10)` | `2 cell(10) child×8` (children in (i,j,k) lexicographic order, false < true).
-/
module

public import SphereTriangles.TableRows
public meta import SphereTriangles.TableRows


@[expose] public section

namespace SphereTriangles.AtomGlue
open AtomCore

abbrev P := StateT (List Int) Option

def nxt : P Int := fun l => match l with | [] => none | x :: r => some (x, r)
def rat : P ℚ := do let n ← nxt; let d ← nxt; pure ((n : ℚ) / d)
def zv : P ZV := do let x ← nxt; let y ← nxt; let z ← nxt; pure (mk3 x y z)
def cellP : P Cell := do
  let b ← rat; let d ← rat; let s ← rat; let h ← rat; let w ← rat; pure ⟨b, d, s, h, w⟩

def repP {α} (p : P α) : Nat → P (List α)
  | 0 => pure []
  | n + 1 => do let x ← p; let r ← repP p n; pure (x :: r)

def atomP (c : Cell) : P CT := do
  let a0 ← zv; let a1 ← zv; let a2 ← zv; let b0 ← zv; let b1 ← zv; let b2 ← zv; let p ← zv
  let D ← nxt; let Dp ← nxt; let E ← nxt
  pure (.atom c ![a0, a1, a2] ![b0, b1, b2] p D Dp E)

def mkSplit (c : Cell) (ch : List CT) : CT :=
  .split c (fun i j k => ch.getD (4 * i.toNat + 2 * j.toNat + k.toNat) (.resid c))

def treeP : Nat → P CT
  | 0 => failure
  | n + 1 => fun l => match nxt l with
    | none => none
    | some (t, l) => match cellP l with
      | none => none
      | some (c, l) =>
        if t == 0 then atomP c l
        else if t == 1 then some (.resid c, l)
        else match repP (treeP n) 8 l with
          | none => none
          | some (ch, l) => some (mkSplit c ch, l)

def colP : P (ℚ × List (ℚ × CT)) := do
  let b ← rat; let m ← nxt
  let cs ← repP (do let s ← rat; let t ← treeP 64; pure (s, t)) m.toNat
  pure (b, cs)

def ints (s : String) : List Int := (s.splitOn " ").filterMap String.toInt?

def decodeGo : List Int → Nat → List (ℚ × List (ℚ × CT))
  | [], _ => []
  | _, 0 => []
  | l, n + 1 => match colP l with
    | some (c, r) => c :: decodeGo r n
    | none => []

def decodeCells (s : String) : List (ℚ × List (ℚ × CT)) :=
  let l := ints s; decodeGo l l.length

end SphereTriangles.AtomGlue
