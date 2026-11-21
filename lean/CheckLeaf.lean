/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Builds the `LT` tree of a leaf log (roots file + shard files, keyed by path) and runs
   `LT.check` (see `LT.sound`), then lists the remaining obligations by kind and reason.
   Untrusted runner (compiled); a theorem version would go through native_decide as in Certs/.
   Usage: lake env lean --run CheckLeaf.lean ROOTS LEAF... -/
module

public import SphereTriangles.LeafTree
public meta import SphereTriangles.LeafTree

@[expose] public section

open SphereTriangles.Leaf

/-- Exact rational value of a Python float repr ("1.25", "1e-05", "-3.5e+20", "0.0"). -/
def parseF (s : String) : Option ℚ := do
  let s := ((s.trimAscii.copy.replace "np.float64(" "").replace ")" "")
  let (neg, s) := if s.startsWith "-" then (true, s.drop 1) else (false, s)
  let (man, ex) := match s.splitOn "e" with
    | [m] => (m, (0 : Int))
    | [m, e] => (m, (e.replace "+" "").toInt?.getD 0)
    | _ => (s, 0)
  let (ip, fp) := match man.splitOn "." with
    | [a] => (a, "")
    | [a, b] => (a, b)
    | _ => (man, "")
  let n ← (ip ++ fp).toNat?
  let e : Int := ex - fp.length
  let v : ℚ := if e ≥ 0 then (n : ℚ) * 10 ^ e.toNat else (n : ℚ) / 10 ^ (-e).toNat
  pure (if neg then -v else v)

def box (ws : List String) : Option Box := do
  let xs ← ws.mapM parseF
  pure ⟨xs.take 8, xs.drop 8⟩

abbrev Tbl := Std.HashMap String (List (List String))

instance : Inhabited LT := ⟨.small ⟨[], []⟩⟩

mutual
partial def build (t : Tbl) (p : String) (inp : Box) : LT :=
  buildL t p inp (t.getD (if p.isEmpty then "-" else p) [])

partial def buildL (t : Tbl) (p : String) (inp : Box) : List (List String) → LT
  | ("P" :: _ :: ws) :: rest =>
      match box (ws.take 16), box (ws.drop 16) with
      | some a, some c => .peel a c (buildL t p c rest)
      | _, _ => .kill inp "parse"
  | ("K" :: _ :: r :: ws) :: _ => match box ws with
      | some b => .kill b r
      | none => .kill inp "parse"
  | ("C" :: _ :: ws) :: _ => (box ws).map .collar |>.getD (.kill inp "parse")
  | ("V" :: _ :: ws) :: _ => (box ws).map .small |>.getD (.kill inp "parse")
  | ("S" :: _ :: k :: m :: ws) :: _ =>
      match k.toNat?, parseF m, box ws with
      | some k, some m, some b =>
        if h : k < 8 then
          .split b ⟨k, h⟩ m (build t (p ++ "0") ⟨b.lo, b.hi.set k m⟩)
            (build t (p ++ "1") ⟨b.lo.set k m, b.hi⟩)
        else .kill inp "parse"
      | _, _, _ => .kill inp "parse"
  | _ => .kill inp "missing"
end

def count : LT → Std.HashMap String Nat → Std.HashMap String Nat
  | .kill _ r, m => m.insert ("K:" ++ r) (m.getD ("K:" ++ r) 0 + 1)
  | .collar _, m => m.insert "C" (m.getD "C" 0 + 1)
  | .small _, m => m.insert "V" (m.getD "V" 0 + 1)
  | .split _ _ _ l r, m => count r (count l (m.insert "S" (m.getD "S" 0 + 1)))
  | .peel _ _ t, m => count t (m.insert "P" (m.getD "P" 0 + 1))

def main (args : List String) : IO UInt32 := do
  let mut t : Tbl := {}
  for f in args do
    for l in (← IO.FS.readFile f).splitOn "\n" do
      let ws := (l.trimAscii.copy.splitOn " ").filter (· ≠ "")
      match ws with
      | _ :: p :: _ => if !l.startsWith "#" then t := t.insert p (t.getD p [] ++ [ws])
      | _ => pure ()
  -- root: its input box is not logged; use the root's own (tightened) box
  let rootBox := match t.getD "-" [] with
    | (("S" :: _ :: _ :: _ :: ws) :: _) => (box ws).getD ⟨[], []⟩
    | _ => ⟨[], []⟩
  let tr := build t "" rootBox
  let ok := tr.check rootBox
  IO.println s!"check={ok} nodes: {(count tr {}).toList}"
  return (if ok then 0 else 1)
