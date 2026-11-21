/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Checks the d-range coverage of a spin table: `coverOK hd (2·π₂₀/3) (13/10·q) ds`, together with the
   hypotheses of `le_inradius 19 q` (so 13/10·q ≤ 1.3·r) — see `coverOK_sound`, `two_pi_div_three_le`.
   Usage: lake env lean --run CheckCover.lean FILE (from python/n5_cover_list.py) -/
module

public import SphereTriangles.BaseTri
public meta import SphereTriangles.BaseTri

@[expose] public section

open SphereTriangles.AtomGlue SphereTriangles.IV

def parseQ (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [n] => (n.toInt?).map (fun x => (x : ℚ))
  | [n, d] => do let a ← n.toInt?; let b ← d.toNat?; pure ((a : ℚ) / (b : ℚ))
  | _ => none

def main (args : List String) : IO UInt32 := do
  let ls := ((← IO.FS.readFile args[0]!).splitOn "\n").filter (fun l => !l.trimAscii.copy.isEmpty)
  match ls.mapM (fun l => parseQ l.trimAscii.copy) with
  | some (hd :: q :: ds) =>
    let hi : ℚ := 2 * 3.14159265358979323847 / 3
    let s := (csK 19 q).1.hi
    let rOK := decide (0 ≤ q) && decide (q ≤ 1) && decide (0 ≤ s) && decide (s ^ 2 ≤ 3 / 7)
    let cOK := coverOK hd hi (13 / 10 * q) ds
    IO.println s!"centres={ds.length} inradius_bound={rOK} cover={cOK}"
    return (if rOK && cOK then 0 else 1)
  | _ => IO.println "parse error"; return 1
