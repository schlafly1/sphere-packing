/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Compiled checker for exported overlap atoms. One atom per line, 24 integers:
   `D Dp E A00 A01 A02 A10 .. A22 B00 .. B22 P0 P1 P2`. Runs exactly `AtomCore.atomCheckZ`, whose
   soundness is `SphereTriangles.OverlapCert.not_disjoint_of_atomCheckZ`. Imports no Mathlib. -/
module

public import SphereTriangles.AtomCore
public meta import SphereTriangles.AtomCore

@[expose] public section

open AtomCore

def v3 (l : Array Int) (o : Nat) : ZV := mk3 l[o]! l[o+1]! l[o+2]!

def main (args : List String) : IO UInt32 := do
  let mut ok := 0
  let mut bad := 0
  for path in args do
    let txt ← IO.FS.readFile path
    for line in txt.splitOn "\n" do
      if line.trimAscii.copy.isEmpty then continue
      match ((line.trimAscii.copy.splitOn " ").mapM String.toInt?) with
      | some xs =>
        let l := xs.toArray
        if l.size != 24 then
          bad := bad + 1
        else
          let A : Fin 3 → ZV := fun k => v3 l (3 + 3 * k.val)
          let B : Fin 3 → ZV := fun k => v3 l (12 + 3 * k.val)
          if atomCheckZ A B (v3 l 21) l[0]! l[1]! l[2]! then ok := ok + 1 else bad := bad + 1
      | none => bad := bad + 1
  IO.println s!"verified {ok}, failed {bad}"
  return (if bad = 0 then 0 else 1)
