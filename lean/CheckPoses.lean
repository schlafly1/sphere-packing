/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Runs `fullOK` (sound by `AtomGlue.fullOK_sound`) on an atoms file and its aligned poses file.
   Usage: lake env lean --run CheckPoses.lean ATOMS POSES -/
module

public import SphereTriangles.AtomCert
public meta import SphereTriangles.AtomCert

@[expose] public section

open AtomCore SphereTriangles.AtomGlue

def v3 (l : Array Int) (o : Nat) : ZV := mk3 l[o]! l[o+1]! l[o+2]!

def parseQ (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [n] => (n.toInt?).map (fun x => (x : ℚ))
  | [n, d] => do let a ← n.toInt?; let b ← d.toNat?; pure ((a : ℚ) / (b : ℚ))
  | _ => none

def main (args : List String) : IO UInt32 := do
  let atoms := ((← IO.FS.readFile args[0]!).splitOn "\n").filter (fun l => !l.trimAscii.copy.isEmpty)
  let poses := ((← IO.FS.readFile args[1]!).splitOn "\n").filter (fun l => !l.trimAscii.copy.isEmpty)
  if atoms.length != poses.length then
    IO.println s!"length mismatch {atoms.length} {poses.length}"; return 1
  let mut ok := 0
  let mut bad := 0
  for (a, p) in atoms.zip poses do
    match (a.trimAscii.copy.splitOn " ").mapM String.toInt?, (p.trimAscii.copy.splitOn " ").mapM parseQ with
    | some xs, some [β₀, d₀, σ₀, hd, w] =>
      let l := xs.toArray
      let A : Fin 3 → ZV := fun k => v3 l (3 + 3 * k.val)
      let B : Fin 3 → ZV := fun k => v3 l (12 + 3 * k.val)
      if l.size == 24 && fullOK A B (v3 l 21) l[0]! l[1]! l[2]! β₀ d₀ σ₀ hd w then ok := ok + 1
      else bad := bad + 1
    | _, _ => bad := bad + 1
  IO.println s!"fullOK verified {ok}, failed {bad}"
  return (if bad = 0 then 0 else 1)
