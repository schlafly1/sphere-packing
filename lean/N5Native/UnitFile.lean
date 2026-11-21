/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.GenAndChk
/-! # rfar unit-file parsing (exact `Int64` boxes), shared by `n5bench` and `n5shard` -/
namespace N5Native
open N5F64

/-! ## unit files: hex doubles → exact `Int64` box (as `checker/N5Check.lean`: `conv`, re-rooting, collar snap) -/
structure Dbl where
  m : Int
  e : Int
deriving Inhabited

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

def parseHex (s : String) : Option Dbl := Id.run do
  let mut cs := s.toList
  let mut neg := false
  if cs.head? == some '-' then neg := true; cs := cs.tail
  if cs.take 2 != ['0', 'x'] then return none
  cs := cs.drop 2
  let mut m : Nat := 0
  let mut frac : Nat := 0
  let mut afterDot := false
  let mut rest := cs
  for c in cs do
    rest := rest.tail
    if c == '.' then afterDot := true
    else if c == 'p' then break
    else match hexVal c with
      | some v => m := 16 * m + v; if afterDot then frac := frac + 1
      | none => return none
  let mut eneg := false
  if rest.head? == some '-' then eneg := true; rest := rest.tail
  else if rest.head? == some '+' then rest := rest.tail
  let mut ex : Nat := 0
  for c in rest do
    if '0' ≤ c ∧ c ≤ '9' then ex := 10 * ex + (c.toNat - '0'.toNat) else return none
  let e : Int := (if eneg then -(ex : Int) else ex) - 4 * frac
  return some ⟨if neg then -(m : Int) else m, e⟩

def fixFloor (d : Dbl) (k : Int) : Int :=
  let s := d.e + k
  if 0 ≤ s then d.m * (2 ^ s.toNat : Nat) else d.m / ((2 ^ (-s).toNat : Nat) : Int)

def dblEq (a b : Dbl) : Bool :=
  let mn := min a.e b.e
  a.m * (2 ^ (a.e - mn).toNat : Nat) == b.m * (2 ^ (b.e - mn).toNat : Nat)

def hx! (s : String) : Dbl := (parseHex s).getD ⟨0, 0⟩
def toF (d : Dbl) : Float := Float.ofInt d.m * Float.pow 2.0 (Float.ofInt d.e)

def cppLo : Array Dbl := #[hx! "0x1.6d6d4823d9f25p+0", hx! "0x0p+0", hx! "0x1.6d6d4823d9f25p+0", hx! "0x0p+0",
  hx! "0x1.6d6d4823d9f25p+0", hx! "0x0p+0", hx! "0x1.6d6d4823d9f25p+0", hx! "0x0p+0"]
def cppHi : Array Dbl := #[hx! "0x1.921fb54442d20p+0", hx! "0x1.0c152382d736ap+0", hx! "0x1.36c4633b4c553p+1",
  hx! "0x1.921fb54442d20p+2", hx! "0x1.36c4633b4c553p+1", hx! "0x1.921fb54442d20p+2", hx! "0x1.921fb54442d20p+1",
  hx! "0x1.921fb54442d20p+2"]

def conv80 (j : Nat) (v : Dbl) : Int :=
  let V := fixFloor v 80
  if j < 7 then
    let q := cSymDeg[j]!
    let fLo := (q - 6) * N5Far.piIv.lo / 180
    let fHi := (q + 6) * N5Far.piIv.lo / 180
    let tol : Int := 2 ^ 50
    if V - fLo < tol ∧ fLo - V < tol then N5Far.cdiv ((q - 6) * N5Far.piIv.hi) 180
    else if V - fHi < tol ∧ fHi - V < tol then (q + 6) * N5Far.piIv.lo / 180
    else V
  else V

def conv (j : Nat) (v : Dbl) : Int64 :=
  if dblEq v cppLo[j]! then (getB rootBox j).lo
  else if dblEq v cppHi[j]! then (getB rootBox j).hi
  else
    let V := conv80 j v
    if j < 7 then
      let q := cSymDeg[j]!
      if V = N5Far.cdiv ((q - 6) * N5Far.piIv.hi) 180 then Int64.ofInt (N5Far.cdiv ((q - 6) * piIv.hi.toInt) 180)
      else if V = (q + 6) * N5Far.piIv.lo / 180 then Int64.ofInt ((q + 6) * piIv.lo.toInt / 180)
      else ofI80D V
    else ofI80D V

/-- a unit line `id lo0 hi0 ... lo7 hi7` -/
def parseUnit (l : String) : Option (String × UnitB) :=
  let t := (l.splitOn " ").filter (· ≠ "")
  if t.length < 17 then none else
  let v := (t.drop 1).toArray
  let box : Box := (List.range 8).map fun j => ⟨conv j (hx! v[2 * j]!), conv j (hx! v[2 * j + 1]!)⟩
  some (t[0]!, ⟨toF (hx! v[12]!) ≥ 120.0 * DEG, box⟩)

end N5Native
