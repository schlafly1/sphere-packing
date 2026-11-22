/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.Comp
/-!
# The far-search checker on native 64-bit fixed point (definitions; proofs in `N5F64.Proof.*`)

Derived from the prototype `n5fast/v3/N5Far/Comp64.lean`. An `Iv` has `Int64` endpoints `a` meaning `a / 2^56`.

**Overflow discipline (proved in `N5F64.Proof.Basic`).** Every stored endpoint lies in `[-B, B]`,
`B = 2^62 - 1`, so a sum or difference of two endpoints (`|·| ≤ 2^63 - 2`) never wraps; every operation clamps its
result back into `[-B, B]`. A lower end `≤ -B` means `-∞`, an upper end `≥ B` means `+∞` (`Iv.Mem`); the infinite ends are absorbing
(`addLo`, `addHi`, `divInt`, `fmulD`, `fmulU` test for them), so clamping is always outward-sound and an
overflowed value can only make a later test fail (reject), never pass.
Products go through an exact 128-bit product (four 32×32 multiplies, operands `< 2^62`, no carry possible) and
one directed shift.

Trig: as `N5Far.sincosPt` (third-order Taylor seed + double-angle steps), reduction `2^16`.
-/
namespace N5F64

/-- `2^56` -/
@[inline] def S : Int64 := 72057594037927936
/-- the saturation bound `2^62 - 1` -/
@[inline] def B : Int64 := 4611686018427387903
/-- `-B` (written as its bit pattern so the compiler sees a literal) -/
@[inline] def nB : Int64 := 0xC000000000000001

/-- clamp into `[-B, B]` -/
@[inline] def clamp (a : Int64) : Int64 := if a < nB then nB else if B < a then B else a

/-- `⌊ua·ub / 2^56⌋` (or `⌈⌉` if `up`), for `ua, ub < 2^62`; any result `> B` means "saturated" -/
@[inline] def mulsh (ua ub : UInt64) (up : Bool) : UInt64 :=
  let m32 : UInt64 := 0xFFFFFFFF
  let a0 := ua &&& m32
  let a1 := ua >>> 32
  let b0 := ub &&& m32
  let b1 := ub >>> 32
  let p00 := a0 * b0
  let mid := a0 * b1 + a1 * b0 + (p00 >>> 32)
  let h := a1 * b1
  if h ≥ 0x40000000000000 then 0x4000000000000000 else
  let q := (h <<< 8) + (mid >>> 24)
  if up && ((mid &&& 0xFFFFFF) != 0 || (p00 &&& m32) != 0) then q + 1 else q

/-- `|a|` for `|a| < B` -/
@[inline] def uabs (a : Int64) : UInt64 := if a < 0 then (0 - a).toUInt64 else a.toUInt64

/-- a magnitude `≥ B` (an infinite end, or a huge point) -/
@[inline] def big (a : Int64) : Bool := a ≤ nB || B ≤ a

/-- `⌊a·b / 2^56⌋`, clamped; a negative product with a huge factor gives `-B` (`-∞`), a positive one `0` -/
def fmulD (a b : Int64) : Int64 :=
  if a == 0 || b == 0 then 0 else
  let neg := (a < 0) != (b < 0)
  if big a || big b then (if neg then nB else 0) else
  let q := mulsh (uabs a) (uabs b) neg
  if neg then (if q ≥ 0x3FFFFFFFFFFFFFFF then nB else 0 - q.toInt64)
  else (if q ≥ 0x3FFFFFFFFFFFFFFF then B else q.toInt64)

/-- `⌈a·b / 2^56⌉`, clamped; a positive product with a huge factor gives `B` (`+∞`), a negative one `0` -/
def fmulU (a b : Int64) : Int64 :=
  if a == 0 || b == 0 then 0 else
  let neg := (a < 0) != (b < 0)
  if big a || big b then (if neg then 0 else B) else
  let q := mulsh (uabs a) (uabs b) (!neg)
  if neg then (if q ≥ 0x3FFFFFFFFFFFFFFF then nB else 0 - q.toInt64)
  else (if q ≥ 0x3FFFFFFFFFFFFFFF then B else q.toInt64)

/-- floor division by a positive `d` -/
@[inline] def fdiv (a d : Int64) : Int64 :=
  let q := a / d
  if a < 0 && q * d != a then q - 1 else q

/-- ceiling division by a positive `d` -/
@[inline] def cdiv (a d : Int64) : Int64 := 0 - fdiv (0 - a) d

structure Iv where
  lo : Int64
  hi : Int64
deriving Inhabited

namespace Iv
/-- lower end of a sum: `-∞` absorbs -/
@[inline] def addLo (a b : Int64) : Int64 := if a ≤ nB || b ≤ nB then nB else clamp (a + b)
/-- upper end of a sum: `+∞` absorbs -/
@[inline] def addHi (a b : Int64) : Int64 := if B ≤ a || B ≤ b then B else clamp (a + b)
@[inline] def add (I J : Iv) : Iv := ⟨addLo I.lo J.lo, addHi I.hi J.hi⟩
@[inline] def neg (I : Iv) : Iv := ⟨0 - I.hi, 0 - I.lo⟩
@[inline] def sub (I J : Iv) : Iv := ⟨addLo I.lo (0 - J.hi), addHi I.hi (0 - J.lo)⟩
def mul (I J : Iv) : Iv :=
  if 0 ≤ I.lo then
    if 0 ≤ J.lo then ⟨fmulD I.lo J.lo, fmulU I.hi J.hi⟩
    else if J.hi ≤ 0 then ⟨fmulD I.hi J.lo, fmulU I.lo J.hi⟩
    else ⟨fmulD I.hi J.lo, fmulU I.hi J.hi⟩
  else if I.hi ≤ 0 then
    if 0 ≤ J.lo then ⟨fmulD I.lo J.hi, fmulU I.hi J.lo⟩
    else if J.hi ≤ 0 then ⟨fmulD I.hi J.hi, fmulU I.lo J.lo⟩
    else ⟨fmulD I.lo J.hi, fmulU I.lo J.lo⟩
  else
    if 0 ≤ J.lo then ⟨fmulD I.lo J.hi, fmulU I.hi J.hi⟩
    else if J.hi ≤ 0 then ⟨fmulD I.hi J.lo, fmulU I.lo J.lo⟩
    else ⟨min (fmulD I.lo J.hi) (fmulD I.hi J.lo), max (fmulU I.lo J.lo) (fmulU I.hi J.hi)⟩
def sq (I : Iv) : Iv :=
  if 0 ≤ I.lo then ⟨fmulD I.lo I.lo, fmulU I.hi I.hi⟩
  else if I.hi ≤ 0 then ⟨fmulD I.hi I.hi, fmulU I.lo I.lo⟩
  else ⟨0, max (fmulU I.lo I.lo) (fmulU I.hi I.hi)⟩
/-- multiplication by a small integer (`|n| ≤ 2`; anything else gives the whole line) -/
@[inline] def smul (n : Int64) (I : Iv) : Iv :=
  if n < -2 || 2 < n then ⟨nB, B⟩ else
  if 0 ≤ n then ⟨clamp (n * I.lo), clamp (n * I.hi)⟩ else ⟨clamp (n * I.hi), clamp (n * I.lo)⟩
/-- doubling (no absorbing test needed: `2·(-B) ≤ -B`) -/
@[inline] def two (I : Iv) : Iv := ⟨clamp (I.lo + I.lo), clamp (I.hi + I.hi)⟩
/-- division by a positive `d` (infinite ends stay infinite) -/
@[inline] def divInt (I : Iv) (d : Int64) : Iv :=
  ⟨if I.lo ≤ nB then nB else fdiv I.lo d, if B ≤ I.hi then B else cdiv I.hi d⟩
@[inline] def meet (I J : Iv) : Iv := ⟨max I.lo J.lo, min I.hi J.hi⟩
/-- widen by `0 ≤ e ≤ B` -/
@[inline] def widen (I : Iv) (e : Int64) : Iv := ⟨addLo I.lo (0 - e), addHi I.hi e⟩
@[inline] def pt (a : Int64) : Iv := ⟨clamp a, clamp a⟩
def one : Iv := ⟨S, S⟩
/-- the point `w` times the interval `I` -/
def mulPt (I : Iv) (w : Int64) : Iv :=
  if 0 ≤ w then ⟨fmulD I.lo w, fmulU I.hi w⟩ else ⟨fmulD I.hi w, fmulU I.lo w⟩
end Iv

open Iv

/-- convert an `Int` at scale `2^80` (from `N5Far`) to `2^56`, rounding down / up -/
def ofI80D (a : Int) : Int64 := Int64.ofInt (a / 16777216)
def ofI80U (a : Int) : Int64 := Int64.ofInt (N5Far.cdiv a 16777216)
def ofIv80 (I : N5Far.Iv) : Iv := ⟨ofI80D I.lo, ofI80U I.hi⟩

def P2K : Int64 := 65536

def dblG (p : Iv × Iv) : Iv × Iv :=
  (two (mul p.1 p.2), meet (sub one (two (sq p.1))) (sub (two (sq p.2)) one))

/-! Fast path of `dbl` for ends in `[-2^58, 2^58]`: no saturation is possible there, so the
clamps, absorbing tests and `big` checks are dropped (`dblF p = dblG p` when `smallP p`). -/
/-- `2^58` -/
@[inline] def K58 : Int64 := 288230376151711744
@[inline] def smE (a : Int64) : Bool := 0 - K58 ≤ a && a ≤ K58
@[inline] def smallP (p : Iv × Iv) : Bool := smE p.1.lo && smE p.1.hi && smE p.2.lo && smE p.2.hi
@[inline] def fmulDF (a b : Int64) : Int64 :=
  let neg := (a < 0) != (b < 0)
  let q := mulsh (uabs a) (uabs b) neg
  if neg then 0 - q.toInt64 else q.toInt64
@[inline] def fmulUF (a b : Int64) : Int64 :=
  let neg := (a < 0) != (b < 0)
  let q := mulsh (uabs a) (uabs b) (!neg)
  if neg then 0 - q.toInt64 else q.toInt64
@[inline] def mulF (I J : Iv) : Iv :=
  if 0 ≤ I.lo then
    if 0 ≤ J.lo then ⟨fmulDF I.lo J.lo, fmulUF I.hi J.hi⟩
    else if J.hi ≤ 0 then ⟨fmulDF I.hi J.lo, fmulUF I.lo J.hi⟩
    else ⟨fmulDF I.hi J.lo, fmulUF I.hi J.hi⟩
  else if I.hi ≤ 0 then
    if 0 ≤ J.lo then ⟨fmulDF I.lo J.hi, fmulUF I.hi J.lo⟩
    else if J.hi ≤ 0 then ⟨fmulDF I.hi J.hi, fmulUF I.lo J.lo⟩
    else ⟨fmulDF I.lo J.hi, fmulUF I.lo J.lo⟩
  else
    if 0 ≤ J.lo then ⟨fmulDF I.lo J.hi, fmulUF I.hi J.hi⟩
    else if J.hi ≤ 0 then ⟨fmulDF I.hi J.lo, fmulUF I.lo J.lo⟩
    else ⟨min (fmulDF I.lo J.hi) (fmulDF I.hi J.lo), max (fmulUF I.lo J.lo) (fmulUF I.hi J.hi)⟩
@[inline] def sqF (I : Iv) : Iv :=
  if 0 ≤ I.lo then ⟨fmulDF I.lo I.lo, fmulUF I.hi I.hi⟩
  else if I.hi ≤ 0 then ⟨fmulDF I.hi I.hi, fmulUF I.lo I.lo⟩
  else ⟨0, max (fmulUF I.lo I.lo) (fmulUF I.hi I.hi)⟩
/-- `two`, `sub` without clamps / absorbing tests -/
@[inline] def twoF (I : Iv) : Iv := ⟨I.lo + I.lo, I.hi + I.hi⟩
@[inline] def subF (I J : Iv) : Iv := ⟨I.lo + (0 - J.hi), I.hi + (0 - J.lo)⟩
@[inline] def dblF (p : Iv × Iv) : Iv × Iv :=
  (twoF (mulF p.1 p.2), meet (subF one (twoF (sqF p.1))) (subF (twoF (sqF p.2)) one))

def dbl (p : Iv × Iv) : Iv × Iv := if smallP p then dblF p else dblG p

def iter : Nat → Iv × Iv → Iv × Iv
  | 0, p => p
  | n + 1, p => iter n (dbl p)

def seed (a : Int64) : Iv × Iv :=
  let Y : Iv := ⟨fdiv a P2K, cdiv a P2K⟩
  (widen (sub Y (divInt (mul (sq Y) Y) 6)) 1, widen (sub one (divInt (sq Y) 2)) 1)

def sincosPt (a : Int64) : Iv × Iv :=
  if -(8 * S) ≤ a ∧ a ≤ 8 * S then iter 16 (seed a) else (⟨0 - S, S⟩, ⟨0 - S, S⟩)

/-- an interval with an infinite end -/
@[inline] def infI (I : Iv) : Bool := I.lo ≤ nB || B ≤ I.hi

def sincosIv (X : Iv) : Iv × Iv :=
  if infI X then (⟨0 - S, S⟩, ⟨0 - S, S⟩) else
  let m := fdiv (X.lo + X.hi) 2
  let r := max (m - X.lo) (X.hi - m)
  let p := sincosPt m
  let H : Iv := ⟨0 - r, r⟩
  let CH : Iv := ⟨S - cdiv (fmulU r r) 2, S⟩
  (add (mul p.1 CH) (mul p.2 H), sub (mul p.2 CH) (mul p.1 H))

def piIv : Iv := ofIv80 N5Far.piIv
def h3I : Iv := ofIv80 N5Far.h3I
def halfI : Iv := ⟨S / 2, S / 2⟩
def twoPi3 : Iv := divInt (two piIv) 3

structure V3I where
  x : Iv
  y : Iv
  z : Iv

def crossI (A B : V3I) : V3I :=
  ⟨sub (mul A.y B.z) (mul A.z B.y), sub (mul A.z B.x) (mul A.x B.z), sub (mul A.x B.y) (mul A.y B.x)⟩

def dotI (A B : V3I) : Iv := add (add (mul A.x B.x) (mul A.y B.y)) (mul A.z B.z)

/-- a witness direction in fixed point -/
structure W where
  x : Int64
  y : Int64
  z : Int64
deriving Inhabited

def dotW (A : V3I) (w : W) : Iv := add (add (mulPt A.x w.x) (mulPt A.y w.y)) (mulPt A.z w.z)

structure FrameI where
  south : Bool
  a : Iv
  b : Iv
  c : Iv
  d : Iv

def frameI (south : Bool) (T Ψ : Iv) : FrameI :=
  if south then ⟨true, (sincosIv (divInt T 2)).2, (sincosIv (divInt T 2)).1, (sincosIv Ψ).2, (sincosIv Ψ).1⟩
  else ⟨false, (sincosIv T).2, (sincosIv T).1, (sincosIv Ψ).2, (sincosIv Ψ).1⟩

def applyF (F : FrameI) (V : V3I) : V3I :=
  if F.south then
    ⟨add (add (mul (sub (mul (two (sq F.a)) (sq F.c)) one) V.x)
              (mul (neg (mul (mul (two (sq F.a)) F.d) F.c)) V.y))
         (mul (mul (mul (two F.b) F.a) F.c) V.z),
     add (add (mul (mul (mul (two (sq F.a)) F.d) F.c) V.x)
              (mul (sub one (mul (two (sq F.a)) (sq F.d))) V.y))
         (mul (mul (mul (two F.b) F.a) F.d) V.z),
     add (add (mul (neg (mul (mul (two F.b) F.a) F.c)) V.x)
              (mul (mul (mul (two F.b) F.a) F.d) V.y))
         (mul (sub (two (sq F.a)) one) V.z)⟩
  else
    ⟨add (sub (mul (mul F.c F.a) V.x) (mul F.d V.y)) (mul (mul F.c F.b) V.z),
     add (add (mul (mul F.d F.a) V.x) (mul F.c V.y)) (mul (mul F.d F.b) V.z),
     add (mul (neg F.b) V.x) (mul F.a V.z)⟩

def pvI (A : Iv) : V3I := ⟨mul h3I (sincosIv A).2, mul h3I (sincosIv A).1, halfI⟩

def cellV (F : FrameI) (Φ : Iv) (k : Nat) : V3I := applyF F (pvI (sub Φ (smul (Int64.ofNat k) twoPi3)))

def cellN (F : FrameI) (Φ : Iv) : V3I × V3I × V3I :=
  let v0 := cellV F Φ 0
  let v1 := cellV F Φ 1
  let v2 := cellV F Φ 2
  (crossI v2 v1, crossI v0 v2, crossI v1 v0)

def posN (N : V3I × V3I × V3I) (w : W) : Bool :=
  decide (0 < (dotW N.1 w).lo) && decide (0 < (dotW N.2.1 w).lo) && decide (0 < (dotW N.2.2 w).lo)

/-- bin `(L, idx)`: `2π/3 · [idx, idx+1] / 2^L` (exact shifts; `L ≤ 56`) -/
def binIv (b : Nat × Nat) : Iv :=
  if 56 < b.1 || 2 ^ b.1 ≤ b.2 then ⟨nB, B⟩ else
  mul twoPi3 ⟨Int64.ofNat (b.2 <<< (56 - b.1)), Int64.ofNat ((b.2 + 1) <<< (56 - b.1))⟩

def dom0 : List (Nat × Nat) := (List.range 16).map (fun i => (4, i))

def refineB (b : Nat × Nat) : List (Nat × Nat) := [(b.1 + 1, 2 * b.2), (b.1 + 1, 2 * b.2 + 1)]

def midr (I : Iv) : Int64 × Int64 :=
  let m := fdiv (I.lo + I.hi) 2
  (m, if infI I then B else max (m - I.lo) (I.hi - m))

def iabs (I : Iv) : Int64 := max (if I.lo < 0 then 0 - I.lo else I.lo) (if I.hi < 0 then 0 - I.hi else I.hi)

def kapI (s : Bool) (mt : Int64) : Int64 :=
  if s then (let c := iabs (sincosIv (divInt (pt mt) 2)).2; addHi c c) else S

/-- `⌈127 x / 128⌉` (as a fixed-point product: `127/128 = 127·2^49 / 2^56`) -/
@[inline] def c127 (x : Int64) : Int64 := fmulU x 0x00FE000000000000
/-- `⌈3 x / 4⌉` -/
@[inline] def c34 (x : Int64) : Int64 := fmulU x 0x00C0000000000000

def ballDK (K : Int64) (T Ψ Φ : Iv) : Int64 :=
  addHi (c127 (addHi (midr T).2 (fmulU K (midr Ψ).2))) (c34 (midr Φ).2)

def ballD (s : Bool) (T Ψ Φ : Iv) : Int64 := ballDK (kapI s (midr T).1) T Ψ Φ

/-- high word of the 128-bit product (`a, b < 2^63`) -/
@[inline] def umulHi (a b : UInt64) : UInt64 :=
  let m32 : UInt64 := 0xFFFFFFFF
  let a0 := a &&& m32
  let a1 := a >>> 32
  let b0 := b &&& m32
  let b1 := b >>> 32
  let p00 := a0 * b0
  let mid1 := a0 * b1 + (p00 >>> 32)
  let mid := mid1 + a1 * b0
  a1 * b1 + (mid >>> 32) + (if mid < mid1 then 0x100000000 else 0)

/-- `‖w‖ ≤ n`, exactly: `Σ w_i² ≤ n²` in 128-bit arithmetic -/
def nrmOK (w : W) (n : Int64) : Bool :=
  let x := uabs w.x
  let y := uabs w.y
  let z := uabs w.z
  let un := uabs n
  let l1 := x * x
  let l2 := y * y
  let l3 := z * z
  let s1 := l1 + l2
  let s2 := s1 + l3
  let hi := umulHi x x + umulHi y y + umulHi z z + (if s1 < l1 then 1 else 0) + (if s2 < s1 then 1 else 0)
  let nh := umulHi un un
  let nl := un * un
  decide (0 ≤ n) && decide (n < 0x4000000000000000) && decide (x < 0x4000000000000000) &&
    decide (y < 0x4000000000000000) && decide (z < 0x4000000000000000) &&
    (decide (hi < nh) || (decide (hi = nh) && decide (s2 ≤ nl)))

/-- a fixed witness with an upper bound of its norm -/
structure WA where
  w : W
  nw : Int64
deriving Inhabited

/-- `w · n > ‖w‖ D` via `nw ≥ ‖w‖` -/
def okV (V : V3I) (w : WA) (D : Int64) : Bool :=
  let l := (dotW V w.w).lo
  decide (0 < l) && decide (fmulU w.nw D < l)

def WA.ok (w : WA) : Bool := nrmOK w.w w.nw

def getAt {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => getAt d l n

def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: l, 0, x => x :: l
  | a :: l, n + 1, x => a :: setAt l n x

abbrev Box := List Iv

def getB (box : Box) (j : Nat) : Iv := getAt ⟨0, 0⟩ box j
def setHi (box : Box) (d : Nat) (m : Int64) : Box := setAt box d ⟨(getB box d).lo, clamp m⟩
def setLo (box : Box) (d : Nat) (m : Int64) : Box := setAt box d ⟨clamp m, (getB box d).hi⟩

def T0N : V3I × V3I × V3I := cellN (frameI false (pt 0) (pt 0)) (pt 0)

structure W3 where
  t : W
  p : W
  f : W

structure I3 where
  t : Int64
  p : Int64
  f : Int64

/-- a moving witness; its norm bounds `nw`, `nA`, `nB` are re-checked by `QW.normsOK` (never trusted) -/
structure QW where
  w0 : W
  nw : Int64
  uA : W3
  uB : W3
  nA : I3
  nB : I3

def QW.swap (q : QW) : QW := ⟨q.w0, q.nw, q.uB, q.uA, q.nB, q.nA⟩

inductive Wit where
  | a (w : WA)
  | q (Q : QW)

def qRad (T Ψ Φ : Iv) : I3 := ⟨(midr T).2, (midr Ψ).2, (midr Φ).2⟩

/-- `⌈37 x / 64⌉` (`37/64 = 37·2^50 / 2^56`) -/
@[inline] def c37 (x : Int64) : Int64 := fmulU x 0x0094000000000000
/-- `⌈2 x / 3⌉` for `x ≥ 0`, saturating (an infinite `2x` stays infinite) -/
@[inline] def c23 (x : Int64) : Int64 := let y := addHi x x; if B ≤ y then B else cdiv y 3
/-- saturating sum of upper bounds -/
@[inline] def sumHi : List Int64 → Int64
  | [] => 0
  | a :: l => addHi a (sumHi l)

def rhoS (s : Bool) (sc : Iv × Iv) (K : Int64) (r : I3) : Int64 :=
  if s then
    let SN := iabs sc.1
    let C1 := addHi S sc.2.hi
    let rp2 := fmulU r.p r.p
    let ptt := fmulU r.p r.t
    c127 (sumHi [c37 (addHi (fmulU r.t r.t) (fmulU r.f r.f)), fmulU r.t r.f, addHi ptt ptt,
      fmulU (fmulU K r.p) r.f, c37 (fmulU SN rp2), fmulU C1 rp2, c23 (fmulU (fmulU C1 rp2) r.p)])
  else
    c127 (sumHi [c37 (sumHi [fmulU r.p r.p, fmulU r.t r.t, fmulU r.f r.f]), fmulU r.p r.t, fmulU r.p r.f,
      fmulU r.t r.f])

def rhoI (s : Bool) (mt : Int64) (r : I3) : Int64 := rhoS s (sincosIv (pt mt)) (kapI true mt) r

def addV (A B : V3I) : V3I := ⟨add A.x B.x, add A.y B.y, add A.z B.z⟩
def ezI : V3I := ⟨pt 0, pt 0, pt S⟩
def qAt (Ψ : Iv) : V3I := ⟨neg (sincosIv Ψ).1, (sincosIv Ψ).2, pt 0⟩

def qNormL (Lk : V3I × V3I × V3I) (r rT : I3) (Q : QW) (rho D : Int64) (N : V3I) : Bool :=
  let lin := sumHi [fmulU (iabs (add (dotW N Q.uA.t) (dotW Lk.1 Q.w0))) r.t,
    fmulU (iabs (add (dotW N Q.uA.p) (dotW Lk.2.1 Q.w0))) r.p,
    fmulU (iabs (add (dotW N Q.uA.f) (dotW Lk.2.2 Q.w0))) r.f,
    fmulU (iabs (dotW N Q.uB.t)) rT.t, fmulU (iabs (dotW N Q.uB.p)) rT.p,
    fmulU (iabs (dotW N Q.uB.f)) rT.f]
  let U := sumHi [fmulU Q.nA.t r.t, fmulU Q.nA.p r.p, fmulU Q.nA.f r.f, fmulU Q.nB.t rT.t, fmulU Q.nB.p rT.p,
    fmulU Q.nB.f rT.f]
  -- `lo - lin - nw·rho - U·D > 0`, with the subtrahends summed saturating
  decide (sumHi [lin, fmulU Q.nw rho, fmulU U D] < (dotW N Q.w0).lo)

structure FD where
  st : Iv × Iv
  F : FrameI
  C : V3I
  At : V3I
  Ap : V3I
  K : Int64

def fdata (s : Bool) (mt mp : Int64) : FD :=
  let st := sincosIv (pt mt)
  let sp := sincosIv (pt mp)
  let sh := if s then sincosIv (divInt (pt mt) 2) else st
  let C : V3I := ⟨mul st.1 sp.2, mul st.1 sp.1, st.2⟩
  ⟨st, if s then ⟨true, sh.2, sh.1, sp.2, sp.1⟩ else ⟨false, st.2, st.1, sp.2, sp.1⟩, C, ⟨neg sp.1, sp.2, pt 0⟩,
    if s then addV ezI C else ezI, if s then (let c := iabs sh.2; addHi c c) else S⟩

def pvB (Φ : Iv) : V3I × V3I × V3I :=
  (pvI (sub Φ (smul 0 twoPi3)), pvI (sub Φ (smul 1 twoPi3)), pvI (sub Φ (two twoPi3)))

structure CD where
  N : V3I × V3I × V3I
  L : Thunk ((V3I × V3I × V3I) × (V3I × V3I × V3I) × (V3I × V3I × V3I))
  r : I3
  rho : Int64
  D : Int64

def cdataF (s : Bool) (fd : FD) (pv : V3I × V3I × V3I) (T Ψ Φ : Iv) : CD :=
  let v0 := applyF fd.F pv.1
  let v1 := applyF fd.F pv.2.1
  let v2 := applyF fd.F pv.2.2
  let N : V3I × V3I × V3I := (crossI v2 v1, crossI v0 v2, crossI v1 v0)
  let r := qRad T Ψ Φ
  ⟨N, Thunk.mk fun _ => ((crossI fd.At N.1, crossI fd.Ap N.1, crossI fd.C N.1),
      (crossI fd.At N.2.1, crossI fd.Ap N.2.1, crossI fd.C N.2.1),
      (crossI fd.At N.2.2, crossI fd.Ap N.2.2, crossI fd.C N.2.2)),
    r, rhoS s fd.st fd.K r, ballDK fd.K T Ψ Φ⟩

def cdata (s : Bool) (T Ψ Φ : Iv) : CD :=
  cdataF s (fdata s (midr T).1 (midr Ψ).1) (pvB (pt (midr Φ).1)) T Ψ Φ

/-- the norm bounds of a moving witness, checked here (not trusted from the driver) -/
def QW.normsOK (Q : QW) : Bool :=
  nrmOK Q.w0 Q.nw && nrmOK Q.uA.t Q.nA.t && nrmOK Q.uA.p Q.nA.p && nrmOK Q.uA.f Q.nA.f &&
    nrmOK Q.uB.t Q.nB.t && nrmOK Q.uB.p Q.nB.p && nrmOK Q.uB.f Q.nB.f

def qOKd (d : CD) (rT : I3) (Q : QW) : Bool :=
  Q.normsOK &&
    qNormL d.L.get.1 d.r rT Q d.rho d.D d.N.1 && qNormL d.L.get.2.1 d.r rT Q d.rho d.D d.N.2.1 &&
    qNormL d.L.get.2.2 d.r rT Q d.rho d.D d.N.2.2

def cellOKd (d : CD) (w : WA) : Bool := w.ok && okV d.N.1 w d.D && okV d.N.2.1 w d.D && okV d.N.2.2 w d.D

abbrev Dom := List (List (Nat × Nat))

def getD' (dom : Dom) (i : Nat) : List (Nat × Nat) := getAt [] dom i

inductive Step where
  | u (i L idx : Nat) (w : Wit)
  | b (i L idx j : Nat) (ws : List Wit)
  | r (i : Nat)

def findT {α β : Type} [BEq α] (l : List (α × Thunk β)) (a : α) (d : Unit → β) : β :=
  match l.find? (fun e => e.1 == a) with
  | some e => e.2.get
  | none => d ()

def fdataOf (south : Bool) (box : Box) (i : Nat) : FD :=
  fdata (south && i == 4) (midr (getB box (2 * i - 2))).1 (midr (getB box (2 * i - 1))).1

def pvOf (b : Nat × Nat) : V3I × V3I × V3I := pvB (pt (midr (binIv b)).1)

inductive PT where
  | leaf
  | node (k : Nat × Nat) (v : Thunk (V3I × V3I × V3I)) (l r : PT)

def mkPT (L idx : Nat) : Nat → PT
  | 0 => .leaf
  | d + 1 => .node (L, idx) (Thunk.mk fun _ => pvOf (L, idx)) (mkPT (L + 1) (2 * idx) d) (mkPT (L + 1) (2 * idx + 1) d)

def ptFind (b : Nat × Nat) : PT → Option (Thunk (V3I × V3I × V3I))
  | .leaf => none
  | .node k v l r =>
    if b.1 ≤ k.1 then (if k == b then some v else none)
    else if (b.2 >>> (b.1 - k.1 - 1)) % 2 == 0 then ptFind b l else ptFind b r

def pvRoot : PT := mkPT 0 0 16

def pvOfC (b : Nat × Nat) : V3I × V3I × V3I :=
  match ptFind b pvRoot with
  | some t => t.get
  | none => pvOf b

structure Tab where
  F : List (Nat × Thunk FD)
  C : List ((Nat × (Nat × Nat)) × Thunk CD)

def lookF (south : Bool) (box : Box) (F : List (Nat × Thunk FD)) (i : Nat) : FD :=
  findT F i fun _ => fdataOf south box i

def cdataT (south : Bool) (box : Box) (F : List (Nat × Thunk FD)) (i : Nat) (b : Nat × Nat) : CD :=
  cdataF (south && i == 4) (lookF south box F i) (pvOfC b) (getB box (2 * i - 2)) (getB box (2 * i - 1)) (binIv b)

def look (south : Bool) (box : Box) (tab : Tab) (i : Nat) (b : Nat × Nat) : CD :=
  findT tab.C (i, b) fun _ => cdataT south box tab.F i b

def t0D : CD := cdata false (pt 0) (pt 0) (pt 0)

def pairOK (south : Bool) (box : Box) (tab : Tab) (i : Nat) (bi : Nat × Nat) (j : Nat) (bj : Nat × Nat) :
    Wit → Bool
  | .a w => cellOKd (look south box tab i bi) w && cellOKd (look south box tab j bj) w
  | .q Q => qOKd (look south box tab i bi) (look south box tab j bj).r Q &&
      qOKd (look south box tab j bj) (look south box tab i bi).r Q.swap

def t0OK (south : Bool) (box : Box) (tab : Tab) (i : Nat) (bi : Nat × Nat) : Wit → Bool
  | .a w => posN T0N w.w && cellOKd (look south box tab i bi) w
  | .q Q => qOKd t0D (look south box tab i bi).r Q && qOKd (look south box tab i bi) t0D.r Q.swap

def allPairs (south : Bool) (box : Box) (tab : Tab) (i : Nat) (bi : Nat × Nat) (j : Nat) :
    List (Nat × Nat) → List Wit → Bool
  | [], [] => true
  | b :: bs, w :: ws => pairOK south box tab i bi j b w && allPairs south box tab i bi j bs ws
  | _, _ => false

def runStep (south : Bool) (box : Box) (tab : Tab) (dom : Dom) : Step → Option Dom
  | .u i L idx w =>
      if (decide (1 ≤ i) && decide (i ≤ 4) && t0OK south box tab i (L, idx) w) = true then
        some (setAt dom (i - 1) ((getD' dom (i - 1)).erase (L, idx)))
      else none
  | .b i L idx j ws =>
      if (decide (1 ≤ i) && decide (i ≤ 4) && decide (1 ≤ j) && decide (j ≤ 4) && !(i == j) &&
          allPairs south box tab i (L, idx) j (getD' dom (j - 1)) ws) = true then
        some (setAt dom (i - 1) ((getD' dom (i - 1)).erase (L, idx)))
      else none
  | .r i =>
      if (decide (1 ≤ i) && decide (i ≤ 4)) = true then
        some (setAt dom (i - 1) ((getD' dom (i - 1)).flatMap refineB))
      else none

def runStepsT (south : Bool) (box : Box) (tab : Tab) : Dom → List Step → Option Dom
  | d, [] => some d
  | d, s :: ss =>
    match runStep south box tab d s with
    | some d' => runStepsT south box tab d' ss
    | none => none

def insKey {α : Type} [BEq α] (k : α) (acc : List α) : List α :=
  if acc.contains k then acc else k :: acc

def stepKeys : Dom → List Step → List (Nat × (Nat × Nat)) → List (Nat × (Nat × Nat))
  | _, [], acc => acc
  | dom, .u i L idx _ :: ss, acc => stepKeys dom ss (insKey (i, (L, idx)) acc)
  | dom, .b i L idx j _ :: ss, acc =>
    stepKeys dom ss ((getD' dom (j - 1)).foldl (fun a b => insKey (j, b) a) (insKey (i, (L, idx)) acc))
  | dom, .r i :: ss, acc => stepKeys (setAt dom (i - 1) ((getD' dom (i - 1)).flatMap refineB)) ss acc

def mkF (south : Bool) (box : Box) (ks : List (Nat × (Nat × Nat))) : List (Nat × Thunk FD) :=
  (ks.foldl (fun a k => insKey k.1 a) []).map fun i => (i, Thunk.mk fun _ => fdataOf south box i)

def mkC (south : Bool) (box : Box) (F : List (Nat × Thunk FD)) (ks : List (Nat × (Nat × Nat))) :
    List ((Nat × (Nat × Nat)) × Thunk CD) :=
  ks.map fun k => (k, Thunk.mk fun _ => cdataT south box F k.1 k.2)

def mkTab (south : Bool) (box : Box) (dom : Dom) (steps : List Step) : Tab :=
  let ks := stepKeys dom steps []
  let F := mkF south box ks
  ⟨F, mkC south box F ks⟩

def runSteps (south : Bool) (box : Box) (dom : Dom) (steps : List Step) : Option Dom :=
  runStepsT south box (mkTab south box dom steps) dom steps

inductive Tree where
  | collar
  | kill (r a b : Nat)
  | ac (steps : List Step) (t : Tree)
  | empty (i : Nat)
  | split (d : Nat) (m : Int64) (l r : Tree)
  | fresh (south : Bool) (t : Tree)

def dom0s : Dom := [dom0, dom0, dom0, dom0]

def chkWith (inCollar : Box → Bool) (killOK : Box → Nat → Nat → Nat → Bool) :
    Bool → Box → Dom → Tree → Bool
  | _, box, _, .collar => inCollar box
  | _, box, _, .kill r a b => killOK box r a b
  | s, box, dom, .ac steps t =>
    match runSteps s box dom steps with
    | some d => chkWith inCollar killOK s box d t
    | none => false
  | _, _, dom, .empty i => decide (1 ≤ i) && decide (i ≤ 4) && (getD' dom (i - 1)).isEmpty
  | s, box, dom, .split d _m l r =>
    decide (d < 8) && chkWith inCollar killOK s (setHi box d _m) dom l &&
      chkWith inCollar killOK s (setLo box d _m) dom r
  | _, box, _, .fresh s t => chkWith inCollar killOK s box dom0s t

def refS (p a b : Iv × Iv) : Iv :=
  if 0 ≤ p.2.lo then ⟨a.1.lo, b.1.hi⟩
  else if p.2.hi ≤ 0 then ⟨b.1.lo, a.1.hi⟩
  else if 0 ≤ p.1.lo then ⟨min a.1.lo b.1.lo, S⟩
  else if p.1.hi ≤ 0 then ⟨0 - S, max a.1.hi b.1.hi⟩
  else ⟨0 - S, S⟩

def refC (p a b : Iv × Iv) : Iv :=
  if 0 ≤ p.1.lo then ⟨b.2.lo, a.2.hi⟩
  else if p.1.hi ≤ 0 then ⟨a.2.lo, b.2.hi⟩
  else if 0 ≤ p.2.lo then ⟨min a.2.lo b.2.lo, S⟩
  else if p.2.hi ≤ 0 then ⟨0 - S, max a.2.hi b.2.hi⟩
  else ⟨0 - S, S⟩

def sincosM (X : Iv) : Iv × Iv :=
  let p := sincosIv X
  let a := sincosPt X.lo
  let b := sincosPt X.hi
  (meet p.1 (refS p a b), meet p.2 (refC p a b))

def cenI (T Ψ : Iv) : V3I :=
  let st := sincosM T
  let sp := sincosM Ψ
  ⟨mul st.1 sp.2, mul st.1 sp.1, st.2⟩

def centreI (box : Box) (n : Nat) : V3I :=
  if n = 0 then ⟨pt 0, pt 0, one⟩ else cenI (getB box (2 * n - 2)) (getB box (2 * n - 1))

/-- collar faces, in `Int` (rare) -/
def colJ (box : Box) (j : Nat) (q : Int) : Bool :=
  decide ((q - 6) * piIv.hi.toInt ≤ 180 * (getB box j).lo.toInt) &&
    decide (180 * (getB box j).hi.toInt ≤ (q + 6) * piIv.lo.toInt)

def inCollar (box : Box) : Bool :=
  colJ box 0 90 && colJ box 1 30 && colJ box 2 90 && colJ box 3 150 && colJ box 4 90 && colJ box 5 270 &&
    colJ box 6 180

def killOK (box : Box) (r a b : Nat) : Bool :=
  match r with
  | 1 => decide ((getB box 2).hi < (getB box 0).lo) || decide ((getB box 4).hi < (getB box 0).lo) ||
         decide ((getB box 6).hi < (getB box 2).lo) || decide ((getB box 6).hi < (getB box 4).lo) ||
         decide ((getB box 5).hi < (getB box 3).lo)
  | 2 => decide (a < b) && decide (b ≤ 4) && decide (S / 7 < (dotI (centreI box a) (centreI box b)).lo)
  | 3 => decide (a < b) && decide (b ≤ 4) &&
         decide ((sincosM (getB box 0)).2.hi < (dotI (centreI box a) (centreI box b)).lo)
  | 4 => decide (2 ≤ b) && decide (b ≤ 4) &&
         decide ((dotI (centreI box 1) (centreI box b)).hi < (sincosM (getB box 6)).2.lo)
  | _ => false

def rootBox : Box := N5Far.rootBox.map ofIv80

def chk (T : Tree) : Bool := chkWith inCollar killOK false rootBox dom0s T

/-! ### the driver helpers of `N5Far.Fast` -/

structure KD where
  c1 : Thunk V3I
  c2 : Thunk V3I
  c3 : Thunk V3I
  c4 : Thunk V3I
  s0 : Thunk (Iv × Iv)
  s6 : Thunk (Iv × Iv)

def kdata (box : Box) : KD :=
  ⟨Thunk.mk fun _ => centreI box 1, Thunk.mk fun _ => centreI box 2, Thunk.mk fun _ => centreI box 3,
   Thunk.mk fun _ => centreI box 4, Thunk.mk fun _ => sincosM (getB box 0), Thunk.mk fun _ => sincosM (getB box 6)⟩

def KD.cen (K : KD) (box : Box) (n : Nat) : V3I :=
  match n with
  | 0 => ⟨pt 0, pt 0, one⟩
  | 1 => K.c1.get
  | 2 => K.c2.get
  | 3 => K.c3.get
  | 4 => K.c4.get
  | _ => centreI box n

def killOKd (K : KD) (box : Box) (r a b : Nat) : Bool :=
  match r with
  | 1 => killOK box 1 a b
  | 2 => decide (a < b) && decide (b ≤ 4) && decide (S / 7 < (dotI (K.cen box a) (K.cen box b)).lo)
  | 3 => decide (a < b) && decide (b ≤ 4) &&
         decide (K.s0.get.2.hi < (dotI (K.cen box a) (K.cen box b)).lo)
  | 4 => decide (2 ≤ b) && decide (b ≤ 4) &&
         decide ((dotI (K.cen box 1) (K.cen box b)).hi < K.s6.get.2.lo)
  | _ => false

def runStepsKT (south : Bool) (box : Box) (tab : Tab) : Nat → Dom → List Step → Nat × Dom × Bool
  | k, d, [] => (k, d, true)
  | k, d, s :: ss =>
    match runStep south box tab d s with
    | some d' => runStepsKT south box tab (k + 1) d' ss
    | none => (k, d, false)

def runStepsK (south : Bool) (box : Box) (dom : Dom) (steps : List Step) : Nat × Dom × Bool :=
  runStepsKT south box (mkTab south box dom steps) 0 dom steps

end N5F64
