/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Comp
import Std.Data.HashMap
import N5Native.LP
/-!
# Untrusted proposer for the fused generator + checker (`Float`; port of `n5gen/src/rfar_fast.cpp`, variant vA)

Nothing in this file is trusted or needs a proof: `plan` only *proposes* what to do at a node (a kill rule,
a shave, a list of arc-consistency steps with witnesses, or a split). Every proposal is decided by the proved
`N5F64` functions in `N5Native.GenAndChk.gc`. vA settings: libm trig (`FAST_TRIG`), no outward widening
(`FAST_IV`), checker-matched `q` remainder (`QMATCH`, `QM_F = 1.000001`), `AMF = 1.00005`, `SPINF = 0.5`,
shaving on, `MINSIZE = 0.01°`, `LPFIX`, `QUAD`, no `SAC`, collar clipping on.
Boxes are the exact `Int64` (`2^-56`) boxes of the checker; the `Float` view is only used for proposals.
-/
namespace N5Native
open N5F64 N5F64.Iv

/-! ## Float vectors -/
structure V3 where
  x : Float
  y : Float
  z : Float
deriving Inhabited

namespace V3
@[inline] def dot (a b : V3) : Float := a.x * b.x + a.y * b.y + a.z * b.z
@[inline] def cross (a b : V3) : V3 := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
@[inline] def add (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
@[inline] def scale (s : Float) (a : V3) : V3 := ⟨s * a.x, s * a.y, s * a.z⟩
@[inline] def neg (a : V3) : V3 := ⟨-a.x, -a.y, -a.z⟩
@[inline] def len (a : V3) : Float := Float.sqrt (dot a a)
@[inline] def div (a : V3) (l : Float) : V3 := ⟨a.x / l, a.y / l, a.z / l⟩
end V3

/-- interval of floats (no outward rounding: proposals only) -/
structure FI where
  lo : Float
  hi : Float
deriving Inhabited

namespace FI
@[inline] def add (a b : FI) : FI := ⟨a.lo + b.lo, a.hi + b.hi⟩
@[inline] def mul (a b : FI) : FI :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩
end FI

def hpi : Float := 1.5707963267948966
def kSix3 : Float := 6.3
def pio2Lo : Float := Float.ofBits 0x3FF921FB54442D18
def pio2Hi : Float := Float.ofBits 0x3FF921FB54442D19

/-- `sc_iv` (FAST_TRIG): enclosure-style sin/cos of `[lo, hi]` (proposal only) -/
def scIv (lo hi : Float) : FI × FI := Id.run do
  if hi - lo ≥ kSix3 then return (⟨-1, 1⟩, ⟨-1, 1⟩)
  let sa := Float.sin lo
  let ca := Float.cos lo
  let sb := Float.sin hi
  let cb := Float.cos hi
  let mut s : FI := ⟨min sa sb, max sa sb⟩
  let mut c : FI := ⟨min ca cb, max ca cb⟩
  let m0 : Int := (Float.floor (lo / hpi)).toInt64.toInt - 1
  let m1 : Int := (Float.ceil (hi / hpi)).toInt64.toInt + 1
  for k in [0:(m1 - m0 + 1).toNat] do
    let m : Int := m0 + k
    let mf := (Int64.ofInt m).toFloat
    let pl := if m ≥ 0 then mf * pio2Lo else mf * pio2Hi
    let ph := if m ≥ 0 then mf * pio2Hi else mf * pio2Lo
    if ph < lo || pl > hi then continue
    match m % 4 with
    | 0 => c := ⟨c.lo, 1⟩
    | 1 => s := ⟨s.lo, 1⟩
    | 2 => c := ⟨-1, c.hi⟩
    | _ => s := ⟨-1, s.hi⟩
  return (s, c)

/-! ## constants -/
def S7 : Float := Float.sqrt (4.0 / 7.0)
def C7 : Float := Float.sqrt (3.0 / 7.0)
def PI3 : Float := 1.0471975511965976
def W3 : Float := 2.0943951023931957 * 1.0000000000000002
def DEG : Float := 0.017453292519943295
def COS2R : Float := 1.0 / 7.0
def AMF : Float := 1.00005
def QM_F : Float := 1.000001
def SPINF : Float := 0.5
def MINSIZE : Float := 0.01 * 0.017453292519943295
def two56 : Float := 72057594037927936.0

/-! hoisted literals (a `Float` literal in a loop is re-parsed at run time) -/
def k6_3 : Float := 6.3
def kHalf : Float := 0.5
def kTwo : Float := 2.0
def kFour : Float := 4.0
def kE12 : Float := 1e-12
def kE9 : Float := 1e-9
def k0_9 : Float := 0.9
def k0_3 : Float := 0.3
def kE14 : Float := 1e-14
def kBig : Float := 1e9
def kE15 : Float := 1e-15
def kE6 : Float := 1e-6
def kE4 : Float := 1e-4
def kOne : Float := 1.0
def k37 : Float := 0.578125
def kNrm : Float := 0.9921567416492215
def k0_75 : Float := 0.75
def kS3h : Float := 0.8660254037844386
def kW3e : Float := 2.0943951023931957
def k127 : Float := 127.0 / 128.0
def kZero : Float := 0

/-- next float up (`up` of iv_fast.h) -/
@[inline] def upF (x : Float) : Float :=
  if x > 0 then Float.ofBits (x.toBits + 1) else if x == 0 then Float.ofBits 1 else Float.ofBits (x.toBits - 1)

/-- the `Float` view of a box: `(lo_j, hi_j)` -/
structure FBox where
  lo : FloatArray
  hi : FloatArray

def fbox (box : Box) : FBox := Id.run do
  let mut lo := FloatArray.emptyWithCapacity 8
  let mut hi := FloatArray.emptyWithCapacity 8
  for j in [0:8] do
    let I := getB box j
    lo := lo.push (I.lo.toFloat / two56)
    hi := hi.push (I.hi.toFloat / two56)
  return ⟨lo, hi⟩

@[inline] def FBox.l (b : FBox) (j : Nat) : Float := b.lo[j]!
@[inline] def FBox.h (b : FBox) (j : Nat) : Float := b.hi[j]!

/-! ## spin-free kills (port of `spinfree`, with the per-coordinate sin/cos precomputed) -/

/-- `sc[j]` = sin/cos enclosure of box coordinate `j` -/
def scAll (b : FBox) : Array (FI × FI) := (Array.range 8).map fun j => scIv (b.l j) (b.h j)

@[inline] def cenF (st sp : FI × FI) : FI × FI × FI := (FI.mul st.1 sp.2, FI.mul st.1 sp.1, st.2)
@[inline] def dot3 (a b : FI × FI × FI) : FI := FI.add (FI.add (FI.mul a.1 b.1) (FI.mul a.2.1 b.2.1)) (FI.mul a.2.2 b.2.2)

/-- reason `(r, a, b)` of a spin-free kill, if the `Float` model finds one -/
def spinfreeF (b : FBox) (sc : Array (FI × FI)) : Option (Nat × Nat × Nat) := Id.run do
  if b.l 0 > b.h 2 || b.l 0 > b.h 4 || b.l 2 > b.h 6 || b.l 4 > b.h 6 || b.l 3 > b.h 5 then return some (1, 0, 0)
  let c0 : FI × FI × FI := (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩)
  let cs : Array (FI × FI × FI) := #[c0, cenF sc[0]! sc[1]!, cenF sc[2]! sc[3]!, cenF sc[4]! sc[5]!, cenF sc[6]! sc[7]!]
  let ct1 := sc[0]!.2
  let ct4 := sc[6]!.2
  for a in [0:5] do
    for bb in [a+1:5] do
      let d := dot3 cs[a]! cs[bb]!
      if d.lo > COS2R then return some (2, a, bb)
      if !(a == 0 && bb == 1) && d.lo > ct1.hi then return some (3, a, bb)
      if a == 1 && d.hi < ct4.lo then return some (4, a, bb)
  return none

/-! ## cells -/
structure Frame where
  r0 : V3
  r1 : V3
  r2 : V3
deriving Inhabited

@[inline] def Frame.ap (F : Frame) (v : V3) : V3 := ⟨F.r0.dot v, F.r1.dot v, F.r2.dot v⟩
@[inline] def Frame.col2 (F : Frame) : V3 := ⟨F.r0.z, F.r1.z, F.r2.z⟩

def frameF (t p : Float) (south : Bool) : Frame :=
  let st := Float.sin t
  let ct := Float.cos t
  let sp := Float.sin p
  let cp := Float.cos p
  let a0 : V3 := ⟨cp * ct, -sp, cp * st⟩
  let a1 : V3 := ⟨sp * ct, cp, sp * st⟩
  let a2 : V3 := ⟨-st, 0, ct⟩
  if !south then ⟨a0, a1, a2⟩ else
  let f (a : V3) : V3 := ⟨a.x * cp + a.y * sp, (-a.x) * sp + a.y * cp, a.z⟩
  ⟨f a0, f a1, f a2⟩

def frameId : Frame := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

structure Cell where
  n0 : V3
  n1 : V3
  n2 : V3
  v0 : V3
  v1 : V3
  v2 : V3
  D : Float
  a0 : V3
  a1 : V3
  a2 : V3
  h0 : Float
  h1 : Float
  h2 : Float
  south : Bool
  sinm : Float
  cosm : Float
  Km : Float
deriving Inhabited

@[inline] def Cell.n (C : Cell) (k : Nat) : V3 := if k == 0 then C.n0 else if k == 1 then C.n1 else C.n2
@[inline] def Cell.v (C : Cell) (k : Nat) : V3 := if k == 0 then C.v0 else if k == 1 then C.v1 else C.v2
@[inline] def Cell.ax (C : Cell) (k : Nat) : V3 := if k == 0 then C.a0 else if k == 1 then C.a1 else C.a2
@[inline] def Cell.h (C : Cell) (k : Nat) : Float := if k == 0 then C.h0 else if k == 1 then C.h1 else C.h2

def refNormal (phi : Float) (k : Nat) : V3 :=
  let a := phi + (kFour + kTwo * k.toUInt64.toFloat) * PI3
  ⟨S7 * Float.cos a, S7 * Float.sin a, C7⟩

def refVertex (phi : Float) (k : Nat) : V3 :=
  let a := phi + kW3e * k.toUInt64.toFloat
  ⟨kS3h * Float.cos a, kS3h * Float.sin a, kHalf⟩

@[inline] def binMid (u : Nat × Nat) : Float := (u.2.toUInt64.toFloat + kHalf) * W3 / (2 ^ u.1 : Nat).toUInt64.toFloat
@[inline] def binHw (u : Nat × Nat) : Float := (W3 / (2 ^ u.1 : Nat).toUInt64.toFloat) * kHalf + kE12

/-- per-triangle data at the box centre -/
structure TriD where
  F : Frame
  Dc : Float
  t0 : Float
  p0 : Float
  tl : Float
  th : Float
  pl : Float
  ph : Float
  south : Bool
deriving Inhabited

def triD (b : FBox) (south4 : Bool) (i : Nat) : TriD :=
  let tl := b.l (2 * i - 2)
  let th := b.h (2 * i - 2)
  let pl := b.l (2 * i - 1)
  let ph := b.h (2 * i - 1)
  let t0 := kHalf * (tl + th)
  let p0 := kHalf * (pl + ph)
  let south := i == 4 && south4
  let dt := upF (max (t0 - tl) (th - t0))
  let dp := upF (max (p0 - pl) (ph - p0))
  let kap := if south then kTwo * (scIv (kHalf * tl) (kHalf * th)).2.hi else kOne
  ⟨frameF t0 p0 south, dt + kap * dp, t0, p0, tl, th, pl, ph, south⟩

def makeCell (T : TriD) (u : Nat × Nat) : Cell :=
  let F := T.F
  let phi := binMid u
  let hw := binHw u
  let n (k : Nat) := F.ap (refNormal phi k)
  let v (k : Nat) := F.ap (refVertex phi k)
  let sp := Float.sin T.p0
  let cp := Float.cos T.p0
  let c := F.col2
  let a1 : V3 := if T.south then ⟨c.x, c.y, c.z + 1⟩ else ⟨0, 0, 1⟩
  let km := if T.south then kTwo * Float.abs (Float.cos (kHalf * T.t0)) else kOne
  { n0 := n 0, n1 := n 1, n2 := n 2, v0 := v 0, v1 := v 1, v2 := v 2, D := T.Dc + S7 * hw,
    a0 := ⟨-sp, cp, 0⟩, a1 := a1, a2 := c,
    h0 := upF (max (T.t0 - T.tl) (T.th - T.t0)), h1 := upF (max (T.p0 - T.pl) (T.ph - T.p0)), h2 := hw,
    south := T.south, sinm := Float.sin T.t0, cosm := Float.cos T.t0, Km := km }

def cellT0 : Cell :=
  let phi := binMid (60, 0)
  let z : V3 := ⟨0, 0, 0⟩
  { n0 := refNormal 0 0, n1 := refNormal 0 1, n2 := refNormal 0 2,
    v0 := refVertex phi 0, v1 := refVertex phi 1, v2 := refVertex phi 2, D := 0,
    a0 := z, a1 := z, a2 := z, h0 := 0, h1 := 0, h2 := 0, south := false, sinm := 0, cosm := 1, Km := 1 }

/-! ## witness search (ports of `overlap`, `find_w`, `overlap2`, `qcheck` with QMATCH) -/

@[inline] def inside (q : V3) (C : Cell) : Bool := q.dot C.n0 > -kE12 && q.dot C.n1 > -kE12 && q.dot C.n2 > -kE12

@[inline] def fmarg (A B : Cell) (DA DB : Float) (q : V3) : Float :=
  min (min (min (q.dot A.n0 - DA) (q.dot B.n0 - DB)) (min (q.dot A.n1 - DA) (q.dot B.n1 - DB)))
      (min (q.dot A.n2 - DA) (q.dot B.n2 - DB))

/-- vertex part of the centroid sum (`k = 2 - n`) -/
def cenV (A B : Cell) : Nat → Float → Float → Float → Nat → V3 × Nat
  | 0, x, y, z, c => (⟨x, y, z⟩, c)
  | n + 1, x, y, z, c =>
    let k := 2 - n
    let va := A.v k
    let vb := B.v k
    let ia := inside va B
    let ib := inside vb A
    let x1 := if ia then x + va.x else x
    let y1 := if ia then y + va.y else y
    let z1 := if ia then z + va.z else z
    let c1 := if ia then c + 1 else c
    cenV A B n (if ib then x1 + vb.x else x1) (if ib then y1 + vb.y else y1) (if ib then z1 + vb.z else z1)
      (if ib then c1 + 1 else c1)

/-- normal-crossing part of the centroid sum (`t = 8 - n`, `k = t / 3`, `l = t % 3`) -/
def cenQ (A B : Cell) : Nat → Float → Float → Float → Nat → V3 × Nat
  | 0, x, y, z, c => (⟨x, y, z⟩, c)
  | n + 1, x, y, z, c =>
    let t := 8 - n
    let q0 := (A.n (t / 3)).cross (B.n (t % 3))
    let L := q0.len
    if L < kE12 then cenQ A B n x y z c else
    let q := q0.div L
    let ip := inside q A && inside q B
    let qn := q.neg
    let iq := inside qn A && inside qn B
    let x1 := if ip then x + q.x else x
    let y1 := if ip then y + q.y else y
    let z1 := if ip then z + q.z else z
    let c1 := if ip then c + 1 else c
    cenQ A B n (if iq then x1 + qn.x else x1) (if iq then y1 + qn.y else y1) (if iq then z1 + qn.z else z1)
      (if iq then c1 + 1 else c1)

/-- centroid of the overlap polygon's candidate points (normalized), as `overlap`/`find_w` -/
def centroid (A B : Cell) : Option V3 :=
  let (v1, c1) := cenV A B 3 0 0 0 0
  let (w, np) := cenQ A B 9 v1.x v1.y v1.z c1
  if np == 0 then none else
  let L := w.len
  if L < kE9 then none else some (w.div L)

/-- one LP improvement step in the tangent plane at `w` (rfar's 2-D LP, `N5Native.LP`); the new direction -/
def lpStep (A B : Cell) (DA DB : Float) (w : V3) : V3 :=
  let e10 := w.cross (if Float.abs w.x < k0_9 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩)
  let e1 := e10.div e10.len
  let e2 := w.cross e1
  let C : C6 := ⟨w.dot A.n0 - DA, w.dot B.n0 - DB, w.dot A.n1 - DA, w.dot B.n1 - DB, w.dot A.n2 - DA, w.dot B.n2 - DB,
    e1.dot A.n0, e1.dot B.n0, e1.dot A.n1, e1.dot B.n1, e1.dot A.n2, e1.dot B.n2,
    e2.dot A.n0, e2.dot B.n0, e2.dot A.n1, e2.dot B.n1, e2.dot A.n2, e2.dot B.n2⟩
  let r := lpBest C
  let w2 := (w.add (e1.scale r.ba)).add (e2.scale r.bb)
  w2.div w2.len

/-- `overlap`: a plain witness for cells `A`, `B` (balls of radius `D·AMF`) -/
def overlapF (A B : Cell) : Option V3 := Id.run do
  let ADA := A.D * AMF
  let ADB := B.D * AMF
  let some w0 := centroid A B | return none
  let mut w := w0
  let mut m0 := fmarg A B ADA ADB w
  for _ in [0:3] do
    if !(m0 < kE12) then break
    let w2 := lpStep A B ADA ADB w
    let m2 := fmarg A B ADA ADB w2
    if m2 ≤ m0 then break
    w := w2; m0 := m2
  if m0 < kE12 then return none
  let wl := w.len
  for k in [0:3] do
    if !(w.dot (A.n k) - wl * ADA > 0) then return none
    if !(w.dot (B.n k) - wl * ADB > 0) then return none
  return some w

/-- `find_w` with `D = 0` -/
def findW0 (A B : Cell) : Option (V3 × Float) := Id.run do
  let some w0 := centroid A B | return none
  let mut w := w0
  let mut m0 := fmarg A B 0 0 w
  for _ in [0:4] do
    let w2 := lpStep A B 0 0 w
    let m2 := fmarg A B 0 0 w2
    if m2 ≤ m0 + kE15 then break
    w := w2; m0 := m2
  return some (w, m0)

@[inline] def det3 (a b c d e f g h i : Float) : Float := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- `Σ_j |g_j| h_j` of `qcheck` (`j = 5 - n`) -/
def linSum (X : Cell) (off : Nat) (w0 Nk : V3) (U : Array V3) (hs : FloatArray) : Nat → Float → Float
  | 0, acc => acc
  | n + 1, acc =>
    let j := 5 - n
    let hj := hs[j]!
    if hj == 0 then linSum X off w0 Nk U hs n acc else
    let g0 := U[j]!.dot Nk
    let g := if j ≥ off && j < off + 3 then g0 + w0.dot ((X.ax (j - off)).cross Nk) else g0
    linSum X off w0 Nk U hs n (acc + Float.abs g * hj)

/-- `qcheck` with the QMATCH remainder -/
def qcheckF (A B : Cell) (w0 : V3) (U : Array V3) : Bool := Id.run do
  let wn := w0.len
  let hs : FloatArray := ⟨#[A.h0, A.h1, A.h2, B.h0, B.h1, B.h2]⟩
  let Uh := U[0]!.len * hs[0]! + U[1]!.len * hs[1]! + U[2]!.len * hs[2]! + U[3]!.len * hs[3]! +
    U[4]!.len * hs[4]! + U[5]!.len * hs[5]!
  for side in [0:2] do
    let X := if side == 1 then B else A
    let off := if side == 1 then 3 else 0
    let rt := X.h0
    let rp := X.h1
    let rf := X.h2
    let rho :=
      if !X.south then k127 * (k37 * (rp * rp + rt * rt + rf * rf) + rp * rt + rp * rf + rt * rf)
      else
        let SN := Float.abs X.sinm
        let C1 := 1 + X.cosm
        let rp2 := rp * rp
        k127 * (k37 * (rt * rt + rf * rf) + rt * rf + 2 * rp * rt + X.Km * rp * rf +
          k37 * SN * rp2 + C1 * rp2 + 2 * C1 * rp2 * rp / 3)
    let Dch := k127 * (rt + X.Km * rp) + k0_75 * rf
    let rem := (wn * rho + Uh * Dch) / kNrm * QM_F
    for k in [0:3] do
      let Nk := X.n k
      let f := w0.dot Nk
      let lin := linSum X off w0 Nk U hs 6 0
      if !(f - lin - rem > 0) then return false
  return true

structure G9 where
  g00 : Float
  g01 : Float
  g02 : Float
  g11 : Float
  g12 : Float
  g22 : Float
  r0 : Float
  r1 : Float
  r2 : Float

/-- the weighted normal equations of `overlap2` for one column (`k = 5 - n`) -/
def accG (nn : Array V3) (mk : FloatArray) (w0 ax : V3) (off : Nat) :
    Nat → Float → Float → Float → Float → Float → Float → Float → Float → Float → G9
  | 0, g00, g01, g02, g11, g12, g22, r0, r1, r2 => ⟨g00, g01, g02, g11, g12, g22, r0, r1, r2⟩
  | n + 1, g00, g01, g02, g11, g12, g22, r0, r1, r2 =>
    let k := 5 - n
    let nk := nn[k]!
    let d := if k ≥ off && k < off + 3 then w0.dot (ax.cross nk) else 0
    let e := mk[k]! + kE4
    let om := kOne / (e * e)
    accG nn mk w0 ax off n (g00 + om * nk.x * nk.x) (g01 + om * nk.x * nk.y) (g02 + om * nk.x * nk.z)
      (g11 + om * nk.y * nk.y) (g12 + om * nk.y * nk.z) (g22 + om * nk.z * nk.z)
      (r0 - om * d * nk.x) (r1 - om * d * nk.y) (r2 - om * d * nk.z)

/-- `overlap2`: a second-order witness `(w0, U)` -/
def overlap2F (A B : Cell) : Option (V3 × Array V3) := Id.run do
  let some (w0, m0) := findW0 A B | return none
  if m0 ≤ kE9 then return none
  let nn : Array V3 := #[A.n0, A.n1, A.n2, B.n0, B.n1, B.n2]
  let mk : FloatArray := ⟨nn.map fun n => w0.dot n⟩
  let U : Array V3 := (Array.range 6).map fun j =>
    let X := if j < 3 then A else B
    let off := if j < 3 then 0 else 3
    let G := accG nn mk w0 (X.ax (j % 3)) off 6 kE6 0 0 kE6 0 kE6 0 0 0
    let det := det3 G.g00 G.g01 G.g02 G.g01 G.g11 G.g12 G.g02 G.g12 G.g22
    ⟨det3 G.r0 G.g01 G.g02 G.r1 G.g11 G.g12 G.r2 G.g12 G.g22 / det,
     det3 G.g00 G.r0 G.g02 G.g01 G.r1 G.g12 G.g02 G.r2 G.g22 / det,
     det3 G.g00 G.g01 G.r0 G.g01 G.g11 G.r1 G.g02 G.g12 G.r2 / det⟩
  if !qcheckF A B w0 U then return none
  return some (w0, U)

/-- a proposed witness -/
inductive FWit where
  | a (w : V3)
  | q (w0 : V3) (U : Array V3)
deriving Inhabited

def ovl (A B : Cell) : Option FWit :=
  match overlapF A B with
  | some w => some (.a w)
  | none => match overlap2F A B with
    | some (w0, U) => some (.q w0 U)
    | none => none

def FWit.swap : FWit → FWit
  | .a w => .a w
  | .q w0 U => .q w0 #[U[3]!, U[4]!, U[5]!, U[0]!, U[1]!, U[2]!]

/-! ## conversion to checker witnesses (as the binary driver: `fxB`, `mag`, `nrm`) -/

/-- `⌊x · 2^K⌋` (wrapped to Int64) for the double with bits `b` -/
def fxB (K : Int) (b : UInt64) : Int64 :=
  let neg := (b >>> 63) == 1
  let ef := ((b >>> 52) &&& 0x7FF).toNat
  let fr := b &&& 0xFFFFFFFFFFFFF
  if fr == 0 && ef == 0 then 0 else
  let m : UInt64 := if ef == 0 then fr else fr ||| 0x10000000000000
  let e : Int := if ef == 0 then -1074 else (ef : Int) - 1075
  let sh : Int := e + K
  if sh ≥ 0 then
    if sh ≥ 8 then Int64.ofInt ((if neg then -(m.toNat : Int) else m.toNat) * (2 ^ sh.toNat : Nat))
    else
      let r := (m <<< sh.toNat.toUInt64).toInt64
      if neg then 0 - r else r
  else
    let k := (-sh).toNat
    if k ≥ 63 then (if neg then -1 else 0) else
    let q := m >>> k.toUInt64
    let exact := (q <<< k.toUInt64) == m
    let r := q.toInt64
    if neg then (if exact then 0 - r else 0 - r - 1) else r

def mag (b : UInt64) : Option Int :=
  let ef := ((b >>> 52) &&& 0x7FF).toNat
  let fr := b &&& 0xFFFFFFFFFFFFF
  if fr == 0 && ef == 0 then none
  else if ef == 0 then some ((Nat.log2 fr.toNat : Int) + 1 - 1074)
  else some ((ef : Int) - 1023 + 1)

/-- `⌈√n⌉` -/
def isqrtC (n : Int) : Int := Id.run do
  if n ≤ 0 then return 0
  let nn := n.toNat
  let mut x : Nat := 2 ^ ((Nat.log2 nn) / 2 + 1)
  for _ in [0:200] do
    let y := (x + nn / x) / 2
    if y ≥ x then break
    x := y
  for _ in [0:4] do
    if x * x > nn then x := x - 1
  for _ in [0:4] do
    if (x + 1) * (x + 1) ≤ nn then x := x + 1
  return (if x * x == nn then x else x + 1)

def wn2 (w : W) : Int := w.x.toInt * w.x.toInt + w.y.toInt * w.y.toInt + w.z.toInt * w.z.toInt

/-- a norm bound: a float guess, accepted only if `nrmOK` passes (else exact `isqrt`); re-checked by the checker -/
def nrm (w : W) : Int64 :=
  let f := fun (x : Int64) => x.toFloat
  let g := Float.sqrt (f w.x * f w.x + f w.y * f w.y + f w.z * f w.z) * (kOne + kE15) + kFour
  let n : Int64 := g.toUInt64.toInt64
  if nrmOK w n then n else Int64.ofInt (isqrtC (wn2 w))

def toWit : FWit → Wit
  | .a w => let w' : W := ⟨fxB 56 w.x.toBits, fxB 56 w.y.toBits, fxB 56 w.z.toBits⟩; .a ⟨w', nrm w'⟩
  | .q w0 U =>
    let v : Array UInt64 := #[w0.x.toBits, w0.y.toBits, w0.z.toBits] ++
      (U.toList.flatMap fun u => [u.x.toBits, u.y.toBits, u.z.toBits]).toArray
    let mx : Int := v.foldl (fun acc x => match mag x with | some m => max acc m | none => acc) 0
    let K : Int := if mx > 5 then 56 - (mx - 5) else 56
    let g (k : Nat) : W := ⟨fxB K v[3 * k]!, fxB K v[3 * k + 1]!, fxB K v[3 * k + 2]!⟩
    let u := #[g 1, g 2, g 3, g 4, g 5, g 6]
    let nu := u.map nrm
    let w := g 0
    .q ⟨w, nrm w, ⟨u[0]!, u[1]!, u[2]!⟩, ⟨u[3]!, u[4]!, u[5]!⟩, ⟨nu[0]!, nu[1]!, nu[2]!⟩, ⟨nu[3]!, nu[4]!, nu[5]!⟩⟩

/-! ## the plan of one node -/

inductive Plan where
  /-- no proposal (an rfar survivor at `MINSIZE`) -/
  | fail
  /-- a spin-free kill `(r, a, b)`; fallback split `(d, m)` if the checker rejects it -/
  | kill (r a b : Nat) (d : Nat) (m : Int64)
  /-- shave: the slice (`low`: `[lo, m]`, else `[m, hi]`) of coordinate `d` is killed by `(r, a, b)` -/
  | shave (d : Nat) (m : Int64) (low : Bool) (r a b : Nat)
  /-- arc-consistency steps; `fin = some i` if they should empty triangle `i`; else / fallback: split `(d, m)` -/
  | ac (steps : List Step) (fin : Option Nat) (d : Nat) (m : Int64)
  /-- a plain split -/
  | split (d : Nat) (m : Int64)
deriving Inhabited

def cSymDeg : Array Int := #[90, 30, 90, 150, 90, 270, 180]

/-- exact collar faces of `N5F64.colJ` (in `Int`): the smallest `lo` and the largest `hi` that pass -/
def faceLo (j : Nat) : Int := N5Far.cdiv ((cSymDeg[j]! - 6) * piIv.hi.toInt) 180
def faceHi (j : Nat) : Int := ((cSymDeg[j]! + 6) * piIv.lo.toInt) / 180
def okLo (box : Box) (j : Nat) : Bool := decide ((cSymDeg[j]! - 6) * piIv.hi.toInt ≤ 180 * (getB box j).lo.toInt)
def okHi (box : Box) (j : Nat) : Bool := decide (180 * (getB box j).hi.toInt ≤ (cSymDeg[j]! + 6) * piIv.lo.toInt)

/-- `split_box`: collar clip, else the widest (scaled) coordinate at its midpoint; `none` = survivor -/
def splitChoice (box : Box) (b : FBox) (sc : Array (FI × FI)) (south4 : Bool) : Option (Nat × Int64) := Id.run do
  let mut best : Float := -1
  let mut bd := 0
  for j in [0:8] do
    let mut w := b.h j - b.l j
    if j % 2 == 1 then
      let i := j / 2
      let mut s := sc[2 * i]!.1.hi
      if i == 3 && south4 then s := max s (2 * (scIv (kHalf * b.l 6) (kHalf * b.h 6)).2.hi)
      w := w * s
    if w > best then best := w; bd := j
  -- collar clipping
  let mut out := 0
  let mut nout := 0
  for j in [0:7] do
    if !(okLo box j && okHi box j) then out := j; nout := nout + 1
  if nout == 1 then
    let I := getB box out
    let lowOut := !okLo box out
    let m : Int := if lowOut then faceLo out else faceHi out
    if I.lo.toInt < m && m < I.hi.toInt && !(lowOut && !okHi box out) then
      return some (out, Int64.ofInt m)
  if best < MINSIZE then return none
  let I := getB box bd
  return some (bd, fdiv (I.lo + I.hi) 2)

def setHiF (b : FBox) (j : Nat) (m : Int64) : FBox := ⟨b.lo, b.hi.set! j (m.toFloat / two56)⟩
def setLoF (b : FBox) (j : Nat) (m : Int64) : FBox := ⟨b.lo.set! j (m.toFloat / two56), b.hi⟩

/-- shaving: the first end slice killed by the `Float` spin-free model -/
def shaveF (box : Box) (b : FBox) (sc : Array (FI × FI)) : Option (Nat × Int64 × Bool × Nat × Nat × Nat) := Id.run do
  for j in [0:8] do
    let I := getB box j
    let w := I.hi - I.lo
    for k in [1:7] do
      let m := I.lo + (w >>> k.toInt64)
      if !(I.lo < m && m < I.hi) then continue
      let b' := setHiF b j m
      if let some (r, a, c) := spinfreeF b' (sc.set! j (scIv (b'.l j) (b'.h j))) then return some (j, m, true, r, a, c)
    for k in [1:7] do
      let m := I.hi - (w >>> k.toInt64)
      if !(I.lo < m && m < I.hi) then continue
      let b' := setLoF b j m
      if let some (r, a, c) := spinfreeF b' (sc.set! j (scIv (b'.l j) (b'.h j))) then return some (j, m, false, r, a, c)
  return none

/-- the arc-consistency rounds of `process` (Float decisions); returns the steps and the emptied triangle -/
def acRounds (b : FBox) (south4 : Bool) (dom0 : Dom) : List Step × Option Nat := Id.run do
  let tds : Array TriD := #[default, triD b south4 1, triD b south4 2, triD b south4 3, triD b south4 4]
  let dcmax := max (max tds[1]!.Dc tds[2]!.Dc) (max tds[3]!.Dc tds[4]!.Dc)
  let mut dom : Array (Array (Nat × Nat)) := #[#[], (getD' dom0 0).toArray, (getD' dom0 1).toArray,
    (getD' dom0 2).toArray, (getD' dom0 3).toArray]
  let mut steps : Array Step := #[]
  for _round in [0:40] do
    let cells : Array (Array Cell) := (Array.range 5).map fun i =>
      if i == 0 then #[] else dom[i]!.map fun u => makeCell tds[i]! u
    let mut D : Array (Array Nat) := (Array.range 5).map fun i => Array.range dom[i]!.size
    -- unary vs T0
    for i in [1:5] do
      let mut nd : Array Nat := #[]
      for k in D[i]! do
        match ovl cellT0 cells[i]![k]! with
        | some w => steps := steps.push (.u i dom[i]![k]!.1 dom[i]![k]!.2 (toWit w))
        | none => nd := nd.push k
      D := D.set! i nd
      if nd.isEmpty then return (steps.toList, some i)
    -- binary AC-3 with a pair cache
    let mut pc : Std.HashMap Nat (Option FWit) := {}
    let mut changed := true
    while changed do
      changed := false
      for i in [1:5] do
        for j in [1:5] do
          if i == j then continue
          let mut nd : Array Nat := #[]
          for k in D[i]! do
            let mut all := true
            let mut ws : Array Wit := #[]
            for l in D[j]! do
              let sw := i > j
              let a := if sw then j else i
              let ka := if sw then l else k
              let c := if sw then i else j
              let kc := if sw then k else l
              let key := ((a * 8 + c) <<< 48) ||| (ka <<< 24) ||| kc
              let r ← match pc.get? key with
                | some r => pure r
                | none => do
                  let r := ovl cells[a]![ka]! cells[c]![kc]!
                  pc := pc.insert key r
                  pure r
              match r with
              | none => all := false; break
              | some w => ws := ws.push (toWit (if sw then w.swap else w))
            if all then
              steps := steps.push (.b i dom[i]![k]!.1 dom[i]![k]!.2 j ws.toList)
              changed := true
            else nd := nd.push k
          D := D.set! i nd
          if nd.isEmpty then return (steps.toList, some i)
    for i in [1:5] do
      dom := dom.set! i (D[i]!.map fun k => dom[i]![k]!)
    -- refine spins whose slack dominates
    let mut ref := false
    for i in [1:5] do
      let u0 := dom[i]![0]!
      if S7 * binHw u0 > SPINF * dcmax && u0.1 < 40 then
        dom := dom.set! i (dom[i]!.toList.flatMap refineB).toArray
        steps := steps.push (.r i)
        ref := true
    if !ref then break
  return (steps.toList, none)

/-- **the proposer** (untrusted): what to do at a node that is not inside the collar -/
def plan (south : Bool) (box : Box) (dom : Dom) : Plan :=
  let b := fbox box
  let sc := scAll b
  match splitChoice box b sc south with
  | none => .fail
  | some (d, m) =>
    match spinfreeF b sc with
    | some (r, a, c) => .kill r a c d m
    | none =>
      match shaveF box b sc with
      | some (j, mm, low, r, a, c) => .shave j mm low r a c
      | none =>
        let (steps, fin) := acRounds b south dom
        .ac steps fin d m

end N5Native
