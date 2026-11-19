import N5Far.Comp
open N5Far N5Far.Iv
def main : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut acc : Int := 0
  for k in [0:20000] do
    acc := acc + (sincosPt (1000000000000000000000000 + k)).1.lo
  let t1 ← IO.monoNanosNow
  IO.println s!"sincosPt: {(t1 - t0).toFloat / 20000.0 / 1000.0} us  {acc % 7}"
  let T : Iv := ⟨1779229508089945872400384, 1832779356590405895323648⟩
  let P : Iv := ⟨1195651704663291629404160, 1265984157878779388100608⟩
  let t2 ← IO.monoNanosNow
  let mut c : Nat := 0
  for k in [0:2000] do
    if cellOKc (k % 2 == 0) ⟨T.lo + k, T.hi⟩ P (binIv (5, 12)) (453996698325572288, (-595747328777163904), 876470258451060480) then c := c + 1
  let t3 ← IO.monoNanosNow
  IO.println s!"cellOKc: {(t3 - t2).toFloat / 2000.0 / 1000.0} us {c}"
  let t4 ← IO.monoNanosNow
  for k in [0:2000] do
    if (cellN (frameI false (pt (T.lo + k)) (pt P.lo)) (pt 5)).1.x.lo > 0 then c := c + 1
  let t5 ← IO.monoNanosNow
  IO.println s!"cellN(point): {(t5 - t4).toFloat / 2000.0 / 1000.0} us {c}"
  let t6 ← IO.monoNanosNow
  for k in [0:20000] do
    if (Iv.mul ⟨T.lo + k, T.hi⟩ P).lo > 0 then c := c + 1
  let t7 ← IO.monoNanosNow
  IO.println s!"Iv.mul: {(t7 - t6).toFloat / 20000.0} ns {c}"
