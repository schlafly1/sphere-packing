import N6.Center.KrawSound
import RealFPMathlib.RootTactic
open Interval64.KF N6.Center RealFP.Roots

def showQ (q : ℚ) : String := if q.den == 1 then s!"({q.num} : ℚ)" else s!"({q.num} / {q.den} : ℚ)"
def showL {α} (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"
def showKI (x : KI) : String := s!"⟨{x.lo}, {x.hi}⟩"
set_option profiler true
set_option profiler.threshold 1000
#eval show IO Unit from do
  match RealFP.RootTactic.krawWhole Fs bs with
  | .ok c =>
    IO.println s!"OK q={c.q}"
    IO.FS.writeFile "cert64.txt"
      ("{ m := " ++ showL showQ c.m ++ ",\n  Y := " ++ showL (showL showQ) c.Y ++ ",\n  Z := " ++
        showL (showL showQ) c.Z ++ ",\n  q := " ++ showQ c.q ++ ",\n  B := " ++ showL showKI c.B ++
        ",\n  J := " ++ showL showKI c.J ++ " }\n")
  | .error e => IO.println s!"ERR {e}"
