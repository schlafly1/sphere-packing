import RealFPGridN6.Problem6

/-! Emit the N=6 problem text: from realfp's RealFPMathlib/, with SP = the sphere-packing checkout,
  lake lean SP/n6/realfp/EmitProblem6.lean
writes ./n6.problem (goal constants: the D2 defaults of RealFP.N6.P6.Goals) and, [D4],
./n6.auto.problem (the same with the auto-leaf flag line `auto 1`) in the current directory, or in the
directory N6_OUT_DIR if that is set. (Formerly realfp grid/n6/EmitProblem6.lean, which wrote
../grid/n6/.) sphere-packing keeps the committed n6.problem as n6/global/n6.problem (same bytes). -/

/-- Output path: `name` in `N6_OUT_DIR`, or in the current directory. -/
def outPath (name : String) : IO String := do
  match ← IO.getEnv "N6_OUT_DIR" with
  | some d => return d ++ "/" ++ name
  | none => return name

open RealFP.N6.P6

#eval show IO Unit from do
  match problemText6 {} with
  | some s => IO.FS.writeFile (← outPath "n6.problem") s; IO.println s!"wrote {s.length} chars"
  | none => IO.println "problemText6 = none"

#eval show IO Unit from do
  match problemText6 {} (auto := true) with
  | some s => IO.FS.writeFile (← outPath "n6.auto.problem") s; IO.println s!"wrote {s.length} chars (auto)"
  | none => IO.println "problemText6 auto = none"
