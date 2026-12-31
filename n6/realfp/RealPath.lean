import RealFPGridN6.RealPath

/-! Real-path check (DRAFT, small samples only): from lean-n6/,
  N6_PRODUCER=DATA_DIR lake lean ../n6/realfp/RealPath.lean
Reads math's producer files under the directory N6_PRODUCER (read-only; default `producer`, relative to the
current directory). -/

#eval show IO Unit from do
  let d := (← IO.getEnv "N6_PRODUCER").getD "producer"
  RealFP.N6.RealPath.run d 25 400 true
