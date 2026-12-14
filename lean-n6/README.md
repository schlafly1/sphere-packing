# lean-n6: N=6 congruent spherical triangles (Lean 4.36)

Copyright (c) 2026 Roger Schlafly. Apache-2.0 (see the repository LICENSE).

Work in progress (phase 2) toward a Lean proof that the D3 antiprism q*(6) is the optimal packing of
six congruent equilateral spherical triangles, at interior angle θ* ≈ 96.000227945755°.

## Pins

* Lean `leanprover/lean4:v4.36.0` (`lean-toolchain`).
* realfp: `github.com/schlafly1/realfp` at commit **710c5a45fd5d9336ed8a5c5d2f5cb7189e475d57**
  (main, 2026-12-14), subdirectory `RealFPMathlib` (git require in `lakefile.lean`).
* Mathlib v4.36.0 (`fc4f59e`), pinned transitively through realfp's `RealFPMathlib/lake-manifest.json`.

Build: `lake exe cache get` (Mathlib), then `lake build` (default target `N6`) and
`lake build N6Axioms` for the axiom audit. realfp's core and the needed `RealFPMathlib` modules
are built from source on first use. The N6 modules themselves take about 3 min with
`LEAN_NUM_THREADS=2` (about 2 min of it is the `native_decide` Krawczyk check).

## Layout

| file | content |
|---|---|
| `N6/SphereTriangles/{Basic,PoseCell,RotEuler,N5Collar,N5Pinning}.lean` | vendored from `lean/SphereTriangles` (commit 7cac3e1), ported from 4.35 + module system to 4.36 without it; otherwise unchanged |
| `N6/Packing.lean` | `TrianglePacking n`, `CongruentToVerts`, `edgeCosOfAngle` |
| `N6/Defs.lean` | rotations, `refVerts`, `R0`, `T0`, `E1`, `E2`, `Dfold`, `StarBox`, `IsAntiprismParam`, `c2Axis`, `C2` |
| `N6/Center/Exprs.lean` | realfp `IExpr`s for E1, E2, D and the proofs that they denote the definitions |
| `N6/Center/KrawSound.lean` | from a Krawczyk check to `∃! p, IsAntiprismParam p` (D via `hasDerivAt_denote`) |
| `N6/Center/Kraw.lean` | the binary64 Krawczyk certificate, checked by `native_decide`; `antiprismParam_existsUnique` |
| `N6/Star.lean` | `starParam`, `thetaStar`, `cosEdgeStar`, `thetaStar_deg`, π/3 < θ* < π, θ_t < θ*, `frameD3`, `antiprismVerts`, `bodyVerts` |
| `N6/Shrink.lean` | N5Shrink generalized to `TrianglePacking n` |
| `N6/Exist/Rot.lean` | rotations as `IsRot`, the half-turn `C2u`, rotZ algebra |
| `N6/Exist/Atoms.lean`, `AtomsSound.lean` | interval enclosures (13 atoms) at starParam; strict incidences and far-pair planes (`native_decide`) |
| `N6/Exist/Antiprism.lean` | b6: exact contacts (E1, C₂-fixed edge, E2) and `antiprism_packing : ∃ P : TrianglePacking 6 cosEdgeStar, …antiprismVerts` |
| `N6/Flex/Family.lean` | b3 algebra: along the D3 family every active incidence is E1, 0 or c₀·E2 (`famInc_eq`) |
| `N6/Lambda/JBounds.lean` | b4: rational enclosures (±2e-9) of the 18×15 Jacobian `Jb`, checked by realfp over a tightened atom box (`atoms_ok2`, `j_ok`) |
| `N6/Lambda/Lambda.lean` | b4: exact multiplier `lam` (4 coordinates fixed, 14 from a verified 14×14 interval solve `lin_ok`), `lam_ker : Jᵀλ = 0`, `lam_pos : λ > 0.0301` |
| `N6/Psatz/Taylor.lean` | b5 analytic core: ray derivatives of g_m as word sums, |g⁽ⁿ⁾| ≤ L1ⁿ|N||V|, third-order Taylor with Lagrange remainder (`gm_taylor`) |
| `N6/Psatz/Coef.lean` | b5: Taylor coefficients J1 = -J, Hm, Cm in the 15 body coordinates (`gN1`–`gN3`), λ·J1 = 0 (`lam_lin`) |
| `N6/Flex/Flex.lean`, `Body.lean`, `Dsym.lean` | b3 analysis: body-coordinate Jacobian `Jb` (18×15), flex `dsym`, `flex : J·d_sym = 0`, `dsym_c5_pos`, `inc_zero` |
| `N6/Statement.lean` | `n6_main`, `n6_nonempty_iff`, `n6_angle`, `local_L25` (approved statement; not yet proved) |
| `N6Axioms.lean` | `#print axioms` audit |
| `scripts/KFind.lean` | untrusted certificate search (`lake lean scripts/KFind.lean`, about 6 min) |

## Status

Proved (axioms: propext, Classical.choice, Quot.sound, plus two `native_decide` axioms
`cert64_ok` and `dom12_ok`): `antiprismParam_existsUnique`, `thetaStar_deg`, `thetaT_lt_thetaStar`,
`pi_div_three_lt_thetaStar`, `thetaStar_lt_pi`.

Proved (b6; same axioms plus `native_decide` axioms `atoms_ok` and `incOK_true`):
`Exist.antiprism_packing` — the D3 antiprism is a `TrianglePacking 6 cosEdgeStar`.

Proved (b3; native_decide axioms `cert64_ok`, `dom12_ok`, `atoms_ok`, `dom_ok`, resp. `dsym_check`):
`Flex.flex` (J·d_sym = 0 for all 18 active incidences, i.e. rank J ≤ 14), `Flex.dsym_c5_pos`
(d_sym(c₅) > 0), `Flex.inc_zero` (g_m(0) = 0). `Flex.famInc_eq` uses the standard axioms only.

Proved with the standard axioms only: `Center.existsUnique_of_check`, `e1_denote`, `e2_denote`,
`dE_denote`, `Shrink.exists_shrink`, `Shrink.nonempty_of_lt`, `Exist.zeroE1`, `zeroC`, `zeroE2`.

Proved (b4; native_decide axioms as `#print axioms` lists in `N6Axioms.lean`, adding `atoms_ok2`,
`j_ok`, `lin_ok`, `lbnds_cover`): `Flex.lam_ker` (Σ_m λ_m J_m,(b,q) = 0 for all 15 body coordinates;
the c₅ row comes from `flex` and `dsym_c5_pos`), `Flex.lam_pos` (every λ_m > 0.0301; the plan's
0.0302 is slightly too strong, numerically min λ ≈ 0.0301869).

b5 in progress: proved `Psatz.gm_taylor` (axioms of `inc_zero`: cert64_ok, dom12_ok, atoms_ok, dom_ok): |g_m(x) − (P1 + P2/2 + P3/6)| ≤
|N||V| L1⁴/24 with L1 the ℓ¹ norm of the coordinates of T_i, T_j, and `gN1`–`gN3` identifying P1, P2, P3
with J1·x, xᵀHm x, Cm[x,x,x]; `lam_lin` (Σ λ_m J1_m·x = 0) uses b4's axioms. Still to do for b5: interval
enclosures of the word coefficients, the multiplier K0 and the PD certificate, the wedge side condition.

Build helper: `scripts/lbuild.sh <targets>` runs `lake build` with LEAN_NUM_THREADS=3 and a 9 GB RSS
watchdog on lean (`ulimit -v` makes Lean fail to create threads); the lakefile passes `-M8500` as a
weak (untraced) Lean arg.

Remaining `sorry` (all in `N6/Statement.lean`): `n6_main`, `n6_nonempty_iff`, `n6_angle`, `local_L25`.
