# lean-n4: four squares, exact optimality (Lean 4.36)

Copyright (c) 2026 Roger Schlafly. Apache-2.0.

Goal: a Lean proof that the optimal circumradius of four congruent regular spherical squares is exactly
`R* = arctan √(1 + √5)` and that the `D₂` configuration is the only optimal packing, replacing the earlier
`R_opt(4) < R* + 0.01` (`../lean-realfp`).  The computer certificates are in `../n4-exact`.

**Status (Dec 17, 2026, PST): scaffold plus first proved layer.**  The main theorems are stated and proved
*from* a hypothesis structure `ExactFacts` whose fields are exactly the pieces not yet in Lean.  There is no
`sorry` and no `axiom` anywhere in the package.  This package has **not** been checked with `lake build` yet:
each module was elaborated with Lean 4.36.0 one file at a time against an existing Mathlib v4.36.0 (fc4f59e)
build, with no errors (output in `audit/print_axioms_output.txt`).  A real `lake build` on a build machine is
the next step.

## Layout and dependencies

    ../lean (Lean 4.35 sources, recompiled here with 4.36 as in ../lean-realfp)
      SphereTriangles.Basic ── SphereTriangles.SquaresN3 ── FourSquares.Packing ─┐
      SphereTriangles.PoseCell, FourSquares.Tree ── FourSquares.Gauge ── FourSquares.Main
                                                                              │
    FourSqExact.Basic ◄───────────────────────────────────────────────────────┘
      ├── FourSqExact.Shrink
      │     └── FourSqExact.Gauge ──┐
      └── FourSqExact.Candidate ────┴── FourSqExact.Main ── FourSqExact (root) ── FourSqExactAxioms

* `lakefile.lean`: package `n4exact`; requires realfp `RealFPMathlib` at e1cf52c (the `lean-n6` pin; Mathlib
  v4.36.0 fc4f59e); `lake-manifest.json` is `lean-n6`'s with the package renamed.  Default target `FourSqExact`;
  `FourSqExactAxioms` is the axiom audit.
* `setup.sh`: `lake exe cache get`; `bash setup.sh build` also runs `lake build` and the audit.

## Modules

| module | contents | status |
|---|---|---|
| `Basic` | `Rstar = R0 = arctan √(1+√5)`, `Rd` (binary64 `R* − 10⁻¹⁰`), `cos² R* = √5 − 2`; inradius parameters `sOf, tOf` (`tan r = tan R/√2`) and `circumradius_sOf_tOf`; `Packing4At`; unit vertices `vert` (`vert_unit`, `dot_c_vert`); `CongruentToVerts`, `SameSquare`, `FrameCongruent`; `isPacking4_perm` | all proved |
| `Shrink` | `packing_mono` (packing at `R` ⇒ packing at every `R' ∈ (0, R]`), `tan_le_of_le_circumradius`, `packing_at_of_le_circumradius`, `circumradius_le_pi_div_two` | all proved |
| `Gauge` | `tammes4` (four unit vectors have a pair with cosine `≥ −1/3`), `exists_closest_pair`, `exists_perm_01`, `gauge_relabel` (relabel so that (0,1) is a closest pair with `−1/3 ≤ c₀·c₁ ≤ 2t² − 1`), `tammes_t_sq` (`t² ≥ 1/3`), `domainAt R` | proved; `EulerGauge R` (the Euler-angle part) is a stated `Prop`, not proved |
| `Candidate` | exact `D₂` vertices `candVerts` in `ℚ(√2, √τ)`; `candVerts_unit`, `candVerts_adj` (sides `cos² R*`), `candVerts_diag` (diagonals `cos 2R*`): each candidate square is regular with circumradius `R*` | proved; `CandidateExists` (pairwise disjointness) is a stated `Prop`, not proved |
| `Main` | `ExactFacts`, `CongruenceFacts`, `EulerGaugeF`; `unique_at_Rstar`, `no_packing_above`, `circumradius_le_Rstar`, `n4_exists`, `n4_main` | the assembly is proved; the theorems take `H : ExactFacts InCollar` as a hypothesis |

## Axiom budget

* **Now:** every theorem listed in `FourSqExactAxioms.lean` depends only on `[propext, Classical.choice,
  Quot.sound]`.  The main theorems are conditional on `ExactFacts` (an explicit hypothesis, not an axiom).
* **Planned:** the certificate replays (global chunks and pair table, shell leaves, center bound) go through
  realfp.  As in `lean-n6`, there will be two forms: a fast one whose check runs by `native_decide` (adds
  `Lean.ofReduceBool`/`Lean.trustCompiler` and realfp's C-kernel trust), and a pure-checker form with only the three
  standard axioms (much slower).  The README and the audit will keep the two lists separate.

## The open fields of `ExactFacts` (roadmap)

| field | content | evidence now | plan in Lean |
|---|---|---|---|
| `Rd_lt` | `R_d < R*` | interval, `n4-exact/center/cand_frames.py` | realfp `interval` tactic (as `lean-realfp/FourSqRealfp/Numeric.lean`) |
| `congr` | frame congruence preserves packings and vertex congruence | elementary | prove (dot-preserving maps are linear; interiors and vertices transform) |
| `gauge` | `EulerGaugeF R_d`: every packing is frame-congruent to some admissible `gaugeSquare x`, `x ∈ domainAt R_d` | paper; relabeling and the `θ₁` range proved in `Gauge` | Euler angles from `N6/Global/Pose.lean` and `N6/Global/Euler.lean`; quarter-turn reduction of `ψₖ`; mirror for `φ₂ ∈ [0, π]` |
| `cover` | every admissible gauge point at `R_d` is in the collar | 4,096 chunk certificates, 551,233,372 nodes, `n4global_check` VERIFIED; pair table 8,100 cells VERIFIED | soundness of the five atoms (minpair, cap, tab, vert, collar), then replay of the pair table and the chunk trees via realfp (`native_decide` and pure forms); fix `InCollar` concretely (planned `Collar.lean`) |
| `local_` | a packing at `R*` in the collar is congruent to the candidate | shell: 77,745 nodes, `n4shell_check` VERIFIED; center: `ρ_cert = 10663/500000` (exact `K` + intervals + exact `LDLᵀ`) | weighted-leaf soundness and shell replay (the `N6/Local` pattern); center bound by multipliers and a Taylor/Krawczyk-style bound (the `N6/Psatz`, `N6/Center` pattern) |
| `tight` | the candidate frames are not a packing at any `R > R*` | exact algebra | a contact point of the candidate lies in both open interiors once the squares grow |
| `exists_` | `CandidateExists` | exact `K` check, `programs/squares/n4_upper_exact.py` | `RegSquare` frames from `candVerts`; separation certificates (shared edge normal for the two full-edge pairs, nonnegative normal combinations for the four sliding pairs) |

Also planned: the `(s, t)` form of uniqueness (`circumradius s t = R*` forces `(s, t) = (sOf R*, tOf R*)`) and a
`Statement.lean` with the final statements, as in `lean-n6`.

## Build

Not done on the box where this was written (heavy builds stay off it).  On a build machine (for example aegis,
or by @lean):

    cd lean-n4
    bash setup.sh build        # lake exe cache get; lake build; lake build FourSqExactAxioms

Expected: no errors, no `sorry` warnings, and the audit output of `audit/print_axioms_output.txt`.
