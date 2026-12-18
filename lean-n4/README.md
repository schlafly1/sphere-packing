# lean-n4: four squares, exact optimality (Lean 4.36)

Copyright (c) 2026 Roger Schlafly. Apache-2.0.

Goal: a Lean proof that the optimal circumradius of four congruent regular spherical squares is exactly
`R* = arctan √(1 + √5)` and that the `D₂` configuration is the only optimal packing, replacing the earlier
`R_opt(4) < R* + 0.01` (`../lean-realfp`).  The computer certificates are in `../n4-exact`.

**Status (Dec 17, 2026, PST): `local_` (`n4_local_unconditional`) AND the 90×90 pair table (`n4_table_sound : TableSound n4TabData`, via `TableCheck` + `TableCert` replaying all 8,100 cells / 288,022 nodes of `n4-exact/table/table_90x90.cert`) are now completely proved in Lean.  `exactFacts_of_global_tree` reduces `ExactFacts InCollar` (and hence `four_squares_exact`) to the single remaining hypothesis `hgt : gt.Valid n4TabData B` (the global cover tree over `domainAt Rd`).**  The main theorems are stated and proved
*from* a hypothesis structure `ExactFacts` whose fields are exactly the pieces not yet in Lean.  `R_d < R*`,
the congruence plumbing, the Euler-angle gauge, tightness of the candidate and existence (the candidate is a
packing at `R*`) are now proved in Lean, so `n4_exists` is unconditional and the rest is conditional only on
the two computer certificates.  There is no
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
      ├── FourSqExact.Congr ─────────┐
      ├── FourSqExact.Numeric ───────┤
      └── FourSqExact.Candidate ─────┤
            ├── FourSqExact.Tight ───┤   (Tight also imports Congr)
            └── FourSqExact.CandPacking ┤
      FourSqExact.Euler (Congr, Gauge) ┴── FourSqExact.Main ── Collar ── GlobalAtoms ── Local
                                                                     ├── Rodrigues ── LocalModel ── RodriguesTaylor ── Center ── ShellCalculus ── ShellCheck ── ShellCert ──┐
                                                                     │                                  CenterData ─────────────┘                                              │
                                                                     └─────────────── TableGeom ── TableCheck ── TableCert ────────────────────────────────────────────────────┴── Statement ── FourSqExact (root) ── FourSqExactAxioms

* `lakefile.lean`: package `n4exact`; requires realfp `RealFPMathlib` at e1cf52c (the `lean-n6` pin; Mathlib
  v4.36.0 fc4f59e); `lake-manifest.json` is `lean-n6`'s with the package renamed.  Default target `FourSqExact`;
  `FourSqExactAxioms` is the axiom audit.
* `setup.sh`: `lake exe cache get`; `bash setup.sh build` also runs `lake build` and the audit.

## Modules

| module | contents | status |
|---|---|---|
| `Basic` | `Rstar = R0 = arctan √(1+√5)`, `Rd` (binary64 `R* − 10⁻¹⁰`), `cos² R* = √5 − 2`; inradius parameters `sOf, tOf` (`tan r = tan R/√2`) and `circumradius_sOf_tOf`; `Packing4At`; unit vertices `vert` (`vert_unit`, `dot_c_vert`); `CongruentToVerts`, `SameSquare`, `FrameCongruent`; `isPacking4_perm` | all proved |
| `Shrink` | `packing_mono` (packing at `R` ⇒ packing at every `R' ∈ (0, R]`), `tan_le_of_le_circumradius`, `packing_at_of_le_circumradius`, `circumradius_le_pi_div_two` | all proved |
| `Gauge` | `tammes4` (four unit vectors have a pair with cosine `≥ −1/3`), `exists_closest_pair`, `exists_perm_01`, `gauge_relabel` (relabel so that (0,1) is a closest pair with `−1/3 ≤ c₀·c₁ ≤ 2t² − 1`), `tammes_t_sq` (`t² ≥ 1/3`), `domainAt R` | proved; `EulerGauge R` (the Euler-angle part) is stated here and proved as `Main.eulerGauge` (via `Euler`) |
| `Candidate` | exact `D₂` vertices `candVerts` in `ℚ(√2, √τ)`; `candVerts_unit`, `candVerts_adj` (sides `cos² R*`), `candVerts_diag` (diagonals `cos 2R*`): each candidate square is regular with circumradius `R*` | proved; `CandidateExists` is stated here and proved in `CandPacking` |
| `Congr` | dot-preserving maps are linear and injective; adjoint `adj`; `isPacking4_of_frameCongruent` (frame congruence preserves packings), `vert_map` (an isometry permutes the vertices of a `SameSquare` image), `congruentToVerts_of_frameCongruent` | all proved |
| `Numeric` | `Rd_lt_Rstar`: `R_d < R*` (arctan power series with alternating-series bounds, two `arctan_add` steps, rational comparisons; no interval library) | proved |
| `Tight` | `candidate_tight`: frames vertex-congruent to the candidate at `R*` are not a packing at any `R ∈ (R*, π/2)` (a shared candidate vertex is an interior point of both enlarged squares, `vert_mem_interior`) | proved |
| `CandPacking` | `sqOfVerts` (a `RegSquare` from four vertices with the right dot table), `vert_sqOfVerts`, `pos_Mg` (edge normals as vertex combinations); candidate squares `Qc`; for each of the six pairs one edge normal of one square is exactly minus an edge normal of the other (`Mc_sum_ij`, in `ℚ(√2, √τ)`), so the interiors are disjoint; `candidate_packing`, `candidate_exists` | proved |
| `Euler` | vector algebra (`expand3` via the Gram determinant), Euler frames `F0, F1, F2`, `gauge_frame` (the gauge squares in Euler form), `fit_square` (quarter-turn reduction of `ψ` into `[0, π/2]` using the eight symmetries allowed by `SameSquare`), `polar` (polar angles, `φ ∈ [0, π]` when `y ≥ 0`), `frame_L` (the isometry `c₀ ↦ e_z`, `c₁ ↦ (sin θ₁, 0, cos θ₁)`, mirrored so `y(c₂) ≥ 0`), `euler_gauge` | proved |
| `Collar` | the concrete `InCollar` (C collar atom `k K`, one-to-one with `n4global_check.c`): C frames `searchMat` (= `searchFrame`, `searchMat_mulVec`), exact candidate frames `candG` (`center/cand_frames.py`, `orth_candG`), gauge-label map `gaugePerm = (0,2,3,1)`, the C reference rotation `QI` with its exact binary64 angles, `relRot`, `cosAng`, `sinAng`, `angleOf`, `rhoC` = binary64 0.15; conjugation invariance of the angles (`cosAng_conj`, `sinAng_conj`); `collar_handoff` (collar point ⇒ orthogonal `B` and body-frame rotations `Rp q` with `Σ angle² ≤ ρ²`) | proved |
| `GlobalAtoms` | the five C leaf atoms as real predicates (`GAtom.Holds`): minpair, cap (`cos2r_eq` matches C `setR`), vert (`bpt`, `insideAt`; `bpt_closed`, `mem_interior_of_inside`, `overlap_of_boundary`), tab (`TabHolds`, given `TableSound`), collar; `GAtom.sound`; certificate trees `GTree`, `GTree.cover` (split induction), `cover_of_tree` (valid tree over a box ⊇ `domainAt R_d` + sound table ⇒ `cover` for the concrete `InCollar`) | proved; `TableSound` and the per-leaf interval checks are the replay inputs |
| `Local` | local model `LocalModel` (`Pack`, wedge functions with `wedge_sound`), shell atoms `LAtom` (out, center, weighted), `weighted_leaf_sound`, `LTree.sound` (split induction), `shellBox`, `shell_cover`; center ball: `center_unique` (multipliers `λ ≥ 0` with `Σ λ f > 0` off 0), `pos_of_quadratic` (quadratic dominates cubic: `μ|ω|² − C|ω|³` with `Cρ < μ`); `LocalReduction` and `local_of_certificates` (⇒ the field `local_`) | proved (abstract framework; instantiated concretely in `LocalModel`) |
| `Rodrigues` | `SO3`, skew-symmetric `hat` map, `axial` vector, Rodrigues exponential `rodMat` (`rodMat_so3`, `det_rodMat`), SO(3) Rodrigues formula (`so3_rod_formula`), and unique Rodrigues logarithm on `θ ∈ [0, π)` (`rodrigues_log`, `rodrigues_log_norm`, `so3_Rp`) | all proved |
| `LocalModel` | concrete `n4LocalModel : LocalModel` (24 contact specs matching `n4shell_check.c` / `center_iv.py`, `contactH`, `contactWedge`, `n4_wedge_sound`), concrete `n4LocalReduction : LocalReduction n4LocalModel` (Rodrigues log of `Rp q`, gauge-to-candidate relabeling, congruence at `ω = 0`), and `local_of_shell_and_center` | all proved |
| `TableGeom` | pair-table witness soundness (`bptS`, `TableWitness`, `tableWitness_overlap`, `tableSound_of_witness`, recursive cell boxes `TabBoxTree`, `tableSound_of_cell_trees`) and SO(3) ZYZ decomposition mod `π/2` (`zyz_decomp`, `tabHolds_of_zyz`) matching `n4global_check.c` | all proved |
| `RodriguesTaylor` | elementary `sin`/`cos` Taylor bounds on `[0, ∞)`, Rodrigues perturbation & degree-2/3 remainder bounds (`abs_rot_dot_sub_le`, `abs_contact_sub_tay2_le`, `abs_contact_sub_tay3_le`), rounded-`LDLᵀ` quadratic-form lower bound (`quadForm_ge_of_ldlt`), and cubic slice-norm bound (`cubic_abs_le_of_slices`) | all proved |
| `CenterData` | exact `ℤ[√2, √τ]` contact/Taylor/Hessian/cubic tables (`KInt`, `M_tbl`, `C_tbl`) and 19 rounded-integer `LDLᵀ` certificates verified by Lean's kernel `decide +kernel` (standard axioms only; zero `native_decide`) | all proved |
| `Center` | unconditional center-ball uniqueness `center_ball_unique` for `n4LocalModel` at `rhoIn = 53 / 2500 = 0.0212` (`μ = 3271/100000`, `c_spec = 13535/10000`, `B₄ = 87/10`, `C_tot · rhoIn = 0.032604328 < 0.03271 = μ`) | all proved (standard axioms only) |
| `ShellCalculus` | degree-13 `sin`/`cos` Taylor bounds, 5-term alternating-series bounds `rodA_bounds`/`rodB_bounds`/`rodC_bounds`, left Jacobian `leftJac`, exact first/second derivatives of `rodMat · x`, Lipschitz constant `1` (`vnorm_rodMat_sub_le`), second-order constant `1` (`vnorm_rodMat_d2_le`), and `n4LocalModel` bounds `contact_wedge_of_center` and `contact_taylor_bound` | all proved (standard axioms only) |
| `ShellCheck` | pure-`ℤ` scaled interval arithmetic (`S = 2^44`), exact `gridStep = 3/10240` integer boxes, `O`/`C`/`W` leaf verifiers (`checkO_sound`, `checkCExact_sound`, `checkW_sound`), streaming `ByteArray` certificate walker, and `checkShellStr_valid : checkShellStr s = true → ∃ lt : LTree, lt.Valid n4LocalModel rhoIn (3 / 20) (shellBox (3 / 20))` | all proved (standard axioms only) |
| `ShellCert` | embeds `../n4-exact/local/shell_015.cert` (77,745 nodes) via `include_str`; isolates the single `native_decide` evaluation `shell_cert_ok`; derives `n4_shell_valid`, `n4_local_shell_cover`, and `n4_local_unconditional` | proved (isolated `native_decide` in `shell_cert_ok`) |
| `Statement` | `st_unique`, `exactFacts_of_concrete_certificates` (standard axioms only; conditional on shell tree, pair table, and global cover), `exactFacts_of_global_certificates` (plugs in `n4_local_unconditional`; conditional only on pair table `hT` and global cover `hgt`), `exactFacts_of_certificates`, `four_squares_exact` | proved; only global cover (`hT`, `hgt`) remains |
| `Main` | `ExactFacts` (fields `cover`, `local_`), `congruenceFacts`, `EulerGaugeF`, `eulerGaugeF_Rd`, `eulerGauge`; `unique_at_Rstar`, `no_packing_above`, `circumradius_le_Rstar`, `n4_exists` (unconditional), `n4_main` | the assembly is proved; all but `n4_exists` take `H : ExactFacts InCollar` as a hypothesis |

## Axiom budget

* **Now:** every theorem listed in `FourSqExactAxioms.lean` depends only on `[propext, Classical.choice,
  Quot.sound]`.  The upper bound and uniqueness are conditional on `ExactFacts` (an explicit hypothesis, not an
  axiom); existence (`n4_exists`) is unconditional.
* **Planned:** the certificate replays (global chunks and pair table, shell leaves, center bound) go through
  realfp.  As in `lean-n6`, there will be two forms: a fast one whose check runs by `native_decide` (adds
  `Lean.ofReduceBool`/`Lean.trustCompiler` and realfp's C-kernel trust), and a pure-checker form with only the three
  standard axioms (much slower).  The README and the audit will keep the two lists separate.

## What remains for the certificate replay

Everything below is numerical / interval-replay input to `exactFacts_of_concrete_certificates`, not yet proved in Lean (all pure-Lean geometry/algebra glue — `n4_wedge_sound`, `n4LocalReduction`, `tableSound_of_cell_trees`, `zyz_decomp`, `tabHolds_of_zyz` — is now proved):

1. ~~Center certificate (Step 2)~~: **DONE** (`Center.lean`, `center_ball_unique` at `rhoIn = 53 / 2500 = 0.0212`, 100% pure Lean, standard axioms only, zero `native_decide`).
2. ~~Local shell replay (Step 3)~~: **DONE** (`ShellCalculus`, `ShellCheck`, `ShellCert` — all 77,745 shell nodes verified via `native_decide`; `n4_local_unconditional`).
3. ~~Pair-table replay (Step 4a)~~: **DONE** (`TableCheck`, `TableCert` — all 8,100 cells / 288,022 nodes verified via `native_decide`; `n4_table_sound`).
4. **Global chunk verifier & generator (Step 4b)**: **DONE** (`GlobalCheck.lean`, standard axioms only — exact `Box64` binary64 tracking, `rootBox64_covers_domainAt_Rd`, exact monotonicity-based `scIvG`, `atan2Iv`, `cellRangeIv`, all 5 leaf checkers `checkMinpair`/`checkCap`/`checkVert`/`checkTab`/`checkCollar`, streaming `checkChunk`/`checkChunkRange`/`checkBoxChunk`, and `valid_of_chunks`/`valid_of_subchunks`/`valid_of_split`; plus `scripts/gen_global_cert_modules.py` with streaming adaptive preorder splitting for skewed GB-scale chunks such as `c03024.cert` and `c02832.cert`). Remaining: run `scripts/gen_global_cert_modules.py` against the 4,096 `.cert` files on build hosts and compile the generated `FourSqExact.GlobalCert.*` + `FourSqExact.Unconditional` modules in parallel.

## The open fields of `ExactFacts` (roadmap)

| field | content | evidence now | plan in Lean |
|---|---|---|---|
| `cover` | every admissible gauge point at `R_d` is in the collar | 4,096 chunk certificates, 551,233,372 nodes, `n4global_check` VERIFIED; pair table 8,100 cells VERIFIED | soundness of the five atoms (minpair, cap, tab, vert, collar), then replay of the pair table and the chunk trees via realfp (`native_decide` and pure forms); `InCollar`, atom soundness and tree induction done (`Collar`, `GlobalAtoms`, `cover_of_tree`); `tableSound_of_cell_trees` and `tabHolds_of_zyz` done (`TableGeom`); remaining: realfp replay of the 8,100 pair-table cells and the 4,096 global chunk trees |
| `local_` | a packing at `R*` in the collar is congruent to the candidate | shell: 77,745 nodes, `n4shell_check` VERIFIED; center: `ρ_cert = 10663/500000` (exact `K` + intervals + exact `LDLᵀ`) | weighted-leaf soundness and shell replay (the `N6/Local` pattern); center bound by multipliers and a Taylor/Krawczyk-style bound (the `N6/Psatz`, `N6/Center` pattern); leaf and tree soundness, center lemmas and the reduction done (`Local`, `local_of_certificates`); `n4LocalModel`, `n4_wedge_sound`, `n4LocalReduction` done (`Rodrigues`, `LocalModel`); `center_ball_unique` done at `rhoIn = 53 / 2500 = 0.0212` (`RodriguesTaylor`, `CenterData`, `Center`, standard axioms only); `ShellCalculus`, `ShellCheck` (standard axioms only) + `ShellCert` (`native_decide` on all 77,745 nodes) prove `n4_local_unconditional`; DONE |

Former fields, now proved (standard axioms only): `Rd_lt` (`Rd_lt_Rstar`, `Numeric`), `congr`
(`isPacking4_of_frameCongruent`, `congruentToVerts_of_frameCongruent`, `Congr`), `tight` (`candidate_tight`, `Tight`), `exists_`
(`candidate_exists`, `CandPacking`), `gauge` (`euler_gauge`, `eulerGaugeF_Rd`, `Euler`).  The separation certificates in `CandPacking` turned out simpler than the
`n4_upper_exact.py` ones: in the exact candidate every pair of squares has a common edge great circle (all six pairs, not
just the two full-edge pairs), so a single pair of opposite edge normals separates each pair.

Also planned: the `(s, t)` form of uniqueness (`circumradius s t = R*` forces `(s, t) = (sOf R*, tOf R*)`) and a
`Statement.lean` with the final statements, as in `lean-n6`.

## Build

Not done on the box where this was written (heavy builds stay off it).  On a build machine (for example aegis,
or by @lean):

    cd lean-n4
    bash setup.sh build        # lake exe cache get; lake build; lake build FourSqExactAxioms

Expected: no errors, no `sorry` warnings, and the audit output of `audit/print_axioms_output.txt`.
