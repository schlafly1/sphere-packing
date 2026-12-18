# Four squares: exact optimality (N = 4), C/Python certificates

Copyright (c) 2026 Roger Schlafly. Apache-2.0.

This directory holds the computer part of the proof that the optimal circumradius of four congruent
regular spherical squares is exactly

    R* = arctan √(1 + √5) = 1.06344002357775205619…   (cos² R* = √5 − 2),

attained only by the D₂ configuration of `programs/squares/n4_exact.py` (up to isometry and relabeling).
It sharpens the earlier theorem `R_opt(4) < R* + 0.01` (`lean/FourSquares`, `lean-realfp/`), which used a
generic 59-atom cover and about 54 CPU-hours.  The Lean formalization is in `../lean-n4/`; its certificates for the shell and the pair table are
replayed there (`ShellCert`, `TableCert`), and the global chunks are replayed by generated modules.

## Status and trust (keep these separate)

| piece | what it shows | how it is checked here | Lean (`../lean-n4`) |
|---|---|---|---|
| center ball | a packing at R* within body distance ρ_cert = 10663/500000 = 0.021326 of the candidate is the candidate | `center/center_rig.py`: exact arithmetic in K = ℚ(√2, √τ), mpmath intervals at 100–120 bits, exact rational LDLᵀ (no float slack) | proved in pure Lean at the smaller radius ρ_in = 53/2500 = 0.0212 (`center_ball_unique`), standard axioms only |
| shell | no packing at R* with body distance in [0.0212, 0.15] | weighted-leaf certificate (77,745 nodes) from `local/n4shell`, re-verified by the independent `local/n4shell_check` in realfp directed-rounding intervals | proved: `ShellCalculus`, `ShellCheck` (standard axioms only) and `ShellCert` (`native_decide` on `shell_015.cert`); `n4_local_unconditional` |
| pair table | the 90 × 90 realfp pair table at R_d is sound | 8,100 cells re-verified by `n4global_check table`; certificate `table/table_90x90.cert` (288,022 nodes, 148,059 leaves) | proved: `TableCheck` (standard axioms only) and `TableCert` (`native_decide`); `n4_table_sound` |
| global | every gauge point at R_d = R* − 10⁻¹⁰ is either excluded or in the collar (body distance ≤ 0.15) | 4,096 chunk certificates (551,233,372 nodes, 2.32 GB) from `n4glob`, re-verified by the independent `n4global_check` in realfp intervals | proved modulo `native_decide`: `GlobalCheck` (standard axioms only) and the generated `FourSqExact.GlobalCert.*` modules, compiled in the spark replay |
| gauge, shrink, assembly | reduction of every packing to the pieces above | — | proved, standard axioms only (Euler-angle gauge, shrink, `R_d < R*`, congruence, tightness); see `lean-n4/README.md` |
| candidate | the D₂ configuration is a packing at R* | exact ℚ(√2, √τ) check, `programs/squares/n4_upper_exact.py` | proved, standard axioms only (`candidate_exists`, `n4_exists`) |

The exact theorem is `FourSqExact.n4_exact_unconditional` in `lean-n4` (existence, global optimality, and
uniqueness up to congruence, which includes local optimality).  It is proved modulo `native_decide`: in the
Lean 4.36.0 replay on spark (Dec 17–18, 2026, PST; 3 h 53 min 19 s, peak RSS 3.06 GiB), `#print axioms` reports
exactly 718 axioms, the 3 standard axioms plus 715 `native_decide` certificate checks, and nothing else.
The 113 audited theorems of the reductions and checker soundness use only the standard axioms.  The C/Python
interval checks in this directory are independent of Lean but are not Lean proofs.  Details are in
`../lean-n4/README.md`.

## How the pieces fit

* **Gauge.**  Normalize a packing so that (0, 1) is a closest pair of centers, square 0 at the north pole and
  square 1 in the xz half-plane; the nine gauge coordinates are `(θ₁, ψ₀, ψ₁, θ₂, φ₂, ψ₂, θ₃, φ₃, ψ₃)`
  (`center/gauge.py`, `FourSquares.Gauge`).  The candidate has one gauge image (`cand_images.txt`).
* **Shrink.**  A packing at R ≥ R* gives, with the same centers and frames, packings at R* and at R_d.
* **Global (R_d = 0x1.103d9afa182bcp+0 = 1.0634400234777521).**  The gauge domain is cut into 4,096 chunks (depth-12
  split).  Each box is closed by one of five atoms: minpair (contradicts the closest pair), cap (inscribed caps
  overlap), tab (realfp pair table proves an overlap), vert (a boundary point of one square strictly inside
  another), or collar (the whole box lies within body distance 0.15 of the exact candidate, using the exact
  interval candidate frames in `n4_cand.txt`).  Testing at R_d < R* keeps every atom strict.
* **Shell (0.0212 ≤ |w|₂ ≤ 0.15, at R*).**  Body coordinates w = rotation vectors of squares 1–3 relative to the
  candidate (square 0 frozen).  Leaves: O (outside the ball), C (inside the center ball, ρ_in = 0.0212 ≤ ρ_cert),
  W (weighted leaf: Σ λ_m h_m < 0 on the box for wedge-valid contacts).  An untrusted LP picks the weights; every
  leaf is re-verified in realfp intervals.
* **Center (|w|₂ ≤ ρ_cert = 0.021326, at R*).**  24 contacts (8 on the two full-edge pairs, at edge points t = 3/10,
  7/10), exact Jacobian of rank 8, exact positive multipliers λ (min 0.03386) with Jᵀλ = 0, and a second-order
  bound proved with exact rational LDLᵀ; the wedge margin (≥ 0.158) rules out vertex–vertex escapes.

## Files

| file | role |
|---|---|
| `setup.sh` | clones realfp at 10a6f77 (realfp main, the commit `n6/scripts` and `lean-n6` use for the C kernels) and copies its `c/` kernels into `rf/c`; checks them against `checksums/rf_kernels.sha256` |
| `build.sh`, `rf/build_rf.sh` | build `rf/librf.a` (portable directed-rounding backend + CORE-MATH) and `n4glob`, `n4global_check`, `local/n4shell`, `local/n4shell_check` |
| `run.sh` | full global run (4,096 chunks) and all checks |
| `rfiv.h` | interval layer over realfp's `iv64_dir_*` kernels |
| `n4glob_common.h`, `n4glob.c` | global producer (modes `table`, `run`, `probe`, `local`) |
| `n4global_check.c` | independent global checker (modes `table`, `chunks`, `local`) |
| `tab_rf_d.tab` | realfp pair table at R_d (90 × 90 cells, 1° grid in the two spins mod 90°); regenerate with `./n4glob table 1.0634400234777521 1 OUT` |
| `n4_cand.txt` | outward-rounded binary64 enclosures of the exact candidate frames, R*, R_d and the 24 contacts (from `center/cand_frames.py`) |
| `cand_images.txt` | float gauge image of the candidate (from `center/gauge.py`; used only for the collar's quarter-turn choice and a prefilter) |
| `local/n4shell.c`, `local/n4shell_check.c` | shell producer and independent checker |
| `local/make_shell.sh`, `local/check_local.sh` | regenerate (about 9 s on 6 threads) and check `local/shell_015.cert` |
| `center/cand.py`, `center/gauge.py` | float candidate and gauge map |
| `center/center_iv.py` | exact contacts, Jacobian, multipliers, interval tensors |
| `center/center_rig.py`, `center/center_rig.json` | rigorous center bound and its output (ρ_cert) |
| `center/cand_frames.py` | writes `n4_cand.txt` from exact K arithmetic |
| `checksums/` | `SHA256SUMS` (committed files and the expected shell certificate), `rf_kernels.sha256` |
| `results/spark_run_summary.txt` | the verified full run on spark |

Not committed: the 2.2 GB of chunk certificates (`certs/`), `local/shell_015.cert` (5.9 MB, regenerated
deterministically in seconds; sha256 `0eb03d7d168e044fac97a3680878fccc55f400b5b00d6b6f24d55abaeaf8287f`), binaries, and the
exploration scripts of the feasibility study (multistart, calibration and Knuth tree-size estimates).

## Reproduce

Requirements: gcc with OpenMP (x86_64 or aarch64; no AVX-512 needed), git, Python 3 with numpy, scipy and mpmath.

    cd n4-exact
    sh setup.sh                      # realfp 10a6f77 kernels into rf/c (sha256-checked)
    sh build.sh
    # center (about 20 s; rewrites center/center_rig.json, n4_cand.txt and cand_images.txt byte for byte)
    (cd center && python3 gauge.py && python3 center_iv.py && python3 cand_frames.py && python3 center_rig.py)
    # shell (about 9 s on 6 threads) and its check
    sh local/make_shell.sh && sh local/check_local.sh
    # pair table check (about 2 min on 8 threads)
    ./n4global_check table 1.0634400234777521 tab_rf_d.tab
    # full global run + all checks (about 3 h on 16 aarch64 threads; 2.2 GB of certificates)
    THREADS=16 sh run.sh

`git status` should show no changes after the center step.  A subrange of chunks: `K0=0 K1=64 sh run.sh`.

## Verified results

Full run on spark (spark-2251, aarch64, 16 threads), Dec 16–17, 2026 (PST); details in
`results/spark_run_summary.txt`:

* global: **551,233,372 nodes, 275,618,734 leaves, 0 open, 0 failed** (4,096 chunks); producer 3 h 5 min
  (9:41 PM to 12:46 AM PST), `n4global_check` 10 min 2 s.  Chunks 2832 and 3024 were the heavy tail: the other
  4,094 chunks finished within 30 minutes.
* pair table: **8,100 cells, 0 failed** (19.8 s).
* pair table regeneration (Dec 17, 2026, PST): `./n4glob table 1.0634400234777521 1 OUT` reproduced `tab_rf_d.tab` byte for byte (TABLE_REGEN_IDENTICAL, 1,534 s).
* shell: **77,745 nodes, 0 open, 0 failed** (O 492, C 736, W 37,645); `shell_015.cert` sha256 `0eb03d7d…f287f`.
* center: **ρ_cert = 10663/500000 = 0.021326** ≥ ρ_in = 0.0212.

Re-checked on the box from this directory (Dec 17, 2026): `setup.sh` fetched realfp 10a6f77 and all kernel
checksums matched; the center scripts reproduced `center_rig.json`, `n4_cand.txt` and `cand_images.txt` byte for
byte; `local/make_shell.sh` reproduced `shell_015.cert` with the sha256 above and `n4shell_check` returned
VERIFIED; `n4global_check table` returned VERIFIED (0 failed).
