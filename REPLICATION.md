# Replicating the four-squares and six-triangles results

Draft, December 15, 2026, on branch `wip-replication`. Copyright (c) 2026 Roger Schlafly. Apache-2.0 (see `LICENSE`).

This guide tells an outside reader how to rebuild and check two results:

* **Four squares** on \(S^2\): \(R_{\mathrm{opt}}(4) < R_T = 4834344090189339/2^{52} \le R_0 + 1/100\),
  Lean theorems `FourSqRealfp.circumradius_lt_RT` and `FourSqRealfp.circumradius_lt_R0_add'` in `lean-realfp/`.
* **Six triangles** on \(S^2\): \(\theta^*_6 \approx 96.0002279457552^\circ\), attained only by the \(D_3\) antiprism,
  Lean theorems `N6.n6_main`, `N6.n6_nonempty_iff` and `N6.n6_angle` in `lean-n6/`.

Three kinds of statement are kept separate throughout:

| kind | meaning |
|---|---|
| **Lean, standard axioms** | checked by the Lean kernel; axioms only `propext`, `Classical.choice`, `Quot.sound` |
| **Lean modulo `native_decide`** | checked by the kernel, but some Boolean checks are evaluated by compiled code, so the result also trusts the Lean compiler, the C compiler, compiled C code, and the hardware |
| **Paper or numerical** | a paper lemma that Lean takes as a hypothesis, or a computation that Lean does not check |

Neither result is "Lean, standard axioms" as a whole. Both are Lean theorems modulo `native_decide`,
and the four-squares bound is also conditional on a paper lemma.

## Status of this guide

* The four-squares sources are on `main`. The six-triangles sources are on the branches
  `wip-lean-n6` and `wip-n6-writeup`, which are not merged into `main` yet. This branch,
  `wip-replication`, merges both (merge commits 546d06e for `wip-n6-writeup` at ef8a3e0, and
  7534d60 for `wip-lean-n6` at 7059758), so every file named here is on this branch.
* The checker choice for the N=6 certificates (Section 3.6) is still being built by the Lean side.
  Everything in that section that is marked **TODO (pending lean)** is not settled.
* Items marked **TODO** elsewhere are gaps found in the audit, with the proposed fix.

## 1. Prerequisites

| item | four squares | six triangles |
|---|---|---|
| operating system | Linux x86-64, or WSL on Windows | Linux x86-64 (the producer builds use `-mfma`); byte identity of the regenerated campaign has been tested only on x86-64 with gcc 14.2.0 |
| C toolchain | gcc (or cc/clang), `make` | gcc with libquadmath |
| git, curl | yes | yes |
| Python 3 | yes (standard library only) | Python 3 with numpy and mpmath (regenerating the campaign) |
| elan / Lean | `leanprover/lean4:v4.36.0` (`lean-realfp/lean-toolchain`) | `leanprover/lean4:v4.36.0` (`lean-n6/lean-toolchain`) |
| Mathlib | v4.36.0 (`fc4f59e`), through realfp | v4.36.0 (`fc4f59e`), through realfp |
| realfp | commit `7920c89`, fetched by `lean-realfp/setup.sh` | commit `d098711` (realfp `main`), fetched by Lake |
| memory | the campaign build peaked at 5.7 GB | 16 GB |
| disk | a few GB | about 25 GB, plus Mathlib |

Install elan from https://github.com/leanprover/elan. You do not need `pip install realfp`: both Lean
projects fetch realfp from GitHub themselves (setup.sh, or Lake).

The main Lean project `lean/` uses Lean v4.35.0-rc2 and is not needed for either check, except that
`lean-realfp/` compiles the `lean/FourSquares` and `lean/SphereTriangles` sources again with Lean 4.36.

Get the sources:

```sh
git clone https://github.com/schlafly1/sphere-packing && cd sphere-packing
git checkout wip-replication      # until this branch is merged; afterwards use main
```

## 2. Four squares

### 2.1 What is proved

* **Lean, standard axioms** (`lean/FourSquares/`, and `lean-realfp/FourSqRealfp/Numeric.lean`):
  the link from an admissible configuration in the gauge to realfp's 59 overlap atoms
  (`FourSquares.not_admissible_of_atomCover`), the reduction
  `FourSquares.circumradius_lt_RT_realfp`, the two box facts `two_rT_ge` and `arccos_le`, and
  `RT_le_R0_add`. The numerical facts use realfp's `interval` tactic (`decide +kernel`).
* **Lean modulo `native_decide`**: `AtomCover`, the statement that every point of the gauge box
  satisfies one of the 59 atoms. It comes from realfp's campaign (4096 chunks, one pass,
  46.8 million nodes, 23.2 million leaves), checked by 11 `native_decide` evaluations in the generated
  group files `G000` to `G010`. So `FourSqRealfp.atomCover`, `circumradius_lt_RT` and
  `circumradius_lt_R0_add'` depend on 11 `native_decide` axioms.
* **Paper**: `FourSquares.GaugeLemma` (rotation, reflection, relabeling, closest pair; inscribed cap;
  Tammes' theorem for four points). It is an explicit hypothesis of the final theorems. The bound is a
  theorem only modulo this lemma.
* **Numerical or conjectured**: exact maximality \(R_{\mathrm{opt}}(4) = R_0\) is a conjecture. The older
  Python certificate route (`programs/squares_cert/`, 7.5 GB of certificates, not in the repository) is not
  needed for the Lean check.

### 2.2 Files

| path | present? |
|---|---|
| `lean-realfp/` sources, `setup.sh`, `gen_pilot.sh`, README | yes, on `main` |
| `lean/FourSquares/` reduction | yes, on `main` |
| realfp `7920c89` | yes, reachable from realfp `main` |
| realfp campaign tool and scripts (`grid/build.sh`, `grid/pilot/foursq/run_widest.sh`, `grid/campaign_chain_check.py`, `grid/campaign_lean.py`) | yes, in realfp at `7920c89` |
| the campaign data `w2` itself | **no**: not stored in either repository. Regenerate it (step 2). |
| checksums of the original `w2` chunk files | **no** (only the problem file sha256 `8b89b33b…b446`, checked by `run_widest.sh`) |
| recorded `#print axioms` output | **no** committed file; `FourSqRealfp/Axioms.lean` prints it |
| step-by-step instructions | only the three-line "Building" block in `lean-realfp/README.md`, which assumes you already have the campaign directory |

### 2.3 Steps

1. **realfp.** From the repository root:
   ```sh
   cd lean-realfp
   ./setup.sh                     # clones realfp into .lake/realfp and checks out 7920c89
   lake exe cache get             # Mathlib v4.36.0 oleans
   ```
   `setup.sh` takes `REALFP_PACKAGES=DIR` to reuse an existing Lake `packages` directory at the same revisions.

2. **Campaign data.** Build realfp's grid tool and rerun the widest-rule campaign `w2`:
   ```sh
   cd .lake/realfp
   bash grid/build.sh                                   # builds grid/build/realfp-grid (about 15 s, CPU only without nvcc)
   bash grid/pilot/foursq/run_widest.sh /ABSOLUTE/PATH/w2 30
   cd ../..
   ```
   Use `bash`, not `sh`: `grid/build.sh` has a bash shebang. The second argument is the number of
   parallel jobs. The original run took 1 h 49 min on 32 threads with 30 jobs. On 8 cores, expect longer.
   A quick test of the scripts: `bash grid/pilot/foursq/run_widest.sh DIR 4 --shard 0/1024` runs 4 of the
   4096 chunks (about 83 s here) and stops with the other 4092 missing. The Lean steps need a complete campaign.

   The campaign does not have to be bit-identical to the original: Lean checks whatever campaign is
   generated, and a wrong or incomplete campaign makes the build fail. It cannot prove anything false.

3. **Generate the Lean campaign theorem.**
   ```sh
   ./gen_pilot.sh /ABSOLUTE/PATH/w2      # runs campaign_chain_check.py (must report "ok": true),
                                         # then writes FourSqRealfp/Pilot4c/ (about 59 MB, gitignored)
   ```

4. **Build and check.**
   ```sh
   lake build FourSqRealfp.Axioms
   ```
   The original campaign build took 1 min 46 s wall with a peak of 5.7 GB.

5. **Axioms.** `FourSqRealfp/Axioms.lean` prints the axioms of seven declarations. Expected:
   * `two_rT_ge`, `arccos_le`, `RT_le_R0_add`: `propext`, `Classical.choice`, `Quot.sound` only.
   * `atomCover`, `FourSqRealfp.circumradius_lt_RT`, `circumradius_lt_R0_add`,
     `circumradius_lt_R0_add'`: the three standard axioms plus the 11 axioms
     `FourSqRealfp.Pilot4c.G000.ok._native.native_decide.ax_1_…` to `G010.ok.…`.
   * No `sorryAx`.
   * The final theorems still take `hgauge : FourSquares.GaugeLemma` as a hypothesis; axioms do not show hypotheses.

   **TODO:** add the recorded output as `lean-realfp/axioms_output.txt` so readers can compare.

### 2.4 Trust base for four squares

Lean kernel, `propext`, `Classical.choice`, `Quot.sound`, the paper `GaugeLemma`, and for the 11
`native_decide` checks: the Lean compiler, the C compiler, realfp's compiled interval kernels, the C grid
checker, libm, and IEEE 754 hardware. The campaign search tool itself is not trusted.

## 3. Six triangles (N=6)

### 3.1 What is proved

* **Lean modulo `native_decide`**: `N6.n6_main`, `N6.n6_nonempty_iff` and `N6.n6_angle`
  (`lean-n6/N6/Statement.lean`). The sources contain no `sorry`. Each of the three theorems depends on
  826 axioms: the three standard axioms and 823 `native_decide` axioms (654 under `RealFPGridN6NDGen`,
  67 under `RealFPGridN6FineGen`, 51 under `RealFPGridN6TabGen`, 51 under `N6`).
* **Lean, standard axioms**: the parts of the development that do not use certificates, for example the
  gauge normalization `Global.normal` and `Global.plain_not_holds`. `n6/README.md` and
  `lean-n6/N6Axioms.lean` list them.
* **Numerical**: the extra digits of \(\theta^*\) and the degree-12 polynomial come from an arbitrary-precision
  computation outside Lean. Lean pins \(\theta^*\) to about ten digits.

There is no paper hypothesis: unlike four squares, the N=6 theorem is unconditional apart from `native_decide`.

### 3.2 Files

| path | present? |
|---|---|
| `lean-n6/` Lean project (statement, proofs, certificate replay, `N6Axioms.lean`) | yes, on `wip-lean-n6`, `wip-n6-writeup` and this branch; **not on `main`** |
| `n6/` manuscript, replication README, checksums, scripts | yes, on `wip-n6-writeup` and this branch; **not on `main`** |
| local certificate `local25w.hex` (78,304,248 B, sha256 `1bd88fa2…e88c`) | yes, compressed as `n6/local/data/local25w.hex.xz` (18.6 MB) |
| arb local tree (2,052 files) | yes, `n6/local/data/local25_arb_tree.tar.xz.part00..02` |
| table inputs (pair table, refinement, job files) | yes, `n6/global/data/` (xz) |
| global campaign data (2,909,688,890 B, 57,778 files) | not stored; `n6/scripts/regenerate_campaign.sh` rebuilds it byte for byte (about 22 CPU hours) |
| generated realfp campaign modules (`RealFPGridN6TabGen`, `RealFPGridN6FineGen`, `RealFPGridN6NDGen`) | not stored (gitignored in realfp); generated from the campaign data |
| axiom output | yes, `n6/audit/print_axioms_output.txt` from `n6/audit/Axioms3.lean` |

Checks run for this audit (December 15, 2026): `unpack_local_cert.sh` restored the certificate with the
expected sha256; `unpack_arb_tree.sh` restored all 2,052 files; `regenerate_campaign.sh WORK --stage tables`
cloned realfp, built the producers, and reported the problem and tables stages OK with 0 mismatches.

### 3.3 Steps (current path: C checkers)

The detailed version is [`n6/README.md`](n6/README.md), section "Replicating the Lean proof". Summary:

1. **Toolchain and dependencies.**
   ```sh
   cd lean-n6
   lake exe cache get          # Mathlib v4.36.0 oleans
   ```
   Lake checks out realfp `d098711` under `.lake/packages/realfp_mathlib`.
   (`n6/README.md` still says to check out `wip-n6-writeup` and pins realfp `c437938`. That commit has
   the same tree as `d098711`, which is on realfp `main`. **TODO:** update those lines.)

2. **Campaign data.**
   ```sh
   sh ../n6/scripts/regenerate_campaign.sh DATA_DIR -j 8     # about 22 CPU hours; checks every sha256
   ```
   Use an absolute `DATA_DIR`. `--sample 6` gives a 20-minute trial, and `--shards A:B` splits the bulk
   stage across machines. The optional release `n6-data-v1` that `fetch_assets.sh` would download does
   not exist; regeneration makes it unnecessary.

3. **Generate realfp's campaign modules**, from the realfp checkout:
   ```sh
   cd .lake/packages/realfp_mathlib
   python3 grid/n6/gen_tabcert.py  DATA_DIR/tables/tab_d2.table       DATA_DIR/tables/tabjobs  RealFPMathlib
   python3 grid/n6/gen_finecert.py DATA_DIR/tables/tab_fine_v2.refine DATA_DIR/tables/finejobs RealFPMathlib
   python3 grid/n6/gen_ndfull.py --bulk DATA_DIR/bulk
   cd ../../..
   ```
   See realfp's [`docs/n6-rebuild.md`](https://github.com/schlafly1/realfp/blob/main/docs/n6-rebuild.md)
   for inputs, sha256 values, and memory. That document still says the public location of the campaign data
   and of the 78 MB certificate "is still to be announced". It is out of date: both are covered by `n6/`.

4. **Local certificate.**
   ```sh
   sh ../n6/scripts/unpack_local_cert.sh                                   # writes n6/local/data/local25w.hex
   LOCAL25W_SRC=../n6/local/data/local25w.hex sh scripts/fetch_local25w.sh  # copies it to lean-n6/certs/local25w.hex
   ```
   `LOCAL25W_SRC` is required. Without it, `fetch_local25w.sh` looks for the box path
   `/workspace/n6proto/wleaf/final/local25w.hex`, which an outside user does not have.

5. **Build.**
   ```sh
   LEAN_NUM_THREADS=2 lake build N6
   lake build N6Axioms
   ```
   Approximate times from `n6/README.md`: the campaign library about 69 min at 2 threads (3.9 GB peak per
   process), table and refinement certificates about 10 min, `N6.Local.Cert` (the `cert_ok` replay of the
   78 MB certificate) about 29 min, other modules a few minutes.
   `lean-n6/scripts/lbuild.sh` and `lbuildr.sh` are memory-watchdog wrappers that `cd` into box
   directories (`/var/tmp/n6lean`, `/var/tmp/n6merge-fresh/RealFPMathlib`). Plain `lake build` is enough.

6. **Axioms.**
   ```sh
   lake env lean ../n6/audit/Axioms3.lean
   ```
   Expected: 826 axioms for each of `N6.n6_main`, `N6.n6_nonempty_iff` and `N6.n6_angle`, made up of
   `propext`, `Classical.choice`, `Quot.sound` and 823 `…_native.native_decide.ax_…` axioms, with no
   `sorryAx`. Compare with [`n6/audit/print_axioms_output.txt`](n6/audit/print_axioms_output.txt).

### 3.4 Optional: regenerating the certificates

Not needed to check the proof. `n6/scripts/regenerate_local_cert.sh WORK_DIR -j 4` rebuilds the local
certificate (about 2 h with 5 workers). The result differs bit for bit from the committed one, but it must be
accepted by the checker. The exact file Lean checks is the committed one. See `n6/README.md`.

### 3.5 Trust base for six triangles, current path

* **Kernel-checked:** the geometry, gauge reduction, atom semantics, checker soundness theorems, Krawczyk
  soundness, the center argument, shrinking, and the assembly.
* **`native_decide` (823 checks):** also trusts the Lean compiler, the C compiler, realfp's compiled
  interval kernels (directed rounding, CORE-MATH), the C tape walkers `grid_x.c` and `grid_w.c`
  (reached through `implemented_by`), libm, and IEEE 754 hardware.
* **Not trusted:** producers, generators, arb runs and Python verifiers.

### 3.6 Choosing the certificate checker: fast C checker or slow pure-Lean checker

**Status: in progress on the Lean side. TODO (pending lean) wherever marked.**

Today the proof uses the C checkers. In `lean-n6/N6/Local/Cert.lean`,
`cert_ok : checkGridWT DL 0 hexL … = true` is proved by `native_decide`, and `checkGridWT` runs the C
checker `rfg_check_w`. The 772 campaign checks likewise run the C checker `rfg_check_x`. realfp's
pure-Lean *backend* (`IV64_BACKEND=pure`) replaces only the interval kernels, not these grid checkers
(realfp `docs/PURE_LEAN.md` on branch `wip-purecheck-docs`).

What exists now, on realfp branch `wip-purecheck` (tip 6097afd, December 15, 2026, not merged into realfp `main`):

* A pure-Lean checker for the wleaf (W) certificate format, `checkGridWPureF`
  (`RealFPMathlib/RealFPGridX/WPureProof.lean`), which evaluates the prebuilt tapes in Lean with no C checker.
* A proved tape validator. `proveWPure_valid` (`RealFPMathlib/RealFPGridXSound/WPureValid.lean`) is
  sorry-free and uses only the standard axioms. Its two Boolean hypotheses (tape validation and the
  certificate check) are discharged by `native_decide`. The trusted base of that check is then the Lean
  kernel, the compiler, `native_decide` and the `Float` interval kernels, but not `grid_w.c`.
* Speed, measured by lean on subtrees: the pure checker is about 23 times slower than C in a C-kernel build,
  and about 150 to 240 times slower in the pure backend. Extrapolated to the full 78 MB certificate, that is
  about 11 h (C build) or 3 to 5 days (pure backend), against about 29 min for C.
* Scope: this covers the **local wleaf certificate** only. For the **campaign** (X format) tapes, the
  validator has been tested on test problems but is "not wired into a theorem". **TODO (pending lean):**
  say whether the campaign checks get a pure option too.

Planned documentation, to be completed when lean finishes:

| | fast C checker (current default) | slow pure-Lean checker |
|---|---|---|
| what runs under `native_decide` | C `rfg_check_w` (and `rfg_check_x` for the campaign) | Lean `checkGridWPureF` plus the tape validator |
| C code for the certificate walk in the trust base | yes | no (for the checks it covers) |
| how to select it | **TODO (pending lean)**: option, environment variable or target name | **TODO (pending lean)** |
| realfp commit that lean-n6 pins for it | `d098711` today | **TODO (pending lean)**: needs the pure-checker modules, which are not on realfp `main` |
| files needed | as in Section 3.3 | **TODO (pending lean)**: whether extra witness files are needed |
| time | `cert_ok` about 29 min | **TODO (pending lean)**: measured full-certificate time |
| expected axiom printout | 826 axioms, 823 `native_decide` | **TODO (pending lean)**: the count changes if the validator adds checks |

Until then, use the C path in Section 3.3.

## 4. Known stale items

| item | where | owner |
|---|---|---|
| certificate location "to come from math" | `lean-n6/README.md` | lean |
| "Proofs are pending (phase 2+)" header | `lean-n6/N6/Statement.lean` | lean |
| default source `/workspace/n6proto/wleaf/final/local25w.hex` | `lean-n6/scripts/fetch_local25w.sh` | lean |
| hard-coded `/var/tmp/n6lean` and `/var/tmp/n6merge-fresh` | `lean-n6/scripts/lbuild.sh`, `lbuildr.sh` | lean |
| `wip-n6-writeup`, realfp `c437938` on `wip-wleaf` | `n6/README.md` | math |
| realfp pin "3507a00" in the Pins section | `lean-n6/README.md` on `wip-n6-writeup` only; fixed on `wip-lean-n6` at 7059758 | math / lean |
| campaign data "still to be announced" | realfp `docs/n6-rebuild.md` | lean |
| N=6 triangles row says "Numerical only … Global optimality is open"; open questions list "a finished global search for six triangles" | `README.md` on `main` | math, after Roger decides |
| realfp commit `c437938` "not yet merged" | `n6/manuscript/n6-triangles.tex`, Remark 3 | math, needs Roger's OK to edit the manuscript |
