# Replicating the four-squares and six-triangles results

Draft, December 15, 2026. Copyright (c) 2026 Roger Schlafly. Apache-2.0 (see `LICENSE`).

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

* Both results' sources are on `main`: `lean-realfp/` for four squares, and `lean-n6/` and `n6/` for six
  triangles (developed on the branches `wip-lean-n6` and `wip-n6-writeup`, merged through `wip-replication`).
* The checker choice for N=6 (Section 3.6): `lean-n6/N6Pure/` on `main` has the pure-Lean
  checker targets for the local certificate (`N6PureC`, `N6PureLean`, merged at 764a55e) and for the full main
  theorems (`N6PureMainC`, `N6PureMainLean`, merged at 7d8d02d). Both full-tree runs of the pure checker on the
  local certificate (choices (3) and (2)) completed successfully on spark2 in December 2026. Full pure global
  builds: not run.
* Full `N6`/`N6Axioms` build from a fresh clone under Lean 4.37.1 on aegis (started January 1, 2027): result not yet reported; it will be added here.
* This guide is on `main` (the `wip-replication2` changes were merged into `main` at 6fe8eec).

## 1. Prerequisites

| item | four squares | six triangles |
|---|---|---|
| operating system | Linux x86-64, or WSL on Windows | Linux x86-64 (the producer builds use `-mfma`); byte identity of the regenerated campaign has been tested only on x86-64 with gcc 14.2.0 |
| C toolchain | gcc (or cc/clang), `make` | gcc with libquadmath |
| git, curl | yes | yes |
| Python 3 | yes (standard library only) | Python 3 with numpy and mpmath (regenerating the campaign) |
| elan / Lean | `leanprover/lean4:v4.36.0` (`lean-realfp/lean-toolchain`) | `leanprover/lean4:v4.37.1` (`lean-n6/lean-toolchain`) |
| Mathlib | v4.36.0 (`fc4f59e`), through realfp | v4.37.1 (`58f6e1a`), through realfp |
| realfp | commit `7920c89`, fetched by `lean-realfp/setup.sh` | commit `1b64833` (reachable from realfp `main`; realfp PR #7 merged as `9aeae34`), fetched by Lake |
| memory | the campaign build peaked at 5.7 GB | 16 GB |
| disk | a few GB | about 25 GB, plus Mathlib |

Install elan from https://github.com/leanprover/elan. You do not need `pip install realfp`: both Lean
projects fetch realfp from GitHub themselves (setup.sh, or Lake).

The main Lean project `lean/` uses Lean v4.35.0-rc2 and is not needed for either check, except that
`lean-realfp/` compiles the `lean/FourSquares` and `lean/SphereTriangles` sources again with Lean 4.36.

Get the sources:

```sh
git clone https://github.com/schlafly1/sphere-packing && cd sphere-packing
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
| realfp campaign tool and scripts (`grid/build.sh`, `grid/campaign_chain_check.py`, `grid/campaign_lean.py`) | yes, in realfp at `7920c89` |
| `lean-realfp/foursq/run_widest.sh` (formerly realfp `grid/pilot/foursq/run_widest.sh`) | yes, in this repository |
| the campaign data `w2` itself | **no**: not stored in either repository. Regenerate it (step 2). |
| checksums of the original `w2` chunk files | **no** (only the problem file sha256 `8b89b33b…b446`, checked by `run_widest.sh`) |
| recorded `#print axioms` output | yes, `lean-realfp/audit/print_axioms_output.txt` (December 16, 2026; see step 5) |
| step-by-step instructions | only the three-line "Building" block in `lean-realfp/README.md`, which assumes you already have the campaign directory |

### 2.3 Steps

1. **realfp.** From the repository root:
   ```sh
   cd lean-realfp
   bash setup.sh                  # clones realfp into .lake/realfp and checks out 7920c89
   lake exe cache get             # Mathlib v4.36.0 oleans
   ```
   If `lake exe cache get` reports `Transfer failed` for some files, it retries them itself; if it still
   fails, run it again. In the December 16, 2026 test, 5 of 9117 downloads failed and the automatic retry
   succeeded.
   `setup.sh` takes `REALFP_PACKAGES=DIR` to reuse an existing Lake `packages` directory at the same revisions.

2. **Campaign data.** Build realfp's grid tool and rerun the widest-rule campaign `w2`:
   ```sh
   cd .lake/realfp
   bash grid/build.sh                                   # builds grid/build/realfp-grid (about 15 s, CPU only without nvcc)
   bash ../../foursq/run_widest.sh /ABSOLUTE/PATH/w2 30
   grid/build/realfp-grid campaign manifest /ABSOLUTE/PATH/w2   # writes MANIFEST.sha256 and manifest.tsv
   cd ../..
   ```
   After the campaign finishes, run `grid/build/realfp-grid campaign manifest DIR`. `run_widest.sh` does not
   write `MANIFEST.sha256`, and `gen_pilot.sh` (step 3) fails without it: `campaign_lean.py` stops with
   `FileNotFoundError: ... w2/MANIFEST.sha256`, even though `campaign_chain_check.py` has already reported
   `"ok": true`. The manifest step takes under a second.

   Use `bash`, not `sh`: `grid/build.sh` has a bash shebang. The second argument is the number of
   parallel jobs. The original run took 1 h 49 min on 32 threads with 30 jobs. On 8 cores, expect longer.
   A quick test of the scripts: `bash ../../foursq/run_widest.sh DIR 4 --shard 0/1024` runs 4 of the
   4096 chunks (about 83 s here) and stops with the other 4092 missing. The Lean steps need a complete campaign.

   The campaign does not have to be bit-identical to the original: Lean checks whatever campaign is
   generated, and a wrong or incomplete campaign makes the build fail. It cannot prove anything false.

3. **Generate the Lean campaign theorem.**
   ```sh
   bash gen_pilot.sh /ABSOLUTE/PATH/w2   # runs campaign_chain_check.py (must report "ok": true),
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

   The recorded output is [`lean-realfp/audit/print_axioms_output.txt`](lean-realfp/audit/print_axioms_output.txt),
   from a fresh-clone test on aegis (WSL Ubuntu 24.04, December 16, 2026) of `main` at b5ef926 with realfp
   7920c89 and Lean 4.36.0. It matches the list above: the three standard axioms for `two_rT_ge`,
   `arccos_le` and `RT_le_R0_add`; those plus the 11 `Pilot4c.G000`-`G010` `native_decide` axioms for
   `atomCover`, `circumradius_lt_RT`, `circumradius_lt_R0_add` and `circumradius_lt_R0_add'`; no `sorryAx`.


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
| `lean-n6/` Lean project (statement, proofs, certificate replay, `N6Axioms.lean`) | yes, on `main` |
| `n6/` manuscript, replication README, checksums, scripts | yes, on `main` |
| local certificate `local25w.hex` (78,304,248 B, sha256 `1bd88fa2…e88c`) | yes, compressed as `n6/local/data/local25w.hex.xz` (18.6 MB) |
| arb local tree (2,052 files) | yes, `n6/local/data/local25_arb_tree.tar.xz.part00..02` |
| table inputs (pair table, refinement, job files) | yes, `n6/global/data/` (xz) |
| global campaign data (2,909,688,890 B, 57,778 files) | not stored; `n6/scripts/regenerate_campaign.sh` rebuilds it byte for byte (about 22 CPU hours) |
| generated campaign modules (`RealFPGridN6TabGen`, `RealFPGridN6FineGen`, `RealFPGridN6NDGen`) | not stored (gitignored in `lean-n6/`); generated from the campaign data by `n6/realfp/` |
| axiom output | yes, `n6/audit/print_axioms_output.txt` from `n6/audit/Axioms3.lean` |

Checks run for this audit (December 15, 2026): `unpack_local_cert.sh` restored the certificate with the
expected sha256; `unpack_arb_tree.sh` restored all 2,052 files; `regenerate_campaign.sh WORK --stage tables`
cloned realfp, built the producers, and reported the problem and tables stages OK with 0 mismatches.

### 3.3 Steps (current path: C checkers)

The detailed version is [`n6/README.md`](n6/README.md), section "Replicating the Lean proof". Summary:

1. **Toolchain and dependencies.**
   ```sh
   cd lean-n6
   lake exe cache get          # Mathlib v4.37.1 oleans
   ```
   Lake checks out realfp `1b64833` (reachable from realfp `main` since PR #7 was merged as `9aeae34`) under `.lake/packages/realfp_mathlib`.

2. **Campaign data.**
   ```sh
   sh ../n6/scripts/regenerate_campaign.sh DATA_DIR -j 8     # about 22 CPU hours; checks every sha256
   ```
   The producers deliberately use realfp `10a6f77` to reproduce the recorded campaign data, while `lean-n6`
   pins `1b64833`. Use an absolute `DATA_DIR`. `--sample 6` gives a 20-minute trial, and `--shards A:B` splits the bulk
   stage across machines. The optional release `n6-data-v1` that `fetch_assets.sh` would download does
   not exist; regeneration makes it unnecessary.

3. **Generate the campaign modules** into `lean-n6/`, from `lean-n6/` (the generators, formerly realfp's
   `grid/n6/`, are in this repository, `n6/realfp/`; the last argument `.` is the output directory):
   ```sh
   python3 ../n6/realfp/gen_tabcert.py  DATA_DIR/tables/tab_d2.table       DATA_DIR/tables/tabjobs  .
   python3 ../n6/realfp/gen_finecert.py DATA_DIR/tables/tab_fine_v2.refine DATA_DIR/tables/finejobs .
   python3 ../n6/realfp/gen_ndfull.py --bulk DATA_DIR/bulk
   ```
   Inputs, sha256 values and memory are listed in [`n6/README.md`](n6/README.md) and [`n6/realfp/README.md`](n6/realfp/README.md).
   Each generator stops on any sha256 mismatch.

4. **Local certificate.**
   ```sh
   sh scripts/fetch_local25w.sh   # decompresses ../n6/local/data/local25w.hex.xz to certs/local25w.hex, checks sha256
   ```
   `LOCAL25W_SRC` is optional and overrides the source file (Section 3.6).

5. **Build.**
   ```sh
   LEAN_NUM_THREADS=2 lake build N6
   lake build N6Axioms
   ```
   Approximate times from `n6/README.md`: the campaign library about 69 min at 2 threads (3.9 GB peak per
   process), table and refinement certificates about 10 min, `N6.Local.Cert` (the `cert_ok` replay of the
   78 MB certificate) about 29 min, other modules a few minutes.
   `lean-n6/scripts/lbuild.sh` and `lbuildr.sh` are optional memory-watchdog wrappers that run in `lean-n6/`.
   Plain `lake build` is enough.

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

Status on January 1, 2027: lean has added the Lean side of the pure path (`lean-n6/N6/Local/PureValid.lean`,
from `wip-lean-n6` at 351c7d2), and the code that evaluates the pure-Lean checker on the full local certificate is
committed on `main` in `lean-n6/N6Pure/` (merged at 764a55e, from `wip-lean-n6` at 84e672a). Since 7d8d02d,
`lean-n6/N6Pure/` also has targets for the full main theorems with both the global campaign and the local
certificate checked by realfp's pure-Lean checkers (`N6PureMainC`, `N6PureMainLean`). The checks run inside the
Lean build, by `native_decide`, in two choices (below). Both full-tree runs of the pure checker on the local
certificate completed successfully on spark2 in December 2026 (details below). Full pure global builds: not run.

The three choices for replicating six triangles:

| choice | certificate checkers | interval arithmetic | local certificate | full main theorems |
|---|---|---|---|---|
| (4) default | realfp's C grid checkers | C kernels | `lake build N6.Local.Cert` | `lake build` (target `N6`) |
| (3) | realfp's pure-Lean checkers | C kernels | `lake build N6PureC` | `lake build N6PureMainC` |
| (2) | realfp's pure-Lean checkers | pure Lean, no C kernels | `IV64_BACKEND=pure lake build N6PureLean` | `IV64_BACKEND=pure lake build N6PureMainLean` |

Run these in `lean-n6/`; the choice (2) builds belong in a separate checkout. The details follow.

All choices use the same realfp pin, `1b64833` (reachable from realfp `main`), which `lean-n6/lakefile.lean`
requires. The pure-Lean checkers cover all three certificate formats (W: `checkGridWPureF`; format 4/4c:
`checkGridVPureF`; format 5: `checkGridXPureF`). The generators `gen_tabcert.py`, `gen_finecert.py` and
`gen_ndfull.py` in `n6/realfp/` have `--pure` / `--backend-guard` options, and `lean-n6/` has the opt-in assemblies
`RealFPGridN6TabCertPure`, `RealFPGridN6FineCertPure` and `RealFPGridN6NDFullPure`.

Both paths use the same certificate:
```sh
cd lean-n6
scripts/fetch_local25w.sh
```
By default this decompresses `../n6/local/data/local25w.hex.xz` (or copies `../n6/local/data/local25w.hex` if
that restored file exists) to `certs/local25w.hex`. `LOCAL25W_SRC` can name another plain or `.xz` file.
The expected sha256 is `1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c`. I ran this on
December 15, 2026, and it printed `certs/local25w.hex: OK`.

#### Fast C checker (default, the path of the published proof)

```sh
cd lean-n6
scripts/lbuild.sh N6.Local.Cert      # or: lake build N6.Local.Cert
```
`scripts/lbuild.sh` is `lake build` with a memory watchdog, and it now runs in `lean-n6/`.

* `N6/Local/Cert.lean` proves `cert_ok : checkGridWT DL 0 hexL … = true` by `native_decide`.
  `checkGridWT` runs the C checker `rfg_check_w`. `cert_L` turns `cert_ok` into `WHolds PL [] ys`.
* Time: about 1,760 s on the box (lean's measurement).
* `IV64_BACKEND=pure` does **not** switch the grid checker. It only replaces realfp's interval kernels.
* Axioms, as reported by lean:
  ```
  'N6.LocalW.cert_ok' depends on axioms: [propext, Classical.choice, Quot.sound,
    N6.LocalW.cert_ok._native.native_decide.ax_1_1]
  ```
  `cert_L` has the same axioms. Each of `N6.n6_main`, `N6.n6_nonempty_iff` and `N6.n6_angle` has the three
  standard axioms plus 823 `native_decide` axioms (Section 3.3, step 6).
* This is the path on which the published theorems rest: **Lean modulo `native_decide`**, trusting the
  compiled C checker `grid_w.c` (and `grid_x.c` for the campaign).

#### Slow pure-Lean checker: local certificate

`N6/Local/PureValid.lean` contains three theorems:

* `tapes_valid : WV.builderValid DLV (WV.genWits DLV) = true`, by `native_decide`. It checks that the
  prebuilt tapes of the local problem `PL` are valid. Lean reports about 15 s.
* `builderOK_L : BuilderOK DLV`, from `tapes_valid`.
* `cert_L_pure (hexL : String) (h : checkGridWPureF DLV 0 hexL ((boxes bsL).map toIC) = true) (ys …) : WHolds PL [] ys`.

What is proved, precisely:

* `tapes_valid`, `builderOK_L` and `cert_L_pure` are Lean theorems with no `sorry`. Lean reports that each
  depends on `[propext, Classical.choice, Quot.sound, N6.LocalW.tapes_valid._native.native_decide.ax_1_1]`.
  So they are **Lean modulo `native_decide`**, where the one `native_decide` is the tape validation.
* `cert_L_pure` is **conditional**. Its hypothesis `h` says that realfp's pure-Lean checker `checkGridWPureF`
  accepts the tree. In `PureValid.lean` itself this hypothesis is **left open**. The `N6Pure/` files (next) state that
  check as a theorem proved by `native_decide`. Those `native_decide` checks succeeded on the full local tree on
  spark2 (below), which discharges the hypothesis for those separate theorems.
* `N6.LocalW.cert_L`, `local_L25`, and the main theorems `n6_main`, `n6_nonempty_iff` and `n6_angle` still
  use the C-checker result `cert_ok`. Neither `PureValid.lean` nor `N6Pure/` is imported by `N6.lean`.
  **The pure path has checked the local certificate, but the full N=6 theorem through the pure checkers has not been run.**

Running the pure checker on the full certificate: `lean-n6/N6Pure/`

`lean-n6/N6Pure/` (committed on `main`, merged at 764a55e; see `lean-n6/N6Pure/README.md`) checks the same
certificate with realfp's pure-Lean checker `checkGridWPureF` under `native_decide`, inside the Lean build.
It offers two choices, which differ only in which interval arithmetic that Lean checker runs on:

| choice | library | interval operations | how to build | full-tree result |
|---|---|---|---|---|
| (3) | `N6PureC` | realfp's C kernels (normal build) | `lake build N6PureC` | succeeded on spark2, December 16, 2026: 12 h 25 min 36 s |
| (2) | `N6PureLean` | pure Lean, no C kernels | `IV64_BACKEND=pure lake build N6PureLean`, in its own checkout | succeeded on spark2, December 19, 2026: 70 h 33 min 30 s |

The full run, as `N6Pure/README.md` lists it:

1. Fetch the tree: `scripts/fetch_local25w.sh` (puts `certs/local25w.hex` in place, sha256 1bd88fa2…e88c).
2. Choice (3): `lake build N6PureC`. Choice (2): in a separate checkout, `IV64_BACKEND=pure lake build N6PureLean`.
   Lean advises using a watchdog on memory and expecting hours (3) or days (2); the one long step is the
   `native_decide` of `cert_ok_pureC` / `cert_ok_pureLean`.
3. Audit: the file prints `#print axioms N6.local_L25_pureC` (or `_pureLean`).

Run these in `lean-n6/`. Both give the same Lean statements, under different names:

* `N6.LocalW.Pure.cert_ok_pureC` / `cert_ok_pureLean`: `checkGridWPureF DLV 0 hexL ((boxes bsL).map toIC) = true`,
  by `native_decide`;
* `N6.LocalW.Pure.cert_L_pureC` / `cert_L_pureLean`: `WHolds PL [] ys` on the box `bsL` (`cert_L_pure` with its
  hypothesis discharged);
* `N6.local_L25_pureC` / `N6.local_L25_pureLean`: the statement of `local_L25`, via `local_L25_of_cert`.

None of these libraries is a default target and nothing in `N6` imports them, so `lake build` and the
approved statements are unchanged. Each of `CheckC.lean` and `CheckLean.lean` checks the interval backend
first and stops the build with a message if it is the wrong one, so `cert_ok_pureC` builds only with the C
kernels and `cert_ok_pureLean` only with `IV64_BACKEND=pure`. Switching `IV64_BACKEND` makes Lake rebuild
realfp and `N6/Local`, so choice (2) is meant for a separate checkout (or a copy of `lean-n6` with its
`.lake/packages`).

Smoke test: `lake build N6PureSmoke` (or `IV64_BACKEND=pure lake build N6PureSmoke`) runs the same path on
one small subtree of the certificate (depth 9, 582 bits) and needs no certificate file. Lean measured
`sub_check` at 9.5 s with the C kernels and 27.3 s with the pure backend (box, 2026-12-16).

Recorded results:

Both choices have been run on the full local certificate `certs/local25w.hex` (78,304,248 bytes) on spark2
(`spark-2ff5`), on `schlafly1/sphere-packing` branch `wip-lean-n6` at `84e672a`, with realfp pinned at
`10a6f77` and Lean 4.36.0. These runs checked the **local certificate (`local_L25`) only**; they are not the
main theorems, which also need the global campaign.

* Choice (3), `N6PureC` (`iv` trust model: pure-Lean grid checker with realfp's C interval kernels, backend
  `rn+err`): `lake build N6PureC` ran December 16, 2026, 11:08:40 AM PST to December 16, 2026, 11:34:17 PM PST and exited 0.
  Wall time **12 h 25 min 36 s** (44,624.56 s user), peak RSS **3.85 GiB** (4,034,120 kB). It proves
  `N6.local_L25_pureC`. `#print axioms N6.local_L25_pureC`: only `propext`, `Classical.choice`, `Quot.sound` and
  `native_decide` axioms (no `sorryAx`).
* Choice (2), `N6PureLean` (`lean` trust model: pure-Lean grid checker with `IV64_BACKEND=pure`, no C kernels):
  the build ran December 16, 2026, 11:34:37 PM PST to December 19, 2026, 10:08:08 PM PST and exited 0. Wall time
  **70 h 33 min 30 s** (253,899.49 s user; `native_decide` interpretation of `cert_ok_pureLean` 2.54e5 s), peak
  RSS **3.84 GiB** (4,027,772 kB). It proves `N6.local_L25_pureLean`. `#print axioms N6.local_L25_pureLean`:
  only `propext`, `Classical.choice`, `Quot.sound` and `native_decide` axioms (no `sorryAx`).
* Caveat: both build logs emitted a warning at realfp `RealFPGridX/WPure.lean:380`, where the prototype theorem
  `checkGridWPure_eq` used `sorry` at realfp `10a6f77` (removed later in `c560746`). Neither
  `local_L25_pureC` nor `local_L25_pureLean` depends on it (both use `proveWPure_valid`), and `#print axioms`
  shows no `sorryAx`.

Trust story of the pure path:

* Because the check is a `native_decide` inside Lean, a successful full build gives Lean theorems modulo
  `native_decide`, not an external report. Both full-tree local runs on spark2 gave such theorems. The full main theorems through the pure checkers: not run.
* According to `N6Pure/README.md`, what is trusted is the Lean kernel; `proveWPure_valid` and
  `local_L25_of_cert` (proved); and `Lean.ofReduceBool` for each `native_decide` (`tapes_valid`, the
  validator; `hex_sha_pure`, which soundness does not need; and `cert_ok_pure*`), that is, the Lean compiler
  and the compiled code. In choice (3), `N6PureC`, the compiled code includes realfp's C interval kernels
  (c/, with libm / CORE-MATH). In choice (2), `N6PureLean`, it does not: the interval operations are
  pure-Lean code, still compiled and run by `native_decide`. Neither choice uses the C grid checkers
  (`checkGridWT`, c/grid_w.c).
* `N6PureC` / `N6PureLean` cover only the **local W certificate**; in them the global campaign is not
  involved. The main-theorem targets below (`N6PureMainC` / `N6PureMainLean`) also check the global campaign
  with realfp's pure-Lean format-5 checker.

Time, all figures from lean:

| run | time |
|---|---|
| C checker, `cert_ok` | about 1,760 s on the box (measured by lean) |
| pure checker, full 78 MB certificate, choice (3) `lake build N6PureC` | 12 h 25 min 36 s on spark2 (measured, December 16, 2026); exit 0, proves `N6.local_L25_pureC` |
| pure checker, full 78 MB certificate, choice (2) `IV64_BACKEND=pure lake build N6PureLean` | 70 h 33 min 30 s on spark2 (measured, December 16–19, 2026); exit 0, proves `N6.local_L25_pureLean` |

| | fast C checker (default) | slow pure-Lean checker |
|---|---|---|
| checker | C `rfg_check_w` through `checkGridWT` | Lean `checkGridWPureF`, plus the proved tape validator |
| status in Lean | `cert_ok` proved by `native_decide` | `cert_L_pure`, conditional on `checkGridWPureF … = true`; both `N6Pure/` full-tree local checks succeeded on spark2 |
| used by `n6_main` | yes | no |
| C certificate checker in the trust base | yes | no for the local certificate; the main-theorem targets `N6PureMain*` also avoid it for the campaign |
| C interval kernels in the trust base | yes | choice (3) `N6PureC`: yes; choice (2) `N6PureLean`: no |
| how the full check is run | `lake build N6.Local.Cert` | `lean-n6/N6Pure/`, on `main`: `lake build N6PureC`, or `IV64_BACKEND=pure lake build N6PureLean` in a separate checkout; both full-tree local runs completed successfully |
| scope | local certificate and campaign | `N6PureC` / `N6PureLean`: local W certificate; `N6PureMainC` / `N6PureMainLean`: local certificate and campaign |

#### The full main theorems through the pure checkers: `N6PureMainC` / `N6PureMainLean`

`lean-n6/N6Pure/` (on `main` since 7d8d02d; see `lean-n6/N6Pure/README.md`) also proves the three main
theorems with **both** the global campaign and the local certificate checked by realfp's pure-Lean checkers:
the campaign by the format-5 checker (`checkGridXPureF`, through `n6_campaign_box0_pure` over the
modules generated with `--pure`), the local certificate by `checkGridWPureF` as above.

| choice | library | theorems | how to build |
|---|---|---|---|
| (4) | `N6` (default) | `N6.n6_main`, `N6.n6_nonempty_iff`, `N6.n6_angle` | `lake build` |
| (3) | `N6PureMainC` | `N6.n6_main_pureC`, `N6.n6_nonempty_iff_pureC`, `N6.n6_angle_pureC` | `lake build N6PureMainC` |
| (2) | `N6PureMainLean` | `N6.n6_main_pureLean`, `N6.n6_nonempty_iff_pureLean`, `N6.n6_angle_pureLean` | `IV64_BACKEND=pure lake build N6PureMainLean`, in a separate checkout |

`N6PureMainOfCerts` proves the same statements from the two certificate statements as hypotheses
(`N6.n6_main_of_certs` and friends) and needs no certificate. None of these libraries is a default target and
nothing in `N6` imports them, so the default `lake build` and the published statements are unchanged.

Steps:

1. Campaign data, as in Section 3.3, step 2 (`n6/scripts/regenerate_campaign.sh DATA_DIR -j 8`).
2. Generate the pure modules into `lean-n6/`, from `lean-n6/`:
   ```sh
   python3 ../n6/realfp/gen_tabcert.py  DATA_DIR/tables/tab_d2.table       DATA_DIR/tables/tabjobs  . --pure
   python3 ../n6/realfp/gen_finecert.py DATA_DIR/tables/tab_fine_v2.refine DATA_DIR/tables/finejobs . --pure
   python3 ../n6/realfp/gen_ndfull.py --bulk DATA_DIR/bulk --pure
   ```
   They go to `lean-n6/RealFPGridN6{Tab,Fine,ND}GenPure/` and check the same certificate inputs as the
   default generated modules. For choice (2), add `--backend-guard` to each command, so the generated modules
   fail to build unless `IV64_BACKEND=pure`; do not add it for choice (3).
3. Local certificate: `sh scripts/fetch_local25w.sh`.
4. Build: choice (3) `lake build N6PureMainC`; choice (2) in a separate checkout,
   `IV64_BACKEND=pure lake build N6PureMainLean`. `MainC.lean` stops the build if the interval backend is the
   pure one (`backendId = 2`), and `MainLean.lean` stops it unless it is.
5. Audit: the files print `#print axioms` for the three theorems. Expected for a passing choice (2) build:
   only `propext`, `Classical.choice`, `Quot.sound` and `native_decide` axioms, no `sorryAx`. The compiled code
   behind those `native_decide` checks then contains neither realfp's C interval kernels nor the C grid
   checkers. Choice (3) has the same axiom list, but its compiled code includes the C interval kernels.

On Linux, under `IV64_BACKEND=pure` a module whose `native_decide` calls a C grid checker fails at call time
(`librealfpgrid.so: undefined symbol iv64_dir_cos_down`); the pure modules import no such module.

Cost, measured on single generated pure modules (8-vCPU AVX-512 box, 2026-12-16):

| check | choice (3) | choice (2) |
|---|---|---|
| pair table, 4 rows (4,800 cells) | 16.7 s | 342 s (about 20.5x choice (3)) |
| refinement, 200 records | 7.34 s | 131 s (about 17.8x) |
| bulk ND shard B028, root 0 (78.5 KB) | 133 s | 374 s (about 2.8x) |
| bulk ND shard B028, roots 1-2 (178 KB) | 288 s | not run |

From the two choice (3) bulk measurements, the bulk cost is about 1.64 ms per byte plus 0.9 s per module,
roughly 1,000-1,700 times the C checker per byte. (This replaces an earlier estimate of about 49x, taken from
the small root 0 alone.) Extrapolated to the full N=6 global campaign: about 1,315 CPU-hours for choice (3)
(about 21 h on 64 cores / 128 GB) and about 3,860 CPU-hours for choice (2) (about 60 h on 64 cores / 128 GB),
against about 1.7 CPU-hours for choice (4). These are extrapolations; no full pure global build has been run.
The local certificate adds its own time (table above).

## 4. Remaining checks

| item | where | status |
|---|---|---|
| pure-Lean check of the full main theorems (campaign and local certificate) | `lean-n6/N6Pure/` (`N6PureMainC`, `N6PureMainLean`) | committed on `main` (merged at 7d8d02d); full pure global builds not run (Section 3.6) |
