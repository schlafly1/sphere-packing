# N = 5 triangles: the Lean proof with `native_decide`

This directory documents the Lean proof of optimality for five congruent equilateral spherical triangles: no
packing has edge cosine below −1/8 (angle cosine −1/7, θ = arccos(−1/7) ≈ 98.21°), and every packing at −1/8 is
congruent to the C₃ₕ/K₂,₃ packing. The Lean sources are in `lean/N5Pilot`, `lean/N5Far`, `lean/N5F64`,
`lean/N5Native` and `lean/SphereTriangles/N5Shrink.lean`, `N5Optimal.lean`. This directory holds the generators,
the scripts of our distributed build, and its results.

**The sources are stored as `.lean1` files.** Because this proof uses `native_decide`, it is outside the Palomar
comparison (Palomar's Comparator permits only `propext`, `Classical.choice`, and `Quot.sound`). Palomar also
requires every `.lean` file in a submitted repository to use Lean's module system, and the files in
`lean/N5Pilot`, `lean/N5Far`, `lean/N5F64` and `lean/N5Native` (and `dist/worker_lakefile`) do not. So they are
stored with the extension `.lean1`, contents unchanged. Before building or running anything here, run
`bash scripts/restore_n5.sh` from the repository root (Windows: `.\scripts\restore_n5.ps1`); it renames them back
to `.lean`. `scripts/restore_n5.sh --undo` reverses it. File names below are the restored `.lean` names.

## What is proved

`lean/N5Native/FullR1/N5.lean`:

```lean
theorem N5Native.FullR1.n5_unique (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧
        ∀ (n : Fin 5) (p : Fin 3), (P'.triangles (σ n)).v p = toVec (vtx n p)

theorem N5Native.FullR1.n5 (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ,
        (∀ n : Fin 5, PoseMatches (P'.triangles (σ n)) x n) ∧
        (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub
```

In words: for every packing `P` of five triangles with edge cosine exactly −1/8, there is a packing `P'` and a
map `L` preserving dot products (an orthogonal map) such that each vertex of each triangle of `P'` is the image
under `L` of a vertex of the same triangle of `P` (`Congr`, `N5Pilot/AC/Bridge7.lean`), and, after relabeling the
triangles by a permutation `σ`, the vertices of `P'` are exactly the explicit vertices `vtx n p` with coordinates
in ℚ(√3) (`N5Pilot/Geom/Data.lean`). `n5` is the pose-level form used on the way: every pose parameter is within
2.65° of the optimum.

The full theorem, in `lean/N5Native/Optimal.lean`, uses the `SphereTriangles` statements:

```lean
theorem N5Native.FullR1.n5_no_packing_below (c : ℝ) (hc : c < -1 / 8) :
    IsEmpty (FiveTrianglePacking c)

theorem N5Native.FullR1.n5_optimal :
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing)

theorem N5Native.FullR1.n5_hRed : GlobalToLocalReduction

theorem N5Native.FullR1.n5_main :   -- n5_equilateral_spherical_triangles_sharp_bound n5_hRed
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing)

theorem N5Native.FullR1.n5_nonempty_iff (c : ℝ) :
    Nonempty (FiveTrianglePacking c) ↔ -1 / 8 ≤ c ∧ c < 1
```

Here `optimalCosEdge = -1/8`, `optimalK23Packing` is the explicit packing of `SphereTriangles/OptimalConfig.lean`
(vertex for vertex the same as `vtx`), and `CongruentPacking P Q` (`SphereTriangles/Theorem.lean`) says that an
inner-product-preserving map, a permutation of the triangles and a permutation of each triangle's vertices carry
`P` onto `Q`.

How the pieces fit:

- **One set of definitions.** `lean/N5Pilot/SP/Basic.lean`, `FarCoords.lean`, `N5Collar.lean` and `N5Pinning.lean`
  now just import their `SphereTriangles` counterparts, and `SP/Separation.lean` keeps only the lemmas that
  `SphereTriangles` lacks. So `n5_unique` is stated with the definitions of `lean/SphereTriangles/Basic.lean`, and
  the two libraries can be imported together. (Earlier, N5Pilot carried a copy of these definitions.)
- **Shrinking** (`SphereTriangles/N5Shrink.lean`, standard axioms only). `exists_shrink`: for `c < c' < 1`, every
  packing with edge cosine `c` yields one with edge cosine `c'` whose closed triangles lie in the open triangles
  of the original, so they are pairwise disjoint. The new vertices are `r • (v_k + s • m)`, where `m` is the sum of
  the three vertices and `r`, `s` are explicit.
- **From uniqueness to optimality** (`SphereTriangles/N5Optimal.lean`, standard axioms only). From the
  hypothesis `RigidUniqueness` (every packing at −1/8 maps onto `optimalK23Packing` by an inner-product-preserving
  map and an injective relabeling): `no_packing_below` (a shrunk packing would have disjoint closed triangles, but
  `optimalK23Packing` has touching ones), `congruent_of_rigid`, `globalToLocalReduction_of_rigid` (the `hRed`
  hypothesis: below −1/8 it is vacuous, and at −1/8 the zero perturbation works) and `nonempty_iff_of_rigid`.
- **`N5Native/Optimal.lean`** proves `RigidUniqueness` from `n5_unique` (`n5_rigid`) and instantiates the above.

## Axioms and trust

`#print axioms` for `n5`, `n5_unique` (full output: `results/axioms_n5.txt`) and for `n5_no_packing_below`,
`n5_optimal`, `n5_main`, `n5_nonempty_iff` (`results/axioms_optimal.txt`):

- `propext`, `Classical.choice`, `Quot.sound` (the standard axioms), and
- 8,108 auxiliary axioms `…_native.native_decide.ax_1_1`, one per `native_decide` call: 7,841 cells checked by the
  first checker (`ok_i : genAndChk c_i = true`), 266 cells checked by the second-chance checker
  (`ok2_i : genAndChk2 c_i = true`), and the standard half of the root box (`r0_ok : genAndChk uR0 = true`).

No `sorry`, no `admit`, no `axiom` declarations.

What is checked by Lean's kernel:

- the reduction from the far-search claim to the theorem (`N5Pilot.AC.n5_from_far_root`,
  `n5_unique_from_far_root`; about 830 modules, most of them generated local certificates checked by
  the kernel with `decide` or `decide +kernel`);
- the soundness of both checkers: `N5Native.gc_sound`, `genAndChk_acc`, `N5Native.gc2_sound`, `genAndChk2_acc`
  (`lean/N5Native/Sound.lean`, `Sound2.lean`), built on `N5F64.farSearchClaimRoot_of_chk`
  (`lean/N5F64/Proof/`) and `N5Far.farSearchClaimRoot_of_chk` (`lean/N5Far/`);
- the composition of the 8,108 cell results into one tree covering the root box (`topT_acc`, `topOK` checked by
  `decide`, in `lean/N5Native/FullR1/T*.lean` and `Root.lean`).

What is trusted beyond the kernel (the trust of `native_decide`):

- that each `genAndChk c = true` (or `genAndChk2 c = true`) was evaluated correctly by compiled code: the Lean
  compiler, its C backend and C compiler, the Lean runtime, and the hardware that ran it (x86-64 and ARM64 Linux
  hosts; in our test, a cell module's `.olean` built on ARM64 was byte-identical to the x86-64 build);
- the `.olean` files of the 600 cell modules were built on other hosts and imported at assembly time.
  On 21 November 2026, `leanchecker -v --fresh N5Native.FullR1.N5` replayed that module's import tree,
  including those cell files and the theorems `n5` and `n5_unique`, through the kernel on one machine
  (exit 0, 23,851.7 s, peak 11.00 GiB). The replay accepts each `native_decide` step as an auxiliary
  axiom `…_native.native_decide.ax_1_1` and does not re-execute the compiled checks, so the compiler
  and hardware remain in the trust base. The record is `results/lean4checker.txt`. On 22 November 2026,
  `leanchecker -v --fresh N5Native.Optimal` replayed the optimality module and its import tree (the cell
  files, `n5`, `n5_unique`, `n5_no_packing_below`, `n5_optimal`, `n5_nonempty_iff`, `n5_hRed`) on a second
  machine, an ARM64 Linux host (exit 0, 7,475.2 s, peak 17.59 GiB), with the same treatment of `native_decide`.

The planner inside `genAndChk` (`lean/N5Native/LP.lean`, `Gen.lean`) uses `Float`, including `sin`/`cos` from the
C library. It is untrusted: it only proposes how to split a box or which kill to try, and every proposal is
re-decided by the proved integer checks of `N5F64` (a rejected proposal falls back to a split). So the result
does not depend on floating-point correctness, only on the compiled evaluation being faithful.

## How the proof is organized

1. **Root.** The far-search claim (`N5Pilot.AC.FarSearchClaimRoot`: in the normalized coordinates of the triangle
   centers, every packing at −1/8 has each of the first seven coordinates within 6° of its value at the optimum) is split at t₄ = 120° into a standard half `uR0`
   (one `native_decide`, `r0_ok` in `lean/N5Native/RootData.lean`) and a south half `uR1`
   (`farSearchClaimRoot_of_r1` in `Assemble.lean`).
2. **Top tree.** `uR1` is cut by an explicit binary tree of box splits into 8,107 cells. The tree is split into
   37 part modules `T0`–`T36` and composed in `Root.lean` (`acc_r1 : Acc uR1`).
3. **Cells.** Each cell `c_i` is a theorem `ok_i : genAndChk c_i = true := by native_decide`. The cells are packed
   into 600 modules: `C<k>.lean` (first checker) and, for 19 modules where the first checker returned `false`,
   `G<k>.lean` with the second-chance checker `genAndChk2` (it tries arc consistency, then splits below the
   planner's minimum box size where the first checker gave up). All 19 `G` modules passed. The 19 replaced `C`
   modules are not in the repository; `lean/N5Native/FullR1/v2.json` lists them.
4. **Conclusion.** `N5.lean` applies `n5_of_r1` / `n5_unique_of_r1` (`Final.lean`, `FinalUnique.lean`) to `acc_r1`.
5. **Optimality.** `Optimal.lean` combines `n5_unique` with the shrinking argument (above).

## How to reproduce

Prerequisites as in `VERIFY.md` (elan, `lake exe cache get`). Then, from the repository root:

```bash
bash scripts/restore_n5.sh          # the N = 5 sources are stored as .lean1; rename them to .lean
cd lean
lake build N5NativeProof            # everything: the N5Pilot chain, all 600 cell modules, N5 and Optimal
```

Cost (our measurements):

- **Cell modules:** about 556 core-hours in total (540 measured; the times of 18 modules were lost to a transfer
  error and are estimated at about 17 core-hours). Per module: up to 2.3 CPU-hours and at most 0.85 GB of RAM, so
  many can run in parallel; Lake builds independent modules in parallel. Per-module numbers:
  `results/cells.csv`.
- **N5Pilot chain** (`N5Pilot.AC.FarChain`, `N5Pilot.AC.Unique`): several hours on an 8-core machine; one module
  needs about 14.5 GB of RAM, so limit parallelism on small machines (for example `LEAN_NUM_THREADS`).
- **Assembly** (`T*`, `Root`, `N5`, `Optimal`): a few minutes.

Success: the build ends without errors, and `N5.lean` and `Optimal.lean` print the `#print axioms` lines described
above.

**Note on the sources.** The cell modules here are the files of our run except for the license header, a comment
added to every file after the run (`tools/genfull.py` and `tools/genv2.py` now emit it; regenerating gives exactly
the header plus the original text, and `plan.json` is unchanged). Other changes after the run: comment updates in
`N5Far/Comp.lean`, `N5Far/Main.lean`, `N5Native/Final.lean` and several N5Pilot files; the N5Pilot definitions now
come from `SphereTriangles` (above); and the new files `N5Native/Optimal.lean`, `SphereTriangles/N5Shrink.lean`,
`SphereTriangles/N5Optimal.lean`. The run was built in a separate Lake project with the same toolchain
(`leanprover/lean4:v4.35.0-rc2`) and Mathlib pin.

**What was rebuilt after these changes (November 21, 2026).** On one ARM64 machine, from this repository's sources:
`lake build N5Pilot.AC.FarChain N5Pilot.AC.Unique N5Native.Final N5Native.FinalUnique N5NativeSound
N5Native.Assemble N5Native.RootData N5Far N5F64 SphereTriangles.N5Optimal` (the whole N5Pilot chain against the
shared definitions, the checkers and their soundness proofs, and `r0_ok`), then `assemble.sh`, which elaborated
`T0`–`T36`, `Root`, `N5` and `Optimal` against the 600 cell `.olean` files of the run. The cell modules were not
rebuilt: their sources differ from the built ones only by the header comment. The other Lean sources on that
machine were byte-identical to this repository's (checked by SHA-256). The chain build finished at 13:04 PST
(peak RAM about 18 GB) and the assembly ran 13:10–13:13 PST; `results/axioms_optimal.txt` is its output for the
`Optimal` theorems, and the `#print axioms` of `n5` and `n5_unique` from the same assembly match
`results/axioms_n5.txt`. At that time the default `lake build` included the N = 5 checker libraries and
`docs/print_axioms.sh` checked 181 theorems with only the standard axioms. Since the N = 5 sources were renamed to
`.lean1` (November 22, 2026; contents unchanged), the default build checks 165 of them (183 names in all since the regular \(n\)-gon theorems were added later on November 22, 2026), and the other 16 after
`scripts/restore_n5.sh` and `lake build N5Comp N5Far N5F64 N5NativeSound`.
On 21 November 2026, `leanchecker -v --fresh N5Native.FullR1.N5` replayed the cell import tree and the
theorems `n5` and `n5_unique` through the kernel on one machine; see `results/lean4checker.txt`.
On 22 November 2026, `leanchecker -v --fresh N5Native.Optimal` replayed the optimality module and its import
tree on a second machine (exit 0). That run rebuilt the N5Pilot chain from `git archive` of commit `8ee8da8`,
reused the same 600 cell `.olean` files (SHA-256 checked), and re-elaborated `T0`–`T36`, `Root`, `N5` and
`Optimal`; its driver is `results/lean4checker_optimal_pipeline.sh` and its log excerpt
`results/lean4checker_optimal_spark.log`.

### Our distributed run

We spread the 600 cell modules over five Linux hosts (two ARM64, three x86-64; 47 build slots in total) from
08:21 PST on November 20, 2026 to 09:56 PST on November 21, 2026 (about 25.6 hours of wall time), then assembled on
one machine (10:35–10:43 PST on November 21). The scripts are kept as a record; host names and paths are
placeholders, and they need adapting to other machines:

- `dist/dispatch.py`: hands out cell modules dynamically to the hosts in `dist/hosts.json`, fetches the built
  `.olean` files, and turns a failed `C<k>` into `G<k>` (`tools/genv2.py`) automatically.
- `dist/hostworker.py`, `dist/hostctl.sh`, `dist/startw.sh`: the per-host worker (`lake build
  N5Native.FullR1.C<k>` in a core-Lean-only copy of the checker, `dist/worker_lakefile.lean`) and its control
  commands.
- `assemble.sh`: elaborates `T*`, `Root`, `N5` and `Optimal` against the fetched cell `.olean` files.

The scripts were last tested on November 21, 2026 by a syntax check (`python3 -m py_compile`, `bash -n`) and a
dry run on one machine with a stub cell module (`native_decide` on `2 + 2 = 4`): the worker built it, and the
dispatcher fetched the `.olean`, acknowledged it and marked the module done. The ssh transport and the automatic
switch to the second-chance checker were not exercised in that dry run.

### Generators (untrusted)

- `tools/genlp.py` writes `lean/N5Native/LP.lean` (the unrolled 2-D linear program of the planner).
- `tools/refine.py` chose the cell partition from a cost estimate. It needs the outputs of the original C++
  search, which are not in this repository; any partition is sound, since `topOK` is checked by the kernel.
- `tools/genfull.py` writes the layout `lean/N5Native/FullR1/` (`C*`, `T*`, `Root`, `N5`, `plan.json`).
- `tools/genv2.py` switches a failed `C<k>` to the second-chance checker (`G<k>`).
- `n5shard` (`lean/N5Native/Shard.lean`, `lake build n5shard`) is the planner dry run used by `refine.py`.
