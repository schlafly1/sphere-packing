# N = 5 triangles: the Lean proof with `native_decide`

This directory documents the Lean proof that every packing of five congruent equilateral spherical triangles with
edge cosine −1/8 (angle cosine −1/7, θ = arccos(−1/7) ≈ 98.21°) is congruent to the C₃ₕ/K₂,₃ packing. The Lean
sources are in `lean/N5Pilot`, `lean/N5Far`, `lean/N5F64` and `lean/N5Native`. This directory holds the generators,
the scripts of our distributed build, and its results.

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

Scope, stated precisely:

- This is uniqueness **at** the optimal size. The sharp bound (no packing with edge cosine < −1/8) is not a
  separate Lean theorem here. It follows by a short argument that is not formalized: shrinking the triangles of
  such a packing about their centers gives a packing at −1/8 whose closed triangles are pairwise disjoint, while
  the unique packing at −1/8 has touching triangles. In `SphereTriangles` (the default build) the bound and
  uniqueness are still stated modulo the hypothesis `hRed : GlobalToLocalReduction`; the two developments are
  not connected in Lean.
- The statement uses the definitions in `lean/N5Pilot/SP/Basic.lean` (`SphericalTriangle`, `openInterior`,
  `DisjointInteriors`, `FiveTrianglePacking`, …). They are copies of the definitions in
  `lean/SphereTriangles/Basic.lean`, in the same namespace, with one cosmetic difference: `edgeNormal` is written
  with `match` instead of `Fin.cases` (the same three cross products). Because both files declare the same names,
  the two libraries cannot be imported into one Lean file.

## Axioms and trust

`#print axioms` for both theorems (full output: `results/axioms_n5.txt`):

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
- in our run, the `.olean` files built on other hosts and imported by the assembly were not re-checked by the
  kernel on the assembling machine (the usual trust Lake gives build outputs). A single-machine build
  (`lake build N5NativeProof`, below) or a `lean4checker`-style replay removes that point.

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

## How to reproduce

Prerequisites as in `VERIFY.md` (elan, `lake exe cache get`). Then, from `lean/`:

```bash
lake build N5NativeProof            # everything: the N5Pilot chain and all 600 cell modules
```

Cost (our measurements):

- **Cell modules:** about 556 core-hours in total (540 measured; the times of 18 modules were lost to a transfer
  error and are estimated at about 17 core-hours). Per module: up to 2.3 CPU-hours and at most 0.85 GB of RAM, so
  many can run in parallel; Lake builds independent modules in parallel. Per-module numbers:
  `results/cells.csv`.
- **N5Pilot chain** (`N5Pilot.AC.FarChain`, `N5Pilot.AC.Unique`): several hours on an 8-core machine; one module
  needs about 14.5 GB of RAM, so limit parallelism on small machines (for example `LEAN_NUM_THREADS`).
- **Assembly** (`T*`, `Root`, `N5`): about 6 minutes.

Success: the build ends without errors, and `N5.lean` prints the two `#print axioms` lines described above.

**Note.** The sources here are the files of our run, byte for byte except for comment updates in
`N5Far/Comp.lean`, `N5Far/Main.lean` and `N5Native/Final.lean`. The run was built in a separate Lake project with
the same toolchain (`leanprover/lean4:v4.35.0-rc2`) and Mathlib pin. The full `lake build N5NativeProof` has not
yet been rerun inside this repository's project. Its default build (with the checkers' soundness proofs), the
precompiled checker library, `N5Native.RootData` (`r0_ok`) and the cell module `C118` have been, on November 21, 2026.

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
- `assemble.sh`: elaborates `T*`, `Root` and `N5` against the fetched cell `.olean` files.

### Generators (untrusted)

- `tools/genlp.py` writes `lean/N5Native/LP.lean` (the unrolled 2-D linear program of the planner).
- `tools/refine.py` chose the cell partition from a cost estimate. It needs the outputs of the original C++
  search, which are not in this repository; any partition is sound, since `topOK` is checked by the kernel.
- `tools/genfull.py` writes the layout `lean/N5Native/FullR1/` (`C*`, `T*`, `Root`, `N5`, `plan.json`).
- `tools/genv2.py` switches a failed `C<k>` to the second-chance checker (`G<k>`).
- `n5shard` (`lean/N5Native/Shard.lean`, `lake build n5shard`) is the planner dry run used by `refine.py`.
