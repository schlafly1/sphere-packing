# Lean 4 formalization (`SphereTriangles`)

This directory is a Lean 4 formalization (`leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2`) of packing congruent equilateral spherical triangles and congruent regular spherical squares on the unit sphere \(S^2\), together with libraries for three regular spherical \(n\)-gons and for equilateral triangles on \(\mathrm{RP}^2\). The proof files have no `sorry` (except the intentional statement files `Challenge.lean`, `ChallengeNGon.lean`, `ChallengeN19.lean`, and `ChallengeN19Beats.lean`) and no custom `axiom`. `lake build` may still print linter warnings.

A step-by-step guide is [`../VERIFY.md`](../VERIFY.md). The declaration table and the axiom check are in [`../docs/LEAN.md`](../docs/LEAN.md). The public results table is in the [top-level README](../README.md).

## What is proved here

- **Triangles, \(N=2,3,4,8\).** Unconditional Lean theorems (standard axioms only): the sharp bounds, the \(N=3\) classification, \(N=4\) uniqueness, and the \(N=8\) twisted-octahedron classification. Packing-level \(N=3\) saddle theorems are in `SphereTriangles/N3Saddles.lean`; contact completeness of the listed tight contacts is a SymPy check, not Lean.
- **Triangles, \(N=5\).** Existence of the \(C_{3h}/K_{2,3}\) packing at edge cosine \(-1/8\) (`n5_existence_at_optimal_angle`) and the local Positivstellensatz certificate are unconditional. The default-build statements `n5_sharp_upper_bound`, `n5_uniqueness_at_optimal_angle`, and `n5_equilateral_spherical_triangles_sharp_bound` assume `hRed : GlobalToLocalReduction`. Global uniqueness, the strict bound, the full theorem `n5_optimal`, and `hRed` itself (`n5_hRed`) are proved, modulo `native_decide`, by the non-default target `N5NativeProof` (`N5Native/FullR1/N5.lean`, `N5Native/Optimal.lean`). See [`../n5native/README.md`](../n5native/README.md). The shrinking argument (`N5Shrink.lean`, `N5Optimal.lean`) uses only the standard axioms. The angle \(\arccos(-1/7)=2\arctan(2/\sqrt{3})\) is the angle of the existing packing; in the default build it is not an unconditional Lean upper bound.
- **Triangles, \(N=19\).** **Palomar-submitted:** `N19Opt.n19opt_beats_ico` is an exact packing better than the icosahedron minus a face, compared through `comparator_n19_beats.json`. `N19.n19_exists` exhibits an earlier rational packing with edge cosine strictly below \(1/\sqrt{5}\), and `N19Local.ico19_not_locally_optimal` shows that the icosahedron minus a face is not a local maximum; both use `decide +kernel` and only the standard axioms, and are not Palomar entries. **Paper-only:** the area upper bound \(60^\circ+240^\circ/19\approx 72.63^\circ\). **Conjectural:** the exact value of \(\theta^*(19)\).
- **Triangles, \(N=19\), explicit collar (offline Lean-checked, not a Palomar entry).** `N19Opt.collar_optimum` and `N19Opt.collar_inf` (non-default library `N19Opt`): in a collar of radius \(1.5\cdot10^{-4}\) around the best known packing, the best size lies in \([u_{\rm Low},u_{\rm Feas}]\), an interval shorter than \(5\cdot10^{-21}\), and \(u_{\rm Feas}\) is attained. `N19Opt.Sh.collar_localized` localizes every competitor to distance \(1.2\cdot10^{-9}\), and `N19Opt.Kz.collar_unique` proves that every packing of the collar has \(u\ge u_s\) (\(u_{\rm Low}\le u_s\le u^\star\)) and that the only configuration that could reach \(u_s\) is \(w_s\), unique up to the gauge \(w_0=0\). `N19Opt.Kz.collar_strict_max` and `N19Opt.Kz.collar_isolated` add that \(w_s\) is a packing, so every other packing of the collar has \(u>u_s\): an isolated strict local maximum within the collar. Nothing is claimed outside the collar (global optimality is conjectural). Standard axioms only, no `native_decide`. Checked with `comparator_n19.json` (kernel accepted; a 32 GiB Palomar-like build of `SolutionN19` OOMs). See [`../programs/n19_local/README.md`](../programs/n19_local/README.md).
- **Squares, \(N=2,3,5,6\).** Unconditional Lean theorems: the \(N=3\) bound, attainment, centers, and forced axis; the \(N=5\) bound and attainment (uniqueness is a paper proof); the \(N=6\) cube, unique up to an orthogonal map.
- **Three regular \(n\)-gons (\(n\ge 3\)) and three pentagons.** `NGonN3.n3_ngon_packing_theorem` and `PentagonN3.n3_regular_pentagon_sharp`, standard axioms only.
- **Two, four, five, and six regular \(n\)-gons.** In `NGonN3/Many`: \(N=2\) hemispheres; the inscribed-circle bounds \(\tan R\cos(\pi/n)\le\sqrt2\) (\(N=4\)) and \(\le1\) (\(N=5,6\)); attainment by the tetrahedron (\(3\mid n\)) and the cube (\(4\mid n\)); uniqueness up to rotation for \(N=4\), \(3\mid n\), and \(N=6\), \(4\mid n\). Standard axioms only.
- **Polygons of different sizes.** In `NGonN3/Many/Mixed.lean`: shrinking a regular \(n\)-gon about its center (same frame) gives a subset (`RegularNGon.openInterior_resize_subset`), so a packing of \(n\)-gons of different sizes shrinks to a packing of congruent ones of the smallest circumradius (`MixedNGonPacking.shrink`). The circumradii of congruent packings are exactly the smallest circumradii of mixed packings (`congruent_radii_eq_mixed_min_radii`, `mixed_bound_iff`); examples transfer the \(N=3,4,5,6\) bounds and the \(N=3,4,6\) equality cases. Standard axioms only.
- **\(\mathrm{RP}^2\), \(N=1,2,3,4,10\).** Sharp bounds and the stated classifications, in `lean/RP2`, standard axioms only. Uniqueness for \(N=10\) is a paper proof, not formalized.

## Building and checking axioms

With `elan` (`leanprover/lean4:v4.35.0-rc2`) on `PATH`:

```bash
cd lean
lake exe cache get
lake build
bash ../docs/print_axioms.sh
# Windows:  pwsh -File ..\docs\print_axioms.ps1
```

Prefer `docs/print_axioms.sh` over an ad hoc `#print axioms` session: the script checks 183 theorems (199 after the N = 5 sources are restored and their checker libraries built) and exits 0 only when each uses at most `propext`, `Classical.choice`, and `Quot.sound`. Do not run `lake update` unless you intend to change the Mathlib pin in `lake-manifest.json`.

The \(N=5\) `native_decide` proof is not in the default build. Because the \(N=5\) proof uses `native_decide`, it is outside the Palomar comparison (Palomar's Comparator permits only `propext`, `Classical.choice`, and `Quot.sound`). Palomar also requires every `.lean` file in a submitted repository to use Lean's module system, and the \(N=5\) sources do not, so they are stored as `.lean1` files with unchanged contents. Run `bash scripts/restore_n5.sh` (Windows: `.\scripts\restore_n5.ps1`) to rename them back to `.lean` before building anything \(N=5\); `scripts/restore_n5.sh --undo` reverses it.

```bash
bash scripts/restore_n5.sh      # from the repository root
cd lean && lake build N5NativeProof
```

On 21 November 2026, `leanchecker -v --fresh N5Native.FullR1.N5` replayed the cell import tree and the theorems `n5` and `n5_unique` through the kernel on one machine. The replay accepts each `native_decide` step as an axiom and does not re-execute the compiled checks; see `../n5native/results/lean4checker.txt`. On 22 November 2026, `leanchecker -v --fresh N5Native.Optimal` replayed the optimality module and its import tree, including `n5_optimal`, `n5_no_packing_below`, `n5_nonempty_iff` and `n5_hRed`, on a second machine (exit 0), with the same treatment of `native_decide`.

## Libraries

The default `lake build` covers `SphereTriangles` (including `N3Saddles`, `N19`, `N19Local`, and the square modules), `RP2`, `NGonN3`, `PentagonN3`, and the Comparator files `Challenge` / `Solution`, `ChallengeNGon` / `SolutionNGon`, and `ChallengeN19Beats` (the Palomar N=19 Challenge; `ChallengeN19`, `SolutionN19`, and `SolutionN19Beats` are not default targets, because the Solutions import `N19Opt` and the full-collar Challenge is an offline check only). Every `.lean` file in the repository uses Lean's module system. The N = 5 libraries `N5Pilot`, `N5Comp`, `N5Far`, `N5F64`, `N5NativeCode`, `N5NativeSound`, `N5NativeProof`, and `N5NativeTools` are not default targets and need `scripts/restore_n5.sh` first; the full `N=5` proof is `N5NativeProof`. `N19Opt` (the \(N=19\) collar theorems) is also not a default target: its three families of 64 branch modules need about 4 GB, up to 9 GB, and about 10 GB of RAM each (the `Kz/C` modules 5–10 minutes each), so build it with `../scripts/build_n19opt.sh`.
