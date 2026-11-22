# Lean 4 formalization (`SphereTriangles`)

This directory is a Lean 4 formalization (`leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2`) of packing congruent equilateral spherical triangles and congruent regular spherical squares on the unit sphere \(S^2\), together with libraries for three regular spherical \(n\)-gons and for equilateral triangles on \(\mathrm{RP}^2\). The proof files have no `sorry` (except the intentional statement files `Challenge.lean` and `ChallengeNGon.lean`) and no custom `axiom`. `lake build` may still print linter warnings.

A step-by-step guide is [`../VERIFY.md`](../VERIFY.md). The declaration table and the axiom check are in [`../docs/LEAN.md`](../docs/LEAN.md). The public results table is in the [top-level README](../README.md).

## What is proved here

- **Triangles, \(N=2,3,4,8\).** Unconditional Lean theorems (standard axioms only): the sharp bounds, the \(N=3\) classification, \(N=4\) uniqueness, and the \(N=8\) twisted-octahedron classification. Packing-level \(N=3\) saddle theorems are in `SphereTriangles/N3Saddles.lean`; contact completeness of the listed tight contacts is a SymPy check, not Lean.
- **Triangles, \(N=5\).** Existence of the \(C_{3h}/K_{2,3}\) packing at edge cosine \(-1/8\) (`n5_existence_at_optimal_angle`) and the local Positivstellensatz certificate are unconditional. The default-build statements `n5_sharp_upper_bound`, `n5_uniqueness_at_optimal_angle`, and `n5_equilateral_spherical_triangles_sharp_bound` assume `hRed : GlobalToLocalReduction`. Global uniqueness, the strict bound, the full theorem `n5_optimal`, and `hRed` itself (`n5_hRed`) are proved, modulo `native_decide`, by the non-default target `N5NativeProof` (`N5Native/FullR1/N5.lean`, `N5Native/Optimal.lean`). See [`../n5native/README.md`](../n5native/README.md). The shrinking argument (`N5Shrink.lean`, `N5Optimal.lean`) uses only the standard axioms. The angle \(\arccos(-1/7)=2\arctan(2/\sqrt{3})\) is the angle of the existing packing; in the default build it is not an unconditional Lean upper bound.
- **Triangles, \(N=19\).** `N19.n19_exists` exhibits a packing with edge cosine strictly below \(1/\sqrt{5}\). `N19Local.ico19_not_locally_optimal` shows that the icosahedron minus a face is not a local maximum. Both use `decide +kernel` and only the standard axioms.
- **Squares, \(N=2,3,5,6\).** Unconditional Lean theorems: the \(N=3\) bound, attainment, centers, and forced axis; the \(N=5\) bound and attainment (uniqueness is a paper proof); the \(N=6\) cube, unique up to an orthogonal map.
- **Three regular \(n\)-gons (\(n\ge 3\)) and three pentagons.** `NGonN3.n3_ngon_packing_theorem` and `PentagonN3.n3_regular_pentagon_sharp`, standard axioms only.
- **\(\mathrm{RP}^2\), \(N=1,2,3,4,10\).** Sharp bounds and the stated classifications, in `lean/RP2`, standard axioms only. Uniqueness for \(N=10\) is not formalized.

## Building and checking axioms

With `elan` (`leanprover/lean4:v4.35.0-rc2`) on `PATH`:

```bash
cd lean
lake exe cache get
lake build
bash ../docs/print_axioms.sh
# Windows:  pwsh -File ..\docs\print_axioms.ps1
```

Prefer `docs/print_axioms.sh` over an ad hoc `#print axioms` session: the script checks 181 theorems and exits 0 only when each uses at most `propext`, `Classical.choice`, and `Quot.sound`. Do not run `lake update` unless you intend to change the Mathlib pin in `lake-manifest.json`.

The \(N=5\) `native_decide` proof is not in the default build:

```bash
cd lean && lake build N5NativeProof
```

On 21 November 2026, `leanchecker -v --fresh N5Native.FullR1.N5` replayed the cell import tree and the theorems `n5` and `n5_unique` through the kernel on one machine. The replay accepts each `native_decide` step as an axiom and does not re-execute the compiled checks; see `../n5native/results/lean4checker.txt`. On 22 November 2026, `leanchecker -v --fresh N5Native.Optimal` replayed the optimality module and its import tree, including `n5_optimal`, `n5_no_packing_below`, `n5_nonempty_iff` and `n5_hRed`, on a second machine (exit 0), with the same treatment of `native_decide`.

## Libraries

The default `lake build` covers `SphereTriangles` (including `N3Saddles`, `N19`, `N19Local`, and the square modules), `RP2`, `NGonN3`, `PentagonN3`, `N5Comp`, `N5Far`, `N5F64`, `N5NativeSound`, the `N5Pilot` modules they import, and the Comparator solutions `Solution` / `SolutionNGon`. The full `N=5` proof is the non-default library `N5NativeProof`.
