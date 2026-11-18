# Checking the Lean proofs

The project in `lean/` is the Lean 4 tree from the authors' development repository, copied without edits to the proof files. It is the package `sphere-triangles`. There is no separate Lean development for squares: `SphereTriangles/SquaresN3.lean` is the \(N=3\) squares proof.

## Versions

| Piece | Pin |
|---|---|
| Toolchain file `lean/lean-toolchain` | `leanprover/lean4:v4.35.0-rc2` |
| Lean | `4.35.0-rc2` |
| Mathlib | git tag `v4.35.0-rc2`, revision `065356127b1dc0016f66b7283ce0ce2c4055aa55` in `lean/lake-manifest.json` |
| Lake | shipped with that toolchain |

## Build

```bash
cd lean
lake exe cache get   # Mathlib oleans; needs network the first time
lake build
```

`lake exe cache get` in this environment reported `Completed successfully!` (5685 cached files). `lake build` then printed `Build completed successfully` and exited 0. The log also contains linter warnings: unused variables in several modules, a deprecation of `Real.pi_gt_3141592` in `SphereTriangles/FarShift.lean`, and an informational `Try this: ring_nf` in `N8Octahedron.lean`. Those warnings do not fail the build. This is not a warning-free build.

## Sorry, admit, axiom

A search of `lean/**/*.lean` for the tokens `sorry` and `admit` finds them only inside comments (the phrase "zero `sorry`s" in docstrings, and comments about a future `native_decide` checker). There is no `axiom` declaration. The proof files were not edited.

`native_decide` occurs in 24 files. The one that the main \(N=5\) file actually mentions is the toy AC-3 example in `SphereTriangles/GlobalCertificate.lean` (`example_ac3_certificate_verified`, `example_ac3_infeasible`). The files under `SphereTriangles/Certs/`, `EtaTest/`, and `FarEtaCert.lean` are partial attempts to import search data. They are built, because `lakefile.lean` globs every module under `SphereTriangles`. They do not discharge `hRed`.

```bash
# comments included; inspect hits by hand
grep -n -E 'sorry|admit|^axiom ' -r lean --include='*.lean'
```

## Axiom check

`docs/print_axioms.sh` runs `#print axioms` on the declarations in the table below. The PowerShell script `docs/print_axioms.ps1` sends the same Lean text to `lake env lean --stdin`. From the repository root, after `lake build` in `lean/`:

```powershell
pwsh -File docs/print_axioms.ps1
```

Both scripts were run in this environment after `lake build` of the imported modules. `docs/print_axioms.sh` exited 0. `pwsh -File docs/print_axioms.ps1` (PowerShell 7.4.6) exited 0 and printed the same lines, followed by one extra blank line. The bash output was exactly:

```
'SphereTriangles.n5_existence_at_optimal_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n5_sharp_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n5_uniqueness_at_optimal_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n5_equilateral_spherical_triangles_sharp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SphereTriangles.local_uniqueness_from_positivstellensatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n3_packing_cos_edge_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n4_packing_cos_edge_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n3_n4_sharp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n3_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.classI_not_map_classII' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n3_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.n4_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.n8_packing_cos_edge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.n8_sharp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.n8_not_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.n8_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.octant_det_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.edgeNormal_eq_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.closedCone_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.vertex_not_mem_openCone' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.pullTri_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.N8.pull_octant_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.SquaresN3.n3_squares_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.SquaresN3.n3_squares_equality_centres' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.SquaresN3.n3_squares_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.SquaresN3.n3_squares_forced_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'SphereTriangles.example_ac3_certificate_verified' depends on axioms: [propext, Lean.ofReduceBool, Quot.sound]
'SphereTriangles.example_ac3_infeasible' depends on axioms: [propext, Lean.ofReduceBool, Quot.sound]
```

`Lean.ofReduceBool` is the axiom introduced by `native_decide`. It appears on the toy AC-3 example and not on the packing theorems above. `Classical.choice` is the usual classical axiom; it is not a custom geometric axiom.

The conditional \(N=5\) theorems depend only on those three standard axioms **and** on their hypothesis `hRed`. `#print axioms` does not list hypotheses. `hRed` is still an assumption. The fields `far_boxes_verified` and `peel_boxes_verified` on `GlobalBranchAndBoundCertificate` are default natural numbers in a structure, not theorems.

## Theorem index

| Statement | Lean name | File | Status |
|---|---|---|---|
| \(N=5\) packing exists at \(\cos a=-1/8\) | `n5_existence_at_optimal_angle` | `SphereTriangles/Theorem.lean` | unconditional |
| \(N=5\) local uniqueness from the Positivstellensatz inequalities | `local_uniqueness_from_positivstellensatz` | `SphereTriangles/LocalCertificate.lean` | unconditional (about the cube, not about every packing) |
| \(N=5\) no packing with \(\cos a<-1/8\) | `n5_sharp_upper_bound` | `SphereTriangles/Theorem.lean` | modulo `hRed : GlobalToLocalReduction` |
| \(N=5\) uniqueness at \(\cos a=-1/8\) | `n5_uniqueness_at_optimal_angle` | `SphereTriangles/Theorem.lean` | modulo `hRed` |
| \(N=5\) existence, bound, and uniqueness together | `n5_equilateral_spherical_triangles_sharp_bound` | `SphereTriangles/Theorem.lean` | modulo `hRed` |
| The Python search checked 13,235,121 boxes | — | — | not in Lean. Those counts are defaults on `GlobalBranchAndBoundCertificate` and a summary in `results/n5/n5_far.json` |
| \(N=3\) triangles, \(\cos a\ge -1/3\) | `n3_packing_cos_edge_ge` | `SphereTriangles/SeparationBound.lean` | unconditional |
| \(N=4\) triangles, \(\cos a\ge -1/3\) | `n4_packing_cos_edge_ge` | `SphereTriangles/SeparationBound.lean` | unconditional (no Girard hypothesis) |
| \(N=3\) and \(N=4\) bound and attainment | `n3_n4_sharp_bound` | `SphereTriangles/SeparationBound.lean` | unconditional |
| \(N=3\) classification | `n3_classification` | `SphereTriangles/N3Classify.lean` | unconditional |
| Class I is not the image of Class II | `classI_not_map_classII` | `SphereTriangles/N3Distinct.lean` | unconditional |
| \(N=3\) rigidity given separators and poles | `n3_rigidity` | `SphereTriangles/N3Rigidity.lean` | unconditional |
| \(N=4\) uniqueness | `n4_uniqueness` | `SphereTriangles/N4Unique.lean` | unconditional |
| \(N=2\) triangles, edge cosine \(\ge -1/2\) | `equilateral_edge_cos_ge_neg_half` | `SphereTriangles/TrianglesN2.lean` | unconditional |
| \(N=2\) triangles, nondegenerate edge cosine \(> -1/2\) | `n2_nondegenerate_edge_cos_gt` | `SphereTriangles/TrianglesN2.lean` | unconditional |
| \(N=2\) triangles, disjoint hemispheres iff opposite poles | `n2_hemispheres_disjoint_iff` | `SphereTriangles/TrianglesN2.lean` | unconditional. Does not construct a rotation of an arbitrary pole |
| \(N=2\) triangles, angle cosine \(-1\) reading and coordinate attainment | `n2_triangles_hemispheres`, `n2_angle_cos_iff_edge`, `n2_circum_sq_at_angle_pi` | `SphereTriangles/TrianglesN2.lean` | unconditional. \(180^\circ\) is the angle, and \(\cos^2 R=0\) |
| \(N=2\) squares, hemisphere interior and antipodal centers | `SquaresN2.n2_hemisphere_interior`, `n2_squares_antipodal`, `n2_squares_attained`, `n2_cos_sq_zero_iff` | `SphereTriangles/SquaresN2.lean` | unconditional. Does not construct a rotation of an arbitrary center |
| \(N=19\) triangles: 19 congruent equilateral triangles with edge cosine \(37618800/84254041<1/\sqrt5\) (\(\theta>72^\circ\)) and pairwise disjoint interiors, so the icosahedron minus a face is not optimal | `N19.n19_exists` (also `tri_equi`, `tri_disjoint`, `cN19_lt_cIco`) | `SphereTriangles/N19.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Integer facts by `decide +kernel` (no `native_decide`). `lake build SphereTriangles.N19` |
| \(N=5\) squares, five unit vectors in \(\mathbb R^3\) cannot have all pairwise inner products negative | `SquaresN5.no_five_pairwise_neg` | `SphereTriangles/SquaresN5.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| \(N=5\) squares, \(\cos^2 R\ge 1/3\), attained by the cube minus one face | `SquaresN5.n5_squares_bound`, `n5_squares_attained`, `n5_squares_sharp` | `SphereTriangles/SquaresN5.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Uniqueness is a paper proof only. `lake build SphereTriangles.SquaresN5` |
| \(N=6\) squares, \(\cos^2 R\ge 1/3\) | `SquaresN6.n6_squares_bound` | `SphereTriangles/SquaresN6.lean` | unconditional. `lake build SphereTriangles.SquaresN6` |
| \(N=6\) squares, the cube attains \(\cos^2 R=1/3\) | `SquaresN6.n6_squares_attained` | `SphereTriangles/SquaresN6.lean` | unconditional |
| \(N=6\) squares, at \(\cos^2 R=1/3\) every packing is the cube in some orthonormal frame | `SquaresN6.n6_squares_cube` | `SphereTriangles/SquaresN6Unique.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| \(N=6\) squares, uniqueness: two optimal packings differ by an orthogonal map and a relabelling | `SquaresN6.n6_squares_unique` | `SphereTriangles/SquaresN6Unique.lean` | unconditional. The map is \(x\mapsto\sum_k (u_k\cdot x)\,v_k\). If its determinant is \(-1\), reversing one target basis vector makes it a rotation and leaves the cube unchanged. That sign flip is not a separate declaration |
| \(N=2\), older packing at edge cosine \(-1/3\) | `n2PackingAt120` | `SphereTriangles/N3Optimal.lean` | a packing at \(120^\circ\), not the hemisphere theorem. `girard_area_bound_n2` assumes the area inequality |
| \(N=8\), edge cosine \(\ge 0\) | `N8.n8_packing_cos_edge_nonneg` | `SphereTriangles/N8Octahedron.lean` | unconditional |
| \(N=8\) bound and attainment | `N8.n8_sharp_bound` | `SphereTriangles/N8Attain.lean` | unconditional |
| \(N=8\) not unique | `N8.n8_not_unique` | `SphereTriangles/N8Twist.lean` | unconditional |
| \(N=8\) cones cover \(\mathbb{R}^3\) at cosine 0 | `N8.n8_cover` | `SphereTriangles/N8Cover.lean` | unconditional |
| \(N=8\) octant determinant and edge normals | `N8.octant_det_eq_one`, `N8.edgeNormal_eq_vertex` | `SphereTriangles/N8Classification.lean` | unconditional |
| \(N=8\) a vertex lies in no open octant | `N8.vertex_not_mem_openCone` | `SphereTriangles/N8Classification.lean` | unconditional |
| \(N=8\) orthogonal pullback of an octant packing | `N8.pullTri_disjoint`, `N8.pull_octant_vertex` | `SphereTriangles/N8ClassProof.lean` | unconditional |
| \(N=8\) classification as a twisted octahedron | `N8.n8_classification`, `N8.n8_corner_to_corner_octahedron` | `docs/N8_CLASSIFICATION.md` | Lean theorems. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| \(N=3\) squares, \(\cos^2 R\ge 1/7\) | `SquaresN3.n3_squares_bound` | `SphereTriangles/SquaresN3.lean` | unconditional |
| \(N=3\) squares, centers at equality | `SquaresN3.n3_squares_equality_centres` | `SphereTriangles/SquaresN3.lean` | unconditional |
| \(N=3\) squares, prism attains the bound | `SquaresN3.n3_squares_attained` | `SphereTriangles/SquaresN3.lean` | unconditional |
| \(N=3\) squares, spin forced by the neighbouring cap | `SquaresN3.n3_squares_forced_axis` | `SphereTriangles/SquaresN3Spin.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| \(N=4\) squares, \(R^*\le R_{\mathrm{opt}}<\mathrm{fl}(R^*)+0.01\) | — | — | not in Lean. Interval search in `results/squares/` |
| Toy AC-3 certificate | `example_ac3_certificate_verified` | `SphereTriangles/GlobalCertificate.lean` | proved by `native_decide`; axioms include `Lean.ofReduceBool` |

Names are in the namespace `SphereTriangles` unless the table already shows `N8.`, `SquaresN3.`, `SquaresN2.`, or `SquaresN6.`.

The \(N=2\) theorems, `SquaresN6.n6_squares_bound`, `n6_squares_attained`, `six_frame`, `spin_forced`, `n6_squares_cube`, and `n6_squares_unique` were checked with `#print axioms` after `lake build SphereTriangles.SquaresN6Unique`. Each depends on `propext`, `Classical.choice`, and `Quot.sound`. The full `docs/print_axioms.sh` list also imports older modules; in this environment `SphereTriangles.Theorem.olean` was not already built, so that full script was not re-run to completion. The new names are included in both axiom scripts.

## Regular polygons: `NGonN3` and `PentagonN3`

Two more libraries in the same Lake project, added 13 November 2026. Both build with the project toolchain (`v4.35.0-rc2`) and the same Mathlib pin, use the module system, and have no `sorry`, `admit`, `native_decide`, or `axiom` declaration. Every theorem below depends only on `propext`, `Classical.choice`, and `Quot.sound` (`docs/print_axioms.sh`, run on 13 November 2026 after a clean `lake build` of the whole project: 115 declarations, all with exactly those three axioms except the two toy AC-3 examples, which also use the `native_decide` axiom).

A regular spherical `n`-gon of circumradius `R` is given by an orthonormal positively oriented frame; its open interior is the set of unit vectors strictly inside every edge plane. A packing is three such `n`-gons with pairwise disjoint open interiors. Congruence is a rotation in SO(3) after relabeling the polygons and cyclically relabeling vertices. The bound is stated for `0 < R < π/2`.

| Statement | Lean name | File | Status |
|---|---|---|---|
| \(n\ge3\): \(\tan R^*(n)=\sqrt{1-2\cos(2\pi\lfloor n/2\rfloor/n)}/\cos(\pi/n)\); every packing with \(0<R<\pi/2\) has \(R\le R^*(n)\); a packing at \(R^*(n)\) exists; even \(n\): every optimal packing is congruent to the lune packing `modelA`; odd \(n\): every optimal packing is congruent to `modelA` or `modelB`, and these are not congruent | `NGonN3.n3_ngon_packing_theorem` | `NGonN3/Main.lean` | unconditional |
| The same bound, attainment, and classification, with \(R^*(n)\) written out and without the model packings (compared statements) | `NGonN3.ngon_bound`, `ngon_attained`, `ngon_even_unique`, `ngon_odd_two_classes`, `ngon_Rstar_five` | `NGonN3/Statements.lean` | unconditional |
| Bound, separately | `NGonN3.n3_circumradius_le`, `n3_tan_circumradius_le`, `n3_Rstar_isGreatest` | `NGonN3/Bound.lean`, `Construction.lean` | unconditional |
| Even \(n\): centers pairwise at inner product \(-1/2\) on a great circle; inradius \(60^\circ\) | `NGonN3.n3_even_centers`, `inradius_Rstar_even` | `NGonN3/Uniqueness.lean`, `Rstar.lean` | unconditional |
| Odd \(n\): center inner products \((3z^2-1)/2\) (class A) and \(-(1+z^2)/2\) (class B), \(z\ne0\); inradius below \(60^\circ\) | `NGonN3.n3_odd_optimal_center_dots`, `inradius_Rstar_odd_lt` | `NGonN3/Uniqueness.lean`, `Rstar.lean` | unconditional |
| \(n=3,4,5,6\): \(R^*=\arccos(1/3)\), \(\arccos(1/\sqrt7)\), \(\arctan 2\), \(\arctan 2\); two, one, two, one classes | `NGonN3.Rstar_three_arccos`, `Rstar_four_arccos`, `Rstar_five`, `Rstar_six`, `n3_three_classes`, `n3_four_unique`, `n3_five_classes`, `n3_six_unique` | `NGonN3/Special.lean` | unconditional |
| Three pentagons: \(R\le\arctan 2\) for \(0<R<\pi/2\), attained | `PentagonN3.n3_regular_pentagon_circumradius_le`, `n3_regular_pentagon_existence`, `n3_regular_pentagon_sharp` | `PentagonN3/LuneBound.lean`, `Icosahedron.lean` | unconditional |
| Three pentagons at \(\arctan 2\): every packing is congruent to the icosahedral packing or the mixed packing; the two are not congruent; centers pairwise at \(-1/\sqrt5\) force the icosahedral packing | `PentagonN3.n3_equality_classification`, `mixedPacking_not_congruent_icosahedral`, `n3_equality_not_unique`, `n3_equality_unique_of_center_dots` | `PentagonN3/Uniqueness.lean` | unconditional |
| The two \(C_3\) descriptions of the icosahedral packing are the same configuration | `PentagonN3.c3_descriptions_same` | `PentagonN3/C3Equivalence.lean` | unconditional |

`PentagonN3` is an independent, earlier formalization of the case \(n=5\), with explicit icosahedral frames; `NGonN3` covers every \(n\ge3\) and includes \(n=5\). The full lists of checked names are in `docs/print_axioms.sh` (41 for `NGonN3`, 24 for `PentagonN3`).

### Comparator configurations

There are two Challenge/Solution pairs:

- `lean/comparator.json`: `Challenge` / `Solution`, the triangle and square theorems (unchanged).
- `lean/comparator_ngon.json`: `ChallengeNGon` / `SolutionNGon`, the five `NGonN3.ngon_*` theorems. `ChallengeNGon.lean` imports only Mathlib, restates the definitions it needs (vectors, frames, regular `n`-gons, packings, congruence) with the same names and bodies as the library, and writes \(R^*(n)\) out explicitly.

The polygon statements are in a separate configuration because one Lean module cannot reproduce the names of the auxiliary proof terms (`dot._proof_1` and the like) that the library generates in several modules; Comparator would see different definitions. Each configuration is one Palomar entry. Comparator itself was not run here. A structural check written for this repository (it loads the Challenge and the Solution environments separately and compares the types of the compared theorems and the types and values of every Challenge definition they use) reports 0 mismatches for both configurations: 28 definitions for `comparator_ngon.json` and 132 for `comparator.json`.

## lean4checker and blueprint

`lean4checker` was not run. Building it against Lean 4.14.0 and replaying every Mathlib olean is a separate project, and this environment did not have the checker installed. The kernel check that was run is `lake build` together with `#print axioms`.

`leanblueprint` and Verso are optional ways to present the manuscripts next to the Lean names. They are not required to check the proofs, and this repository does not set them up.
