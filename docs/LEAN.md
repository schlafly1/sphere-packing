# Checking the Lean proofs

A step-by-step guide for readers new to Lean, including the N = 5 proof, is [`VERIFY.md`](../VERIFY.md).

The project in `lean/` is the package `sphere-triangles`. It formalizes packings of congruent equilateral spherical triangles and congruent regular spherical squares (and, in separate libraries, three regular \(n\)-gons and packings on \(\mathrm{RP}^2\)). There is no separate Lean development for squares: `SphereTriangles/SquaresN3.lean` is the \(N=3\) squares proof.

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

In the default build (the libraries `SphereTriangles`, `RP2`, `NGonN3`, `PentagonN3`, `ChallengeAll`, `Challenge`, `ChallengeNGon`, `ChallengeN19Beats`, `Solution`, and `SolutionNGon`) and in the N = 5 sources (`N5Pilot`, `N5Comp`, `N5Far`, `N5F64`, `N5NativeCode`, `N5NativeSound`, `N5NativeProof`, stored as `.lean1` files), `sorry` and `admit` occur only in comments. `Challenge.lean`, `ChallengeNGon.lean`, `ChallengeN19.lean`, and `ChallengeN19Beats.lean` contain `sorry` on purpose: they state the theorems for Comparator, and the matching `Solution*.lean` files prove them. There is no `axiom` declaration.

The non-default library `N19Opt` (the \(N=19\) collar theorems, `programs/n19_local/README.md`) uses Lean's module system and contains no `sorry`, `admit`, or `native_decide`. It is not a default target because it has three families of 64 heavy branch modules (about 4 GB, up to 9 GB, and about 10 GB of RAM each; the 64 `Kz/C` modules take 5–10 minutes each); build it with `scripts/build_n19opt.sh`.

`native_decide` does not occur in the default build except in comments. It is used only by the N = 5 proof, in the non-default library `N5NativeProof`: `N5Native/RootData.lean` (`r0_ok`) and the 600 generated cell modules `N5Native/FullR1/C*.lean`, `G*.lean`. See [`../n5native/README.md`](../n5native/README.md). The earlier pilot library `Experimental` was removed on 21 November 2026 ([`HISTORY.md`](HISTORY.md)).

**Why the N = 5 sources are `.lean1` files.** Because the N = 5 proof uses `native_decide`, it is outside the Palomar comparison (Palomar's Comparator permits only `propext`, `Classical.choice`, and `Quot.sound`). Palomar also requires every `.lean` file in a submitted repository to use Lean's module system, and the N = 5 sources do not, so they are stored as `.lean1` files with unchanged contents. Run `bash scripts/restore_n5.sh` (Windows: `.\scripts\restore_n5.ps1`) to rename them back to `.lean` before building anything N = 5; `scripts/restore_n5.sh --undo` reverses it. File paths for N = 5 in this document are the restored `.lean` names.

```bash
# comments included; inspect hits by hand
grep -n -E 'sorry|admit|^axiom ' -r lean --include='*.lean' --include='*.lean1'
```

## Axiom check

`docs/print_axioms.sh` runs `#print axioms` on the declarations in the table below. The PowerShell script `docs/print_axioms.ps1` sends the same Lean text to `lake env lean --stdin`. From the repository root, after `lake build` in `lean/`:

```powershell
pwsh -File docs/print_axioms.ps1
```

Both scripts print one line per theorem and then check them. On 21 November 2026, after a full `lake build` of the default targets (which then included the N = 5 checker libraries), `docs/print_axioms.sh` exited 0 and ended with

```
AXIOM CHECK OK: 181 theorems, each uses at most propext, Classical.choice, Quot.sound
```

On 22 November 2026, after the N = 5 sources were renamed to `.lean1` and the default build no longer included the N = 5 checker libraries, a full `lake build` (9,075 jobs) followed by `docs/print_axioms.sh` exited 0 and ended with `AXIOM CHECK OK: 165 theorems, each uses at most propext, Classical.choice, Quot.sound`. Later that day, after the theorems in `NGonN3/Many` were added, `lake build` (9,083 jobs) and the script ended with `AXIOM CHECK OK: 183 theorems, each uses at most propext, Classical.choice, Quot.sound`.

The 199 names are the ones in the scripts; 183 of them are in the default build, and the other 16 (the N = 5 checker theorems) are checked only after `scripts/restore_n5.sh` and `lake build N5Comp N5Far N5F64 N5NativeSound`. They include the theorems in the tables below, the RP² theorems (`SphereTriangles.RP2.*`), and the soundness theorems of the N = 5 checkers (`N5Far.farSearchClaimRoot_of_chk`, `N5F64.farSearchClaimRoot_of_chk`, `N5Native.gc_sound`, `genAndChk_acc`, `gc2_sound`, `genAndChk2_acc`, …). The script runs Lean twice; the second run, skipped while the N = 5 sources are `.lean1` files, imports the N = 5 checker libraries, which use the `SphereTriangles` definitions (`N5Pilot/SP/Basic.lean` imports them). The N = 5 theorems `N5Native.FullR1.n5`, `n5_unique`, `n5_no_packing_below`, `n5_optimal`, `n5_hRed`, `n5_main` and `n5_nonempty_iff` are not in the scripts: their axioms include 8,108 `native_decide` axioms, listed in `n5native/results/axioms_n5.txt` and `axioms_optimal.txt`. `Classical.choice` is the usual classical axiom. It is not a custom geometric axiom.

The conditional \(N=5\) theorems in `SphereTriangles` depend only on those three standard axioms **and** on their hypothesis `hRed`. `#print axioms` does not list hypotheses. `N5Native.FullR1.n5_hRed` proves `hRed`, modulo `native_decide`. The fields `far_boxes_verified` and `peel_boxes_verified` on `GlobalBranchAndBoundCertificate` are default natural numbers in a structure, not theorems.

## Theorem index

| Statement | Lean name | File | Status |
|---|---|---|---|
| \(N=5\) packing exists at \(\cos a=-1/8\) | `n5_existence_at_optimal_angle` | `SphereTriangles/Theorem.lean` | unconditional |
| \(N=5\) local uniqueness from the Positivstellensatz inequalities | `local_uniqueness_from_positivstellensatz` | `SphereTriangles/LocalCertificate.lean` | unconditional (about the cube, not about every packing) |
| \(N=5\) no packing with \(\cos a<-1/8\) | `n5_sharp_upper_bound` | `SphereTriangles/Theorem.lean` | modulo `hRed : GlobalToLocalReduction` |
| \(N=5\) uniqueness at \(\cos a=-1/8\) | `n5_uniqueness_at_optimal_angle` | `SphereTriangles/Theorem.lean` | modulo `hRed` |
| \(N=5\) existence, bound, and uniqueness together | `n5_equilateral_spherical_triangles_sharp_bound` | `SphereTriangles/Theorem.lean` | modulo `hRed` |
| \(N=5\) uniqueness at \(\cos a=-1/8\): every packing is congruent to the \(K_{2,3}\) packing `vtx` | `N5Native.FullR1.n5_unique`, `N5Native.FullR1.n5` | `N5Native/FullR1/N5.lean` | modulo `native_decide` (8,108 uses); non-default library `N5NativeProof`; see `n5native/README.md` |
| \(N=5\) shrinking: a packing at edge cosine \(c\) gives one at any \(c'\in(c,1)\) with disjoint closed triangles | `SphereTriangles.N5Shrink.exists_shrink` | `SphereTriangles/N5Shrink.lean` | unconditional |
| \(N=5\) optimality from rigid uniqueness at \(-1/8\) (bound, `CongruentPacking`, `hRed`, feasible range) | `SphereTriangles.N5Opt.no_packing_below`, `congruent_of_rigid`, `globalToLocalReduction_of_rigid`, `sharp_bound_of_rigid`, `nonempty_iff_of_rigid` | `SphereTriangles/N5Optimal.lean` | unconditional (from the hypothesis `RigidUniqueness`) |
| \(N=5\) no packing with \(\cos a<-1/8\); existence, bound and uniqueness together; `hRed`; feasible range \(-1/8\le c<1\) | `N5Native.FullR1.n5_no_packing_below`, `n5_optimal`, `n5_hRed`, `n5_main`, `n5_nonempty_iff` | `N5Native/Optimal.lean` | modulo `native_decide` (8,108 uses); non-default library `N5NativeProof` |
| \(N=5\) checker soundness | `N5Far.farSearchClaimRoot_of_chk`, `N5F64.farSearchClaimRoot_of_chk`, `N5Native.genAndChk_acc`, `N5Native.genAndChk2_acc` | `N5Far/Main.lean`, `N5F64/Proof/Main.lean`, `N5Native/Sound.lean`, `N5Native/Sound2.lean` | unconditional; not in the default build (`.lean1` sources) |
| The Python far search (13,235,121 boxes) | — | — | removed: a pruning cut was unsound (`docs/HISTORY.md`). The box counts on `GlobalBranchAndBoundCertificate` are default values, not theorems |
| \(N=3\) triangles, \(\cos a\ge -1/3\) | `n3_packing_cos_edge_ge` | `SphereTriangles/SeparationBound.lean` | unconditional |
| \(N=4\) triangles, \(\cos a\ge -1/3\) | `n4_packing_cos_edge_ge` | `SphereTriangles/SeparationBound.lean` | unconditional (no Girard hypothesis) |
| \(N=3\) and \(N=4\) bound and attainment | `n3_n4_sharp_bound` | `SphereTriangles/SeparationBound.lean` | unconditional |
| \(N=3\) classification | `n3_classification` | `SphereTriangles/N3Classify.lean` | unconditional |
| Class I is not the image of Class II | `classI_not_map_classII` | `SphereTriangles/N3Distinct.lean` | unconditional |
| \(N=3\) rigidity given separators and poles | `n3_rigidity` | `SphereTriangles/N3Rigidity.lean` | unconditional |
| $N=3$ packing-level saddles (Farkas stationarity, first-order contact derivatives, not-a-local-max/min families) | `saddle1_farkas_no_first_order_increase`, `saddle2_farkas_no_first_order_increase`, `saddle1_linContact_hasDerivAt`, `saddle2_linContact_hasDerivAt`, `saddle1_not_local_max_nearby`, `saddle2_not_local_max_nearby`, `saddle1_not_local_min_family`, `saddle2_not_local_min_family` | `SphereTriangles/N3Saddles.lean` | unconditional, standard axioms. Contact completeness of the listed tight contacts is an exact SymPy check (`programs/n3_saddles/contact_completeness.py`), not a Lean theorem |
| \(N=4\) uniqueness | `n4_uniqueness` | `SphereTriangles/N4Unique.lean` | unconditional |
| \(N=2\) triangles, edge cosine \(\ge -1/2\) | `equilateral_edge_cos_ge_neg_half` | `SphereTriangles/TrianglesN2.lean` | unconditional |
| \(N=2\) triangles, nondegenerate edge cosine \(> -1/2\) | `n2_nondegenerate_edge_cos_gt` | `SphereTriangles/TrianglesN2.lean` | unconditional |
| \(N=2\) triangles, disjoint hemispheres iff opposite poles | `n2_hemispheres_disjoint_iff` | `SphereTriangles/TrianglesN2.lean` | unconditional. Does not construct a rotation of an arbitrary pole |
| \(N=2\) triangles, angle cosine \(-1\) reading and coordinate attainment | `n2_triangles_hemispheres`, `n2_angle_cos_iff_edge`, `n2_circum_sq_at_angle_pi` | `SphereTriangles/TrianglesN2.lean` | unconditional. \(180^\circ\) is the angle, and \(\cos^2 R=0\) |
| \(N=2\) squares, hemisphere interior and antipodal centers | `SquaresN2.n2_hemisphere_interior`, `n2_squares_antipodal`, `n2_squares_attained`, `n2_cos_sq_zero_iff` | `SphereTriangles/SquaresN2.lean` | unconditional. Does not construct a rotation of an arbitrary center |
| \(N=19\) triangles: 19 congruent equilateral triangles with edge cosine \(37618800/84254041<1/\sqrt5\) (\(\theta>72^\circ\)) and pairwise disjoint interiors, so the icosahedron minus a face is not optimal | `N19.n19_exists` (also `tri_equi`, `tri_disjoint`, `cN19_lt_cIco`) | `SphereTriangles/N19.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Integer facts by `decide +kernel` (no `native_decide`). `lake build SphereTriangles.N19` |
| \(N=19\) triangles: the exact near-optimal packing `n19opt_feasible` (edge cosine `cFeas`) beats the icosahedron minus a face: `cFeas` \(<1/\sqrt5\) and its vertex angle exceeds \(72^\circ\) | `N19Opt.n19opt_beats_ico` (also `cFeas_lt_inv_sqrt5`, `theta_feas_gt_72`) | `N19Opt/Beats.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Non-default library `N19Opt` (light: `lake build N19Opt.Beats`) |
| \(N=19\) triangles: the icosahedron minus a face is not a local maximum | `N19Local.ico19_not_locally_optimal`, `N19Local.ico19_family` | `SphereTriangles/N19Local.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Integer facts by `decide +kernel` (no `native_decide`). These two names are in the 181-name `print_axioms.sh` list |
| \(N=19\) triangles, explicit collar (radius \(1.5\cdot10^{-4}\) in Cayley coordinates, gauge \(w_0=0\)) around the best known packing: every packing in it has size \(u\ge u_{\rm Low}\), and an explicit packing in it has \(u=u_{\rm Feas}\), \(0<u_{\rm Feas}-u_{\rm Low}<5\cdot10^{-21}\). An \(\varepsilon\)-bound | `N19Opt.collar_optimum`, `N19Opt.collar_inf` (also `N19Opt.Pl.localMax`, `N19Opt.FC.inNbhd_feas`, `N19Opt.FC.configDisjoint_feas`) | `N19Opt/Collar.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound`. `decide +kernel` only. Non-default library `N19Opt` (about 4 GB of RAM per branch module; build with `scripts/build_n19opt.sh`); not in `print_axioms.sh`. See `programs/n19_local/README.md` |
| \(N=19\) triangles, same collar: localization (every packing of the collar with \(u\le u^\star<u_{\rm Feas}+10^{-24}\) lies within distance \(1.2\cdot10^{-9}\) of the center) and an **isolated strict local maximum within the collar**: there is a packing \(w^*\) of the collar with size \(u^*\), \(u_{\rm Low}\le u^*\le u^\star\), such that every packing of the collar has \(u\ge u^*\), with equality only at \(w=w^*\) (up to the gauge \(w_0=0\)); so every other packing of the collar has \(u>u^*\). Nothing outside the collar; global optimality is conjectural | `N19Opt.Kz.collar_strict_max`, `N19Opt.Kz.collar_isolated` (also `N19Opt.Kz.collar_unique`, `N19Opt.Kz.At.configDisjoint_z`, `N19Opt.Kz.all_ok`, `N19Opt.Sh.collar_localized`) | `N19Opt/Kz/Attained.lean`, `N19Opt/Kz/Attain.lean`, `N19Opt/Kz/AllCerts.lean`, `N19Opt/Sh/Strict.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound`. `decide +kernel` only. Non-default library `N19Opt`: the 64 `Kz/C/B*` modules need about 10 GB of RAM and 5–10 minutes each (spark: 293–330 s, 9 in parallel), the 64 `Sh/Br/S*` up to 9 GB; not in `print_axioms.sh`. See `programs/n19_local/README.md` |
| \(N=5\) squares, five unit vectors in \(\mathbb R^3\) cannot have all pairwise inner products negative | `SquaresN5.no_five_pairwise_neg` | `SphereTriangles/SquaresN5.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| \(N=5\) squares, \(\cos^2 R\ge 1/3\), attained by the cube minus one face | `SquaresN5.n5_squares_bound`, `n5_squares_attained`, `n5_squares_sharp` | `SphereTriangles/SquaresN5.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Uniqueness is a paper proof only. `lake build SphereTriangles.SquaresN5` |
| \(N=6\) squares, \(\cos^2 R\ge 1/3\) | `SquaresN6.n6_squares_bound` | `SphereTriangles/SquaresN6.lean` | unconditional. `lake build SphereTriangles.SquaresN6` |
| \(N=6\) squares, the cube attains \(\cos^2 R=1/3\) | `SquaresN6.n6_squares_attained` | `SphereTriangles/SquaresN6.lean` | unconditional |
| \(N=6\) squares, at \(\cos^2 R=1/3\) every packing is the cube in some orthonormal frame | `SquaresN6.n6_squares_cube` | `SphereTriangles/SquaresN6Unique.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| \(N=6\) squares, uniqueness: two optimal packings differ by an orthogonal map and a relabeling | `SquaresN6.n6_squares_unique` | `SphereTriangles/SquaresN6Unique.lean` | unconditional. The map is \(x\mapsto\sum_k (u_k\cdot x)\,v_k\). If its determinant is \(-1\), reversing one target basis vector makes it a rotation and leaves the cube unchanged. That sign flip is not a separate declaration |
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
| \(N=3\) squares, spin forced by the neighboring cap | `SquaresN3.n3_squares_forced_axis` | `SphereTriangles/SquaresN3Spin.lean` | unconditional. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| \(N=4\) squares, \(R^*\le R_{\mathrm{opt}}<\mathrm{fl}(R^*)+0.01\) | — | — | not in Lean. Interval search in `results/squares/` |

Names are in the namespace `SphereTriangles` unless the table already shows `N8.`, `SquaresN3.`, `SquaresN2.`, `SquaresN6.`, or an `N5…` namespace.

The \(N=2\) theorems, `SquaresN6.n6_squares_bound`, `n6_squares_attained`, `six_frame`, `spin_forced`, `n6_squares_cube`, and `n6_squares_unique` were checked with `#print axioms` after `lake build SphereTriangles.SquaresN6Unique`. Each depends on `propext`, `Classical.choice`, and `Quot.sound`. The full `docs/print_axioms.sh` list was run to completion on 21 November 2026 and reported 179 theorems; it was run again later that day after adding `N19Local.ico19_family` and `ico19_not_locally_optimal`, and reported 181 theorems (see Axiom check).

## Regular polygons: `NGonN3` and `PentagonN3`

Two more libraries in the same Lake project. Both build with the project toolchain (`v4.35.0-rc2`) and the same Mathlib pin, use the module system, and have no `sorry`, `admit`, `native_decide`, or `axiom` declaration. Every theorem below depends only on `propext`, `Classical.choice`, and `Quot.sound` (included in the 199-name `docs/print_axioms.sh` check).

A regular spherical `n`-gon of circumradius `R` is given by an orthonormal positively oriented frame; its open interior is the set of unit vectors strictly inside every edge plane. A packing is three such `n`-gons with pairwise disjoint open interiors. Congruence is a rotation in SO(3) after relabeling the polygons and cyclically relabeling vertices. The bound is stated for `0 < R < π/2`.

| Statement | Lean name | File | Status |
|---|---|---|---|
| \(n\ge3\): \(\tan R^*(n)=\sqrt{1-2\cos(2\pi\lfloor n/2\rfloor/n)}/\cos(\pi/n)\); every packing with \(0<R<\pi/2\) has \(R\le R^*(n)\); a packing at \(R^*(n)\) exists; even \(n\): every optimal packing is congruent to the lune packing `modelA`; odd \(n\): every optimal packing is congruent to `modelA` or `modelB`, and these are not congruent | `NGonN3.n3_ngon_packing_theorem` | `NGonN3/Main.lean` | unconditional |
| The same bound, attainment, and classification, with \(R^*(n)\) written out and without the model packings (compared statements) | `NGonN3.ngon_bound`, `ngon_attained`, `ngon_even_unique`, `ngon_odd_two_classes`, `ngon_Rstar_five` | `NGonN3/Statements.lean` | unconditional |
| Bound, separately | `NGonN3.n3_circumradius_le`, `n3_tan_circumradius_le`, `n3_Rstar_isGreatest` | `NGonN3/Bound.lean`, `Construction.lean` | unconditional |
| Even \(n\): centers pairwise at inner product \(-1/2\) on a great circle; inradius \(60^\circ\) | `NGonN3.n3_even_centers`, `inradius_Rstar_even` | `NGonN3/Uniqueness.lean`, `Rstar.lean` | unconditional |
| Odd \(n\): center inner products \((3z^2-1)/2\) (class A) and \(-(1+z^2)/2\) (class B), \(z\ne0\); inradius below \(60^\circ\) | `NGonN3.n3_odd_optimal_center_dots`, `inradius_Rstar_odd_lt` | `NGonN3/Uniqueness.lean`, `Rstar.lean` | unconditional |
| \(n=3,4,5,6\): \(R^*=\arccos(1/3)\), \(\arccos(1/\sqrt7)\), \(\arctan 2\), \(\arctan 2\); two, one, two, one classes | `NGonN3.Rstar_three_arccos`, `Rstar_four_arccos`, `Rstar_five`, `Rstar_six`, `n3_three_classes`, `n3_four_unique`, `n3_five_classes`, `n3_six_unique` | `NGonN3/Special.lean` | unconditional |
| Two \(n\)-gons, \(n\ge3\): at \(R=\pi/2\) the open \(n\)-gon is the open hemisphere; disjoint ones are antipodal; an antipodal pair is a packing | `NGonN3.two_ngon_hemisphere`, `two_ngon_antipodal`, `two_ngon_attained` | `NGonN3/Many/N2.lean` | unconditional |
| Inscribed cap and center bound: the open \(n\)-gon contains its inscribed cap; disjoint interiors give \((1+c\cdot c')g\le2\cos^2R\); equality forces an edge normal along \(c-c'\); center and one edge normal determine the \(n\)-gon | `NGonN3.RegularNGon.mem_openInterior_of_cap`, `center_dot_bound`, `tangent_normal`, `vertex_eq_of_center_normal`, `congruent_of_tangent` | `NGonN3/Many/Cap.lean`, `Tangent.lean` | unconditional |
| Four \(n\)-gons: \(R\le\arctan(\sqrt2/\cos(\pi/n))\); at equality the centers are pairwise at \(-1/3\); for \(3\mid n\) attained by the tetrahedron faces, and any two optimal packings are congruent | `NGonN3.four_ngon_bound`, `four_ngon_optimal_centers`, `four_ngon_attained`, `four_ngon_unique` | `NGonN3/Many/Cap.lean`, `Centers.lean`, `Attain.lean`, `Unique.lean` | unconditional |
| Five and six \(n\)-gons: \(R\le\arctan(1/\cos(\pi/n))\); \(N=6\) at equality: centers \(\pm\) an orthonormal basis; for \(4\mid n\): six attained by the cube and unique, five attained by the cube minus a face | `NGonN3.five_ngon_bound`, `six_ngon_bound`, `six_ngon_optimal_centers`, `five_ngon_attained`, `six_ngon_attained`, `six_ngon_unique` | `NGonN3/Many/Cap.lean`, `Centers.lean`, `Cube.lean`, `Unique.lean` | unconditional |
| Three pentagons: \(R\le\arctan 2\) for \(0<R<\pi/2\), attained | `PentagonN3.n3_regular_pentagon_circumradius_le`, `n3_regular_pentagon_existence`, `n3_regular_pentagon_sharp` | `PentagonN3/LuneBound.lean`, `Icosahedron.lean` | unconditional |
| Three pentagons at \(\arctan 2\): every packing is congruent to the icosahedral packing or the mixed packing; the two are not congruent; centers pairwise at \(-1/\sqrt5\) force the icosahedral packing | `PentagonN3.n3_equality_classification`, `mixedPacking_not_congruent_icosahedral`, `n3_equality_not_unique`, `n3_equality_unique_of_center_dots` | `PentagonN3/Uniqueness.lean` | unconditional |
| The two \(C_3\) descriptions of the icosahedral packing are the same configuration | `PentagonN3.c3_descriptions_same` | `PentagonN3/C3Equivalence.lean` | unconditional |

`PentagonN3` is an independent, earlier formalization of the case \(n=5\), with explicit icosahedral frames; `NGonN3` covers every \(n\ge3\) and includes \(n=5\). The full lists of checked names are in `docs/print_axioms.sh` (64 for `NGonN3`, including 18 for `NGonN3/Many`, 24 for `PentagonN3`).

### Comparator configurations

The Palomar entry is `lean/comparator_all.json`; the other configurations are offline checks.

- `lean/comparator_all.json` (**the Palomar entry**): `ChallengeAll` / `SolutionAll`, 70 theorems with only the standard axioms. They are the 27 theorems of `comparator.json`, the 18 of `comparator_ngon.json`, `N19Opt.n19opt_beats_ico`, and 24 more: `n2_angle_cos_iff_edge` and `n2_circum_sq_at_angle_pi` (triangles, \(N=2\)); `SquaresN5.n5_squares_sharp`; the twelve \(\mathrm{RP}^2\) theorems `RP2.rp2_n1`, `rp2_n1_degenerate`, `rp2_n2_sharp_bound`, `rp2_cos_nonneg_of_two_le`, `rp2_n2_classification`, `rp2_n3_sharp_bound`, `rp2_n3_classification`, `rp2_n3_types_exclusive`, `rp2_n3_types_exist`, `rp2_n4_sharp_bound`, `rp2_n4_octahedron`, `rp2_n10_sharp_bound`; `N19.n19_exists` and `N19Local.ico19_not_locally_optimal`; and the seven mixed-size theorems `NGonN3.congruent_radii_eq_mixed_min_radii`, `mixed_bound_iff`, `mixed_four_ngon_bound`, `mixed_five_ngon_bound`, `mixed_six_ngon_bound`, `mixed_four_ngon_centers`, `mixed_six_ngon_centers`. `ChallengeAll.lean` (949 lines, 61,379 bytes) imports only Mathlib and restates every definition it uses with the library's names, namespaces, and bodies. `ChallengeAll` is a default Lake target; `SolutionAll` is not, but it imports only light modules (including `N19Opt.Beats`). **Left out, with reasons:** the global \(N=5\) theorems (`N5Native.FullR1.n5_optimal` and the rest; the proof uses `native_decide`, which Palomar does not permit); the full \(N=19\) collar theorems of `comparator_n19.json` (a 16 CPU / 32 GiB build is OOM-killed and the kernel replay takes 6.6 h); the \(N=3\) saddle theorems (`N3Saddles`; their statements need large explicit configurations and they rely on a SymPy completeness check); `PentagonN3` (an earlier formalization of the case \(n=5\) of the compared \(n\)-gon theorem); `N19Local.ico19_family`, `NGonN3.mixed_three_ngon_bound`, and `mixed_three_ngon_equality` (their statements use further library definitions; the first is subsumed by `ico19_not_locally_optimal`, the others by `mixed_bound_iff` with `ngon_bound`); and supporting lemmas.
- `lean/comparator.json` (offline): `Challenge` / `Solution`, the triangle and square theorems.
- `lean/comparator_ngon.json` (offline): `ChallengeNGon` / `SolutionNGon`, 18 theorems: the five `NGonN3.ngon_*` theorems on three \(n\)-gons and, since 22 November 2026, the 13 theorems `two_ngon_*`, `four_ngon_*`, `five_ngon_*`, `six_ngon_*` on two, four, five, and six \(n\)-gons. `ChallengeNGon.lean` imports only Mathlib, restates the definitions it needs (vectors, frames, regular `n`-gons, packings, congruence) with the same names and bodies as the library, and writes \(R^*(n)\) out explicitly.
- `lean/comparator_n19_beats.json` (offline; its theorem is also in `comparator_all.json`): `ChallengeN19Beats` / `SolutionN19Beats`, the single theorem `N19Opt.n19opt_beats_ico`. `ChallengeN19Beats` is a default Lake target and imports only Mathlib. `SolutionN19Beats` is not a default target; it re-exports the light module `N19Opt.Beats`.
- `lean/comparator_n19.json` (offline Lean check, not a Palomar entry): `ChallengeN19` / `SolutionN19`, six theorems: `N19Opt.n19opt_beats_ico`, `collar_optimum`, `collar_inf`, `Kz.collar_strict_max`, `Kz.collar_isolated`, and `Sh.collar_localized`. `ChallengeN19.lean` imports only Mathlib and restates the collar data (`InNbhd`, `ConfigDisjoint`, `what`, `uLow`, `uStar`, `uFeas`, `wF`, `cFeas`, and so on) with the same names, namespaces, and bodies as the library. Neither `ChallengeN19` nor `SolutionN19` is a default Lake target, so a default Palomar `lake build` cannot pull in the heavy `N19Opt` library. `collar_unique` is not compared: its type uses the technical `Constraints` predicate rather than `ConfigDisjoint`.

Comparator compares the types of the compared theorems and the definitions they use. The library generates auxiliary proof terms (`dot._proof_1` and the like) separately in each module, and one statement file would otherwise reuse a single such lemma for all of them. `ChallengeAll.lean` therefore declares the library's lemma names explicitly (`NGonN3.dot._proof_1`, `NGonN3.theta._proof_1`, `RP2.neg._proof_1`–`_proof_3`, `RP2.VertexEdge._proof_1`, `RP2.IsHybrid._proof_1`, `RP2.rI._proof_1`, `N19Local.icoUnit._proof_1`) and writes the affected numerals as explicit `@OfNat` terms, keeping the source text as `-- Readable body:` comments, as `ChallengeN19.lean` does. A script comparing the `pp.all` types and values of all 543 declarations of `ChallengeAll` with those in `SolutionAll` found no differences except private macro and `match` helpers that Comparator does not compare.

**Comparator runs (22 November 2026).** Comparator is built into Lake in Lean 4.35 as `lake comparator`; the toolchain `v4.35.0-rc2` also ships `leanexport` and the external kernels `nanoda_bin`, `lean4lean`, `con-leche`, `con-ron`, and `leanchecker-paranoid`. On an x86-64 Linux machine with the bubblewrap sandbox (`bwrap` 0.12.0), from `lean/` at the commit that renamed the N = 5 sources to `.lean1`:

| Command | `comparator.json` | `comparator_ngon.json` |
|---|---|---|
| `lake comparator --config <file>` (Lean kernel) | accepted, 63 s | accepted, 42 s |
| the same configuration plus `"enable_nanoda": true` (what Palomar runs; `nanoda_bin` from the toolchain's `bin/` on `PATH`) | nanoda and Lean kernel accept, 75 s | nanoda and Lean kernel accept, 41 s |
| `lake comparator --paranoid --config <file>` | Lean paranoid kernel, lean4lean, nanoda, con-leche, con-ron, and the Lean kernel all accept, 191 s | all six accept, 157 s |

After the 13 theorems on two, four, five, and six \(n\)-gons were added (later on 22 November 2026, same machine), the runs were repeated: `comparator.json` with `"enable_nanoda": true`, nanoda and Lean kernel accept, 71 s; `comparator_ngon.json` (now 18 theorems) with `"enable_nanoda": true`, nanoda and Lean kernel accept, 49 s; `lake comparator --paranoid --config comparator_ngon.json`, all six kernels accept, 122 s. The table above is from the earlier commit.

Each run ended with `Your solution is okay!` and exit code 0. The committed configurations do not set `enable_nanoda`, because Palomar ignores that key and always runs NanoDa. To reproduce, see the setup below.

**Comparator runs for N=19 (26–27 November 2026).** On spark (aarch64 Linux, Lean 4.35.0-rc2). `bwrap` cannot set up a uid map on that host (`apparmor_restrict_unprivileged_userns=1`), so these runs used Lake's `--inadvisably-no-sandbox`; Palomar will sandbox itself. Separate the claims as follows:

- **Earlier N=19 entry (now an offline subset of `comparator_all.json`):** `comparator_n19_beats.json` was accepted by the Lean kernel (18.73 s, peak 2.50 GiB) and by `--paranoid` (51.27 s, peak 2.50 GiB: Lean paranoid, lean4lean, nanoda, con-leche, con-ron, and the Lean default kernel). A Palomar-like clean build of `SolutionN19Beats` under 16 CPUs and 32 GiB finished in 11.80 s with a cgroup peak of 898 MiB.
- **Offline Lean-checked (not a Palomar entry):** after a Challenge-only fix so ChallengeN19 no longer reuses auto-generated `_proof_N` names (the library lemma names are declared explicitly, numerals are written with `@OfNat` terms, and the original bodies are kept as `-- Readable body:` comments), `comparator_n19.json` was accepted by the Lean kernel on 27 November 2026 at 04:00 PST: elapsed 23,817.87 s (6 h 36 min 58 s, 6.6 h, above Palomar's 5.5 h budget), peak RSS 8,941,120 KiB (8.53 GiB), exit 0, `Your solution is okay!`. A Palomar-like clean build of `SolutionN19` under 16 CPUs and 32 GiB was OOM-killed in 3 min 693 ms at a 32.00 GiB cgroup peak. A `--paranoid` run of this config was still in progress on 28 November 2026: lean4lean and nanoda had accepted, and con-leche was running.
- **Paper-only:** the area upper bound \(60^\circ+240^\circ/19\approx 72.63^\circ\) is not a named Lean theorem.
- **Conjectural:** the exact value \(\theta^*(19)=\theta_s=72.028937739719986429\ldots^\circ\).

**Comparator run for the Palomar entry (29 November 2026).** On spark (aarch64 Linux, Lean 4.35.0-rc2, `--inadvisably-no-sandbox` as above), from a fresh clone of the commit that added `comparator_all.json`, inside a systemd scope with `MemoryMax=32G` and no swap, pinned to 16 CPUs with `taskset -c 0-15`: `lake exe cache get` 114.71 s; `lake build` (all default targets, from scratch apart from the Mathlib cache) 165.03 s, largest process 3.50 GiB; `lake build SolutionAll` 10.07 s; `lake comparator --paranoid --config comparator_all.json` 291.91 s, largest process 5.06 GiB: the Lean paranoid kernel, lean4lean (38,400 declarations), nanoda, con-leche and con-ron (38,399 declarations each, `--verified`), and the Lean default kernel all accept, ending with `Your solution is okay!` and exit code 0. Total 582 s (9.7 min), against Palomar's 5.5 h budget. The cgroup's memory peak, which also counts the page cache, was 16.40 GiB of the 32 GiB limit. Separately, `#print axioms` for each of the 70 compared theorems prints `[propext, Classical.choice, Quot.sound]`.

**Setting up Comparator (Linux only).** `lake comparator` runs the compared code inside a bubblewrap
(`bwrap`) sandbox, so it needs Linux with `bwrap` installed; it was not run on macOS or Windows (a Linux VM or WSL2
should work but is untested). The runs above used Debian 13 (trixie) on x86-64, `bubblewrap` 0.12.0 from the
distribution, and the toolchain that `lean/lean-toolchain` pins. The sandbox setup expects `/run/user` to exist; on
a machine without it (for example a container) every run stops at once with
`bwrap: Can't create file /run/user: Read-only file system`, and creating the directory once as root fixes it. The
exact setup was:

```bash
sudo apt install bubblewrap                  # bwrap 0.12.0 on Debian 13
sudo mkdir -p /run/user                      # owned by root, mode 755; nothing else needed
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin:$HOME/.elan/bin:$PATH
cd lean
lake build                                   # we built the default targets first
lake build SolutionAll                       # not a default target
lake comparator --config comparator_all.json   # the Palomar entry
lake comparator --paranoid --config comparator_all.json   # optional: all six kernels
# On a host where bwrap cannot set up a uid map, add --inadvisably-no-sandbox.
# Offline subsets:
lake comparator --config comparator.json
lake comparator --config comparator_ngon.json
# lake build ChallengeN19Beats SolutionN19Beats && lake comparator --config comparator_n19_beats.json
# Offline full-collar check only (not a Palomar entry; SolutionN19 OOMs at 32 GiB):
# lake comparator --config comparator_n19.json
```

Putting the toolchain's `bin/` first on `PATH` also puts `nanoda_bin`, `lean4lean`, and the other kernels used by
`--paranoid` on the path.

## lean4checker and blueprint

On 21 November 2026, `leanchecker -v --fresh N5Native.FullR1.N5` (the `leanchecker` binary shipped with Lean 4.35.0-rc2) replayed that module's import tree through the kernel on one machine, including the 600 cell modules built on other hosts and the theorems `n5` and `n5_unique`. The command exited 0 after 23,851.7 s (6 hours 37 minutes 31.7 seconds) with a peak resident set of 11.00 GiB. In Lean 4.35, each `native_decide` step is an auxiliary axiom `…_native.native_decide.ax_1_1` asserting that a compiled Boolean equals true (`Lean/Meta/Native.lean`); `leanchecker --fresh` replays those axiom declarations into a fresh kernel environment and does not re-execute the compiled code. The record is [`n5native/results/lean4checker.txt`](../n5native/results/lean4checker.txt). On 22 November 2026, `leanchecker -v --fresh N5Native.Optimal` replayed the optimality module and its import tree (the cell modules, `n5`, `n5_unique`, `n5_no_packing_below`, `n5_optimal`, `n5_nonempty_iff`, `n5_hRed`) on a second machine, an ARM64 Linux host: exit 0 after 7,475.2 s (2 hours 4 minutes 35 seconds), peak resident set 17.59 GiB, with the same treatment of `native_decide`. Its log excerpt is [`n5native/results/lean4checker_optimal_spark.log`](../n5native/results/lean4checker_optimal_spark.log). Replaying every Mathlib olean is a separate project.

`leanblueprint` and Verso are optional ways to present the manuscripts next to the Lean names. They are not required to check the proofs, and this repository does not set them up.
