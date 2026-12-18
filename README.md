# Sphere packing of congruent regular polygons

This repository holds the manuscripts, Lean 4 proofs, computer checks, and 3D viewers for packing congruent regular spherical polygons on the unit sphere \(S^2\), and congruent equilateral triangles on the real projective plane \(\mathrm{RP}^2\). The author is R. Schlafly. Copyright (c) 2026 Roger Schlafly.

**Interactive 3D viewers:** [all packings, animated](https://schlafly1.github.io/sphere-packing/docs/viewer/viewers.html) on GitHub Pages, for example [seven 18-gons](https://schlafly1.github.io/sphere-packing/docs/viewer/n7-18gons.html), [five hexagons](https://schlafly1.github.io/sphere-packing/docs/viewer/n5-hexagons.html), [five 14-gons](https://schlafly1.github.io/sphere-packing/docs/viewer/n5-14gons.html), and [19 triangles](https://schlafly1.github.io/sphere-packing/docs/viewer/n19.html).

**Spherical Packing Explorer:** an interactive page that rotates the packings and shows the polygons, incircles, center graphs, and contacts: [`docs/viewer/Tammes_Interactive_Spheres.html`](docs/viewer/Tammes_Interactive_Spheres.html) ([open the rendered page](https://schlafly1.github.io/sphere-packing/docs/viewer/Tammes_Interactive_Spheres.html) on GitHub Pages). It is a single self-contained HTML file.

**Palomar registry:** the Lean entry `lean/comparator_all.json` (70 theorems, standard axioms only) was approved on December 4, 2026 as [Palomar entry PALOMAR-2026-12-04-000061](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000061&version=1).

**arXiv:** the announcement, J. Hass and R. Schlafly, *Maximal Polygonal Packings on the Sphere*, is [arXiv:2612.01131](https://arxiv.org/abs/2612.01131) (v1, December 1, 2026). The repository copy [`manuscripts/announcement/announcement.pdf`](manuscripts/announcement/announcement.pdf) (source [`announcement.tex`](manuscripts/announcement/announcement.tex), dated November 30, 2026) is **version 1 (v1)**, the text posted as arXiv v1, and is frozen; the git tag [`arxiv-v1`](https://github.com/schlafly1/sphere-packing/tree/arxiv-v1) marks the commit where it reached this form. Later changes go into a separate draft for v2, not into these files. See [`manuscripts/announcement/README.md`](manuscripts/announcement/README.md).

Start with the announcement (v1) [`manuscripts/announcement/announcement.pdf`](manuscripts/announcement/announcement.pdf), which covers every result here. A shorter note on triangles and squares only is [`summary/summary.pdf`](summary/summary.pdf) (source [`summary/summary.tex`](summary/summary.tex)). Companion notes are in [`manuscripts/`](manuscripts/) (`n234-triangles`, `n5-triangles`, `squares`, `n19-triangles` on the \(N=19\) strict local maximum, and `three-polygons-lean` on the Lean form of the theorem for three regular polygons). A step-by-step verification guide is [`VERIFY.md`](VERIFY.md). To replicate the four-squares bound and the six-triangles theorem, see [`REPLICATION.md`](REPLICATION.md) (draft).

## Status of the results

Four kinds of evidence are kept separate.

- **Proved in Lean (standard axioms).** The Lean kernel accepts the proof. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. There is no extra hypothesis and no `native_decide`.
- **Proved in Lean modulo `native_decide`.** The kernel accepts the proof, but some steps are evaluated by compiled code, so the result also trusts the Lean compiler, the C compiler, the runtime, and the hardware. This applies to the \(N=5\) triangle uniqueness, bound, optimality, and feasible-range theorems (`n5_unique`, `n5_no_packing_below`, `n5_optimal`, `n5_nonempty_iff`, and the discharge `n5_hRed` of the hypothesis `hRed : GlobalToLocalReduction`). Existence of the \(N=5\) packing, the shrinking argument, and the soundness of the checkers use only the standard axioms.
- **Numerical only.** The statement rests on a floating-point or interval computation, or on an exact Python check, that Lean has not checked.
- **Conjectured or open.** Not proved.

A few uniqueness statements are paper proofs, not Lean; those are marked **paper, not Lean**, and are not conjectures. In the default Lean build, the older \(N=5\) statements `n5_sharp_upper_bound`, `n5_uniqueness_at_optimal_angle`, and `n5_equilateral_spherical_triangles_sharp_bound` still take `hRed` as a hypothesis; that hypothesis is proved, modulo `native_decide`, by `N5Native.FullR1.n5_hRed` in the non-default library `N5NativeProof`.

Names without a prefix are in the namespace `SphereTriangles`.

### Equilateral triangles on \(S^2\)

| Problem | Status |
|---|---|
| \(N=2\): \(\theta^*=180^\circ\), opposite hemispheres | **Lean, standard axioms:** `equilateral_edge_cos_ge_neg_half`, `n2_nondegenerate_edge_cos_gt`, `n2_hemispheres_disjoint_iff`, `n2_triangles_hemispheres`. A rotation carrying an arbitrary pole to the axis is not constructed. `girard_area_bound_n2` still takes the area inequality as a hypothesis |
| \(N=3\): \(\theta^*=120^\circ\) (\(\cos a\ge -1/3\)), attained; every optimum is Class I or Class II up to an orthogonal map and a cyclic relabeling; the classes are distinct | **Lean, standard axioms:** `n3_packing_cos_edge_ge`, `n3_n4_sharp_bound`, `n3_classification`, `classI_not_map_classII` |
| \(N=3\): saddle and anti-optimum configurations | **Lean, standard axioms**, packing-level theorems in `N3Saddles.lean` (`saddle1_not_local_min`, `saddle2_not_local_min`, and the Farkas, contact-derivative, and family theorems listed in [`docs/LEAN.md`](docs/LEAN.md)). Reduced-slice identities are in `N3Optimal.lean`. Contact completeness of the listed tight contacts is an exact SymPy check (`programs/n3_saddles/contact_completeness.py`), not Lean |
| \(N=4\): \(\theta^*=120^\circ\), the regular tetrahedron, unique as a vertex set under an orthogonal map | **Lean, standard axioms:** `n4_packing_cos_edge_ge`, `n4_existence_at_optimal_angle`, `n4_uniqueness`. The Lean bound does not use Girard's formula |
| \(N=5\): the \(C_{3h}/K_{2,3}\) packing over \(\mathbb{Q}(\sqrt{3})\) exists at \(\cos a=-1/8\) (\(\cos\theta=-1/7\), \(\theta\approx 98.2132^\circ\)) | **Lean, standard axioms:** `n5_existence_at_optimal_angle` |
| \(N=5\): no packing has edge cosine \(< -1/8\); every packing at \(-1/8\) is congruent to the \(C_{3h}/K_{2,3}\) packing; a packing with edge cosine \(c\) exists iff \(-1/8\le c<1\) | **Lean, modulo `native_decide`** (8,108 compiled checks; the checkers' soundness is kernel-checked): `N5Native.FullR1.n5_unique`, `n5`, `n5_no_packing_below`, `n5_optimal`, `n5_nonempty_iff`, and `n5_hRed`. Non-default library `N5NativeProof`, about 556 core-hours; see [`n5native/README.md`](n5native/README.md). Shrinking is `N5Shrink.exists_shrink` (standard axioms). The Lean bound is in the edge cosine (`optimalCosEdge = -1/8`); congruence is `CongruentPacking` (a map in \(\mathrm{O}(3)\), with relabeling). |
| \(N=6\): \(\theta^* \approx 96.0002279^\circ\), the \(D_3\) antiprism; every optimal packing is the \(D_3\) antiprism up to isometry and relabeling | **Lean, modulo `native_decide`:** `N6.n6_main`, `N6.n6_nonempty_iff`, `N6.n6_angle` (`lean-n6/N6/Statement.lean`). No `sorry`. Each depends on 826 axioms: `propext`, `Classical.choice`, `Quot.sound`, and 823 `native_decide` axioms. Sources, certificates and replication instructions: [`n6/`](n6/README.md); step by step: [`REPLICATION.md`](REPLICATION.md). The earlier local floating-point computation `results/n6/n6_local.json` and the incomplete search `results/n6/n6_far.json` are superseded |
| \(N=7\): conjectured \(\theta^*=90^\circ\), octahedron minus one triangle | **Conjectured.** Not Lean. No saved \(N=7\) search |
| \(N=8\): edge cosine \(\ge 0\), attained by the octants; every packing at cosine \(0\) is a twisted octahedron; the corner-to-corner ones are the regular octahedron | **Lean, standard axioms:** `N8.n8_sharp_bound`, `N8.n8_not_unique`, `N8.n8_classification`, `N8.n8_corner_to_corner_octahedron`. The argument is [`docs/N8_CLASSIFICATION.md`](docs/N8_CLASSIFICATION.md) |
| \(N=19\): the icosahedron minus one face (\(\theta=72^\circ\)) is not optimal; \(72.0289^\circ<\theta^*(19)\le 72.63^\circ\) | **Lean, standard axioms (in the Palomar entry):** `N19Opt.n19opt_beats_ico` (an exact packing of 19 equilateral triangles with edge cosine `cFeas` \(<1/\sqrt5\) and vertex angle \(\theta=\arccos(cFeas/(1+cFeas))>2\pi/5\); the numerical conversion is \(\theta\approx 72.0289377397^\circ>72^\circ\)), compared through `lean/comparator_n19_beats.json`. An earlier rational packing is `N19.n19_exists` (edge cosine \(37618800/84254041<1/\sqrt5\), \(\theta\approx 72.0207^\circ\); integer checks by `decide +kernel`; Lean-checked in the default build, not a Palomar entry). **Paper-only:** the upper bound \(60^\circ+240^\circ/19\approx 72.63^\circ\) is the area bound (not a named Lean theorem). **Conjectural:** \(\theta^*(19)=\theta_s=72.028937739719986429\ldots^\circ\). Data in `programs/n19_triangles` and `programs/n19_local` |
| \(N=19\): the icosahedron minus one face is not a local maximum | **Lean, standard axioms:** `N19Local.ico19_not_locally_optimal`, `N19Local.ico19_family` (`lean/SphereTriangles/N19Local.lean`; `decide +kernel`). Notes in `programs/n19_triangles/local/` |
| \(N=19\): in an explicit collar (radius \(1.5\cdot10^{-4}\)) around the best known packing, the best size lies in \([u_{\rm Low},u_{\rm Feas}]\), an interval shorter than \(5\cdot10^{-21}\), and \(u_{\rm Feas}\) is attained; moreover every packing of the collar has \(u\ge u_s\) (\(u_{\rm Low}\le u_s\le u^\star\)), attained by a packing \(w_s\) of the collar, and every other packing of the collar has \(u>u_s\): an isolated strict local maximum within the collar (up to the gauge \(w_0=0\)) | **Offline Lean-checked, standard axioms (not a Palomar entry):** `N19Opt.collar_optimum`, `N19Opt.collar_inf` (\(\varepsilon\)-bound), `N19Opt.Sh.collar_localized` (localization), `N19Opt.Kz.collar_unique` (lower bound with a unique candidate), `N19Opt.Kz.collar_strict_max` and `N19Opt.Kz.collar_isolated` (the candidate is a packing: isolated strict local maximum in the collar); no `native_decide`. Checked with `lean/comparator_n19.json` (kernel accepted in 23,817.87 s / 6.6 h at 8.53 GiB peak). A Palomar-like 16 CPU / 32 GiB build of `SolutionN19` is OOM-killed at 32.00 GiB, so this config is not submitted. Global optimality is **conjectural**. Non-default library `lean/N19Opt` (heavy: 64 modules at about 10 GB each). Outside the collar: numerical search only. See `programs/n19_local/README.md` |
| \(N=20\): \(\theta^*=72^\circ\), the regular icosahedron | Area bound (a tiling). The inequality \(\theta\le 72^\circ\) for 20 triangles is also **Lean, standard axioms:** `RP2.s2_ico_bound`. Uniqueness is **paper, not Lean** (announcement, theorem on twenty triangles: no vertex can lie inside an edge, since \(360^\circ-180^\circ-72^\circ=108^\circ\) is not a multiple of \(72^\circ\), so the tiling is edge-to-edge and determined by one triangle) |

There is no separate \(N=12\) triangle theorem in this repository. Twelve regular pentagons are listed with the pentagon results below.

### Regular squares on \(S^2\)

| Problem | Status |
|---|---|
| \(N=2\): \(\cos^2 R=0\), opposite hemispheres | **Lean, standard axioms:** `SquaresN2.n2_squares_antipodal`, `n2_squares_attained`, `n2_hemisphere_interior`, `n2_cos_sq_zero_iff`. A rotation to the north pole is not constructed |
| \(N=3\): \(\cos^2 R\ge 1/7\), attained by the right prism; at equality the centers sum to zero and each spin is the prism spin | **Lean, standard axioms:** `SquaresN3.n3_squares_bound`, `n3_squares_attained`, `n3_squares_equality_centres`, `n3_squares_forced_axis`. Development notes: [`docs/squares/N3_PROOF.md`](docs/squares/N3_PROOF.md) |
| \(N=4\): \(R^*\le R_{\mathrm{opt}}(4)<\mathrm{fl}(R^*)+0.01\), with \(R^*=\arctan\sqrt{1+\sqrt{5}}\) and \(\cos^2 R^*=\sqrt{5}-2\) | **Exact packing checked** (`programs/squares/n4_upper_exact.py`), so \(R^*\le R_{\mathrm{opt}}(4)\). The upper bound is a **computational result, not a theorem and not Lean**: an interval branch-and-bound in `results/squares/` (paper lemmas and the `ivsmax` rounding gap in `manuscripts/squares.md`). **Conditional Lean reduction (added December 9, 2026):** `lean/FourSquares` and `lean-realfp/` prove \(R_{\mathrm{opt}}(4)<R_T\le R_0+1/100\), \(R_T=4834344090189339/2^{52}\), from one paper hypothesis, `FourSquares.GaugeLemma` (rotation, reflection, relabeling, closest pair, inscribed cap, Tammes for four points), so the bound is a theorem only modulo that lemma. **Standard axioms only:** the link `FourSquares.not_admissible_of_atomCover` (an admissible configuration makes each of realfp's 59 overlap atoms false: `minpair_nonpos`, `mid_nonpos`, `vert_nonpos`), the reduction `circumradius_lt_RT_realfp`, and, in `lean-realfp`, the box facts and `RT_le_R0_add` (realfp's `interval`). **`native_decide`:** `AtomCover` itself, realfp's campaign (4096 chunks, 46.8M nodes, 23.2M leaves), which adds 11 axioms `FourSqRealfp.Pilot4c.G000.ok` ... `G010.ok` to `FourSqRealfp.circumradius_lt_RT` and `circumradius_lt_R0_add'`. That final theorem is therefore outside the Palomar entry. It uses the realfp checkout 7920c89 and Lean 4.36 (separate package `lean-realfp/`; the main `lean/` project stays on 4.35 with no `native_decide`). The earlier Python-certificate route, conditional on `CertificateFacts`, is kept in `manuscripts/four-squares-certified/`. **Exact optimality (added December 18, 2026):** `lean-n4/` proves \(R_{\mathrm{opt}}(4)=R^*\) and that the \(D_2\) packing is the only optimal packing up to congruence (`FourSqExact.n4_exact_unconditional`: existence, no packing at any \(R \in (R^*, \pi/2)\), and uniqueness at \(R^*\), which includes local optimality). **Standard axioms only:** the 113 audited theorems of the reductions and checker soundness. **Modulo `native_decide`:** the final theorem, whose certificates (center ball, 77,745-node shell, 90×90 pair table, 4,096-chunk global cover with 551,233,372 nodes) are replayed in Lean; the Lean 4.36.0 replay on spark took 3 h 53 min 19 s, and `#print axioms` reports exactly 718 axioms (3 standard + 715 `native_decide`, nothing else). The C/Python interval certificates are in `n4-exact/`. See [`lean-n4/README.md`](lean-n4/README.md) and [`n4-exact/README.md`](n4-exact/README.md). Notes: [`docs/squares/N4_THEOREM.md`](docs/squares/N4_THEOREM.md), [`docs/squares/N4_PROOF.md`](docs/squares/N4_PROOF.md) |
| \(N=5\): \(\cos^2 R\ge 1/3\), the cube minus one face | **Lean, standard axioms** for the bound and attainment: `SquaresN5.n5_squares_bound`, `n5_squares_attained`, `n5_squares_sharp` (via `no_five_pairwise_neg`, the elementary part of the Tammes theorem for 5 points). Uniqueness is a **paper proof**, not Lean (announcement, theorem on five squares) |
| \(N=6\): \(\cos^2 R\ge 1/3\), the cube, unique up to rotation | **Lean, standard axioms:** `n6_squares_bound`, `n6_squares_attained`, `n6_squares_cube`, `n6_squares_unique`. The named map is orthogonal; reversing one frame vector when the determinant is \(-1\) makes it a rotation and does not change the cube |

### Regular pentagons, three \(n\)-gons, and \(\mathrm{RP}^2\)

| Problem | Status |
|---|---|
| Three regular \(n\)-gons, any \(n\ge 3\): \(\tan R^*=\sqrt{1-2\cos(2\pi\lfloor n/2\rfloor/n)}/\cos(\pi/n)\) bounds every packing with \(0<R<\pi/2\) and is attained; unique up to rotation for even \(n\); exactly two classes for odd \(n\) | **Lean, standard axioms:** `NGonN3.n3_ngon_packing_theorem`; compared statements `NGonN3.ngon_bound`, `ngon_attained`, `ngon_even_unique`, `ngon_odd_two_classes` |
| Three regular pentagons: \(R^*=\arctan 2\); icosahedral and mixed packings, exactly two classes | **Lean, standard axioms:** `PentagonN3.n3_regular_pentagon_sharp`, `n3_equality_classification`, `mixedPacking_not_congruent_icosahedral`; also the case \(n=5\) of the \(n\)-gon theorem (`NGonN3.ngon_Rstar_five`) |
| Pentagons, \(N=11\): \(R^*=\arctan(3-\sqrt{5})\), dodecahedron minus one face, unique | **Paper, not Lean**, from the classical Tammes theorem for 11 points together with a paper argument (announcement, theorem on eleven pentagons) |
| Pentagons, \(N=12\): \(R^*=\arctan(3-\sqrt{5})\), the regular dodecahedron, unique | Area bound (a tiling); uniqueness classical. **Paper, not Lean** |
| Two regular \(n\)-gons, any \(n\ge3\): \(R^*=90^\circ\), two opposite hemispheres (degenerate) | **Lean, standard axioms:** `NGonN3.two_ngon_hemisphere`, `two_ngon_antipodal`, `two_ngon_attained` (includes pentagons, \(N=2\)) |
| Four regular \(n\)-gons: \(\tan R\le\sqrt2/\cos(\pi/n)\), centers a regular tetrahedron at equality; for \(3\mid n\) attained by the tetrahedron faces and unique up to rotation | **Lean, standard axioms:** `NGonN3.four_ngon_bound`, `four_ngon_optimal_centers`, `four_ngon_attained`, `four_ngon_unique`. That the bound is not attained for \(3\nmid n\) is **paper, not Lean** |
| Five and six regular \(n\)-gons: \(\tan R\le1/\cos(\pi/n)\); \(N=6\), \(4\mid n\): the cube faces, unique; \(N=5\), \(4\mid n\): attained by the cube minus a face | **Lean, standard axioms:** `NGonN3.five_ngon_bound`, `five_ngon_attained`, `six_ngon_bound`, `six_ngon_optimal_centers`, `six_ngon_attained`, `six_ngon_unique`. Strictness for \(4\nmid n\) (\(N=6\)); for \(N=5\), attainment exactly for even \(n\) and the classes (not unique for \(n=8\)): **paper, not Lean** |
| Eleven and twelve regular \(n\)-gons, \(5\mid n\): \(\tan R^*=(\sqrt5-1)/(2\cos(\pi/n))\), the dodecahedron faces (minus one), unique | **Paper, not Lean**, from the Tammes theorems for 11 and 12 points (announcement, theorem on eleven and twelve \(n\)-gons) |
| \(\mathrm{RP}^2\), \(N=1,2,3,4\): sharp bounds; classifications for \(N=2,3\); \(N=4\) is the octahedron | **Lean, standard axioms:** `RP2.rp2_n1`, `rp2_n2_sharp_bound`, `rp2_n2_classification`, `rp2_n3_sharp_bound`, `rp2_n3_classification`, `rp2_n4_sharp_bound`, `rp2_n4_octahedron` |
| \(\mathrm{RP}^2\), \(N=5\): best known numerical packing | **Numerical only.** Viewer [`docs/viewer/rp2-n5.html`](docs/viewer/rp2-n5.html). Optimality is **open** |
| \(\mathrm{RP}^2\), \(N=9\): conjectured \(\theta^*=72^\circ\), icosahedron minus one antipodal pair of faces | **Conjectured.** The area bound gives only \(11\pi/27\approx 73.33^\circ\) |
| \(\mathrm{RP}^2\), \(N=10\): \(\theta^*=72^\circ\), the regular icosahedron | **Lean, standard axioms** for the bound and attainment: `RP2.rp2_n10_sharp_bound`. Uniqueness is **paper, not Lean** (the 20 lifts are the \(N=20\) packing on \(S^2\)) |

## How to build and check axioms

Install [elan](https://github.com/leanprover/elan). The pinned toolchain is `leanprover/lean4:v4.35.0-rc2`. Mathlib is the tag `v4.35.0-rc2` at revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Then, from `lean/`:

```bash
lake exe cache get
lake build
bash ../docs/print_axioms.sh
# Windows:  pwsh -File ..\docs\print_axioms.ps1
```

`lake build` checks every proof in the default build (it has been observed to report about 9,083 jobs; the count can differ slightly). Linter warnings are not errors. `Challenge.lean`, `ChallengeNGon.lean`, `ChallengeN19.lean`, and `ChallengeN19Beats.lean` contain `sorry` on purpose: they state theorems for the Comparator tool, and the matching `Solution*.lean` files prove the same statements.

`docs/print_axioms.sh` runs `#print axioms` on 183 theorems in the default build and ends with

```
AXIOM CHECK OK: 183 theorems, each uses at most propext, Classical.choice, Quot.sound
```

The \(N=5\) uniqueness and optimality theorems are not in that list, because they use `native_decide`. After the \(N=5\) sources are restored (below) and `lake build N5Comp N5Far N5F64 N5NativeSound`, the same script also checks the 16 soundness theorems of the \(N=5\) checkers, 199 in all. The declaration table is [`docs/LEAN.md`](docs/LEAN.md). A reader new to Lean should start with [`VERIFY.md`](VERIFY.md).

The \(N=5\) `native_decide` proof lives in `lean/N5Pilot/`, `lean/N5Far/`, `lean/N5F64/`, and `lean/N5Native/`, with documentation, generators, and build scripts in [`n5native/`](n5native). Apart from the four-squares package `lean-realfp/` (below), it is the only part of the project that uses `native_decide`, and it is not in the default build. Because the \(N=5\) proof uses `native_decide`, it is outside the Palomar comparison (Palomar's Comparator permits only `propext`, `Classical.choice`, and `Quot.sound`). Palomar also requires every `.lean` file in a submitted repository to use Lean's module system, and the \(N=5\) sources do not, so they are stored as `.lean1` files with unchanged contents. Run `bash scripts/restore_n5.sh` (Windows: `.\scripts\restore_n5.ps1`) to rename them back to `.lean` before building anything \(N=5\); `scripts/restore_n5.sh --undo` reverses it. The four-squares package `lean-realfp/` (Lean 4.36, realfp at 7920c89, `native_decide` in 11 generated group files) is outside the Palomar entry: it uses `native_decide`, and its sources and the generated campaign files use plain `import` rather than Lean's module system. The approved Palomar entry is pinned to commit c7ad38e and is unaffected by later pushes; a future Palomar submission would need the `lean-realfp` files converted to modules or excluded. See `lean-realfp/README.md`. To build the \(N=5\) proof: `bash scripts/restore_n5.sh`, then `cd lean && lake build N5NativeProof` (about 556 core-hours; one module needs about 14.5 GB of RAM).

**Palomar.** One Palomar entry is one Comparator configuration, selected by path on the submission form. The Lean project path is `lean`. **The Palomar entry is `lean/comparator_all.json`** (`ChallengeAll` / `SolutionAll`). It was approved on December 4, 2026 as [PALOMAR-2026-12-04-000061](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000061&version=1). It compares 70 theorems with only the standard axioms: the triangle theorems for \(N=2,3,4,8\), \(N=5\) existence and the local certificate, and the three \(N=19\) theorems `N19.n19_exists`, `N19Local.ico19_not_locally_optimal`, and `N19Opt.n19opt_beats_ico`; the square theorems for \(N=2,3,5,6\); the \(\mathrm{RP}^2\) theorems for \(N=1,2,3,4,10\); the regular \(n\)-gon theorems for two to six \(n\)-gons; and the theorems on \(n\)-gons of different sizes. Two results are deliberately left out: the global \(N=5\) theorem, because its proof uses `native_decide`, which Palomar does not permit, and the full \(N=19\) collar theorems, because a Palomar-like 16 CPU / 32 GiB build of `SolutionN19` is killed at 32.00 GiB and the kernel replay (23,817.87 s, 6.6 h, peak 8.53 GiB) exceeds Palomar's 5.5 hour budget. The older configurations `lean/comparator.json` (triangles and squares), `lean/comparator_ngon.json` (regular \(n\)-gons), and `lean/comparator_n19_beats.json` (`n19opt_beats_ico` alone) compare subsets of the same theorems and are kept as offline checks; `lean/comparator_n19.json` (the full collar theorems) is an offline check and not a default Lake target. Metadata is `lean/formalization.yaml`. `lake comparator --paranoid` (Lean 4.35.0-rc2: Lean paranoid kernel, lean4lean, nanoda, con-leche, con-ron, and the Lean kernel) accepts `comparator_all.json` (29 November 2026, from a fresh clone under a 16 CPU / 32 GiB cap: build and `--paranoid` check in 9.7 minutes in total). See [`docs/LEAN.md`](docs/LEAN.md#comparator-configurations).

Python checks that finish in seconds, from an environment with NumPy 2.4.1, mpmath, sympy, and python-flint:

```bash
python3 programs/n5/n5_exact_verify.py
python3 programs/squares/n4_upper_exact.py
python3 programs/squares/n4_verify_chain.py results/squares
python3 programs/n5/n5_local.py
```

`n4_verify_chain.py` prints `CHAIN OK` on NumPy 2.4.x and fails one endpoint inclusion on NumPy 1.26, by one unit in the last place. The long searches are documented in [`programs/README.md`](programs/README.md) and are not quick checks.

## Trust base

- **Default build.** The Lean kernel, the three standard axioms, and the Mathlib pin above. No `sorry` (outside the intentional `Challenge*` statement files), no custom `axiom`, and no `native_decide`. The default build does not include the \(N=5\) sources (stored as `.lean1`).
- **Four squares, \(R_{\mathrm{opt}}(4)<R_T\) (conditional).** The default build, plus the paper `GaugeLemma`, plus (in `lean-realfp/`) the soundness of 11 `native_decide` evaluations of realfp's campaign and of realfp's `interval` tactic (`decide +kernel`, standard axioms). The campaign is replayed by the realfp checker (44.8 s), not by Lean.
- **\(N=5\) optimality.** The same, plus the soundness of 8,108 `native_decide` evaluations (Lean compiler, C compiler, runtime, and hardware). The floating-point planner inside the checker is not trusted: every step it proposes is re-checked by proved integer code. The cell modules of the recorded build were assembled from `.olean` files produced on several hosts. On 21 November 2026, `leanchecker -v --fresh N5Native.FullR1.N5` (the `leanchecker` binary shipped with Lean 4.35.0-rc2) replayed that module's import tree through the kernel on one machine, including the 600 cell modules and the theorems `n5` and `n5_unique`. The replay accepts each `native_decide` step as an auxiliary axiom and does not re-execute the compiled checks, so the compiler and hardware remain in the trust base; see [`n5native/results/lean4checker.txt`](n5native/results/lean4checker.txt). On 22 November 2026, `leanchecker -v --fresh N5Native.Optimal` replayed the optimality module and its whole import tree (the cell modules, `n5`, `n5_unique`, and `n5_no_packing_below`, `n5_optimal`, `n5_nonempty_iff`, `n5_hRed`) on a second machine, an ARM64 Linux host, with exit 0 (wall 2 hours 5 minutes, peak 17.59 GiB). It too accepts the `native_decide` steps as axioms.
- **Numerical results.** The cited Python scripts, their logs under `results/`, and the interval or exact arithmetic they use. There are no per-leaf search certificates for the \(N=4\) squares run.

## Layout

```text
summary/         short announcement (summary.tex, summary.pdf)
manuscripts/     announcement, n5-triangles, n234-triangles, squares  (.md, .tex, .pdf); n19-triangles, three-polygons-lean (.tex, .pdf)
lean/            Lean 4 project (do not treat build products as sources; N=5 sources stored as .lean1)
lean-realfp/     four squares: realfp campaign theorem, box facts, final bound (Lean 4.36, native_decide)
scripts/         restore_n5.sh / restore_n5.ps1: rename the N=5 .lean1 sources back to .lean
VERIFY.md        how to check the proofs, including the N=5 proof
docs/            LEAN.md, HISTORY.md, axiom scripts, N=8 notes, docs/squares/, and the Pages viewer
n5native/        N=5 native_decide proof: documentation, generators, build scripts, timings, axiom listing
docs/viewer/     HTML viewers and glTF/STL models (index.html, rp2.html, n19.html, viewers.html)
background/      course notes and working notes, with TeX and PDF
programs/        scripts for the published computer checks
figures/         figures cited by the manuscripts
results/         small logs. No per-leaf search certificates
SUMMARY.md       what is proved, and what is left open
```

**All viewers in one list:** [`docs/viewer/viewers.html`](docs/viewer/viewers.html) links every viewer, grouped by topic (triangles on \(S^2\) by \(N\), saddle points, 19 triangles, squares, pentagons, regular \(d\)-gons, \(\mathrm{RP}^2\)), with a thumbnail and a Lean/numerical tag for each. It also links the 3D `.glb` gallery for \(N=3\) and \(N=5\) ([`docs/viewer/s2-triangles-glb.html`](docs/viewer/s2-triangles-glb.html), with the four \(N=3\) saddle points), the \(N=3\) pentagon packings ([`docs/viewer/pentagons-n3.html`](docs/viewer/pentagons-n3.html)), five hexagons, the two classes of five octagons and of five 14-gons, seven 18-gons from the Tammes-7 configuration ([`docs/viewer/n5-hexagons.html`](docs/viewer/n5-hexagons.html), [`n5-octagons.html`](docs/viewer/n5-octagons.html), [`n5-14gons.html`](docs/viewer/n5-14gons.html), [`n7-18gons.html`](docs/viewer/n7-18gons.html)), and the best numerical \(\mathrm{RP}^2\) packing with \(N=5\) ([`docs/viewer/rp2-n5.html`](docs/viewer/rp2-n5.html)). Builders and a link checker are in [`programs/viewers/`](programs/viewers). The new \(d\)-gon models are made by [`programs/viewers/make_ngon_glb.py`](programs/viewers/make_ngon_glb.py).

Pictures of the packings are in [`docs/viewer/index.html`](docs/viewer/index.html), served on GitHub Pages at [https://schlafly1.github.io/sphere-packing/docs/viewer/](https://schlafly1.github.io/sphere-packing/docs/viewer/) (Pages source: the root of `main`).

Packings of the projective plane \(\mathrm{RP}^2\) by equilateral triangles (\(N=1,2,3,4,10\), with the \(N=3\) fan, hybrid, and pinwheel types and continuous morphs through the hybrid and pinwheel families) are in [`docs/viewer/rp2.html`](docs/viewer/rp2.html). The page builds its models from vertex data embedded in the file; the matching `.glb` files and uncolored `.stl` copies are in [`docs/viewer/models/`](docs/viewer/models). The generators are [`programs/rp2_viewer/make_rp2_glb.py`](programs/rp2_viewer/make_rp2_glb.py) and [`make_rp2_stl.py`](programs/rp2_viewer/make_rp2_stl.py). GitHub's file view renders `.stl` files in 3D, for example [`rp2_n3_pinwheel_lean.stl`](docs/viewer/models/rp2_n3_pinwheel_lean.stl). The captions say which statements are proved in Lean (`lean/RP2`) and which are numerical.

19 equilateral triangles: [`docs/viewer/n19.html`](docs/viewer/n19.html) shows R. Schlafly's packing with \(\theta=72.0289377^\circ\), the exact Lean packing of `lean/SphereTriangles/N19.lean` (\(\theta\approx 72.0207^\circ\)), the icosahedron minus a face (\(\theta=72^\circ\)), and an animated morph between the last two. Lean proves `N19.n19_exists` (\(\theta>72^\circ\) for that rational packing) and `N19Opt.n19opt_beats_ico` (the exact packing with edge cosine `cFeas` has \(\theta>72^\circ\); the numerical conversion is \(\theta\approx 72.0289377397^\circ\)), and that the icosahedron minus a face is not a local maximum. The plotted Schlafly value and the morph path are numerical.

![RP² packings: each RP² triangle is drawn with its antipode in a lighter shade; gold dots are shared RP² vertices](docs/viewer/rp2_preview.png)

## Open questions

Optimality for seven triangles; global optimality for 19 triangles (conjectured \(\theta^*(19)=\theta_s\)); \(\mathrm{RP}^2\) with \(N=9\) (conjectured \(72^\circ\)). The uniqueness proofs for twenty triangles, for ten triangles on \(\mathrm{RP}^2\), and for five squares, and the theorems on eleven and twelve \(n\)-gons, are paper proofs that are not formalized in Lean. A journal has not been chosen.

## License and citation

The repository is under the Apache License 2.0. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Copyright (c) 2026 Roger Schlafly. A machine-readable citation is in [`CITATION.cff`](CITATION.cff).

Please cite the announcement and this repository, for example:

> J. Hass and R. Schlafly, *Maximal Polygonal Packings on the Sphere*, arXiv:2612.01131 [math.MG], 2026, https://arxiv.org/abs/2612.01131 (v1; repository copy `manuscripts/announcement/announcement.tex`, tag `arxiv-v1`).
