# Sphere packing of congruent equilateral triangles and regular squares

This repository records what is proved, as of the development snapshot used to assemble it, about packing congruent equilateral spherical triangles and congruent regular spherical squares on the unit sphere \(S^2\). The author is R. Schlafly.

The announcement of the results is [`summary/summary.pdf`](summary/summary.pdf) (source [`summary/summary.tex`](summary/summary.tex)). Read that first. The table below is the same list, with the Lean names and the searches named separately.

Four kinds of evidence are kept separate.

- **Unconditional Lean theorems.** The Lean kernel accepts the statement with no extra hypothesis, using only the standard axioms.
- **Lean theorems modulo `native_decide`.** The kernel accepts the proof, but some steps are evaluated by compiled code (`native_decide`), so the result also trusts the Lean compiler and runtime. This applies to the \(N=5\) uniqueness theorem only.
- **Lean theorems modulo a named hypothesis.** The statement is a Lean theorem whose hypothesis is not discharged inside Lean.
- **A published interval or exact computer search.** The statement rests on a Python script and a log. Lean has not checked the search boxes.

Nothing in this repository asserts more than those four. In particular, the \(N=6\) global search is unfinished and exact optimality for four squares is open.

## Theorems

| Statement | Status |
|---|---|
| Triangles, \(N=3\): edge cosine \(\ge -1/3\) (\(\theta\le 120^\circ\)), attained | Lean, unconditional: `n3_packing_cos_edge_ge`, `n3_n4_sharp_bound` |
| Triangles, \(N=3\): every optimal packing is Class I or Class II up to an orthogonal map and a cyclic relabelling; the classes are distinct | Lean, unconditional: `n3_classification`, `classI_not_map_classII` |
| Triangles, \(N=4\): the same bound, attained by the regular tetrahedron, and unique as vertex sets under an orthogonal map | Lean, unconditional: `n4_packing_cos_edge_ge`, `n4_existence_at_optimal_angle`, `n4_uniqueness`. The Lean bound does not use Girard |
| Triangles, \(N=2\): angle \(\theta^*=180^\circ\) (angle cosine \(-1\), edge cosine \(-1/2\)), attained by opposite degenerate hemispheres | Lean, unconditional: `equilateral_edge_cos_ge_neg_half`, `n2_nondegenerate_edge_cos_gt`, `n2_hemispheres_disjoint_iff`, `n2_triangles_hemispheres`. The open hemispheres are the antipodal pair. A rotation carrying an arbitrary pole to the axis is not constructed |
| Triangles, \(N=5\): the \(C_{3h}/K_{2,3}\) packing over \(\mathbb{Q}(\sqrt{3})\) exists at \(\cos a=-1/8\) (\(\cos\theta=-1/7\)) | Lean, unconditional: `n5_existence_at_optimal_angle` |
| Triangles, \(N=5\): every packing at edge cosine \(-1/8\) is congruent to the \(C_{3h}/K_{2,3}\) packing, up to \(\mathrm{O}(3)\) and relabeling | Lean, modulo `native_decide` (8,108 compiled checks; the checkers' soundness is kernel-checked): `N5Native.FullR1.n5_unique`, `n5`, and `n5_optimal` (in the `SphereTriangles` form, `CongruentPacking P optimalK23Packing`). Non-default library `N5NativeProof`, about 556 core-hours; see [`n5native/README.md`](n5native/README.md) |
| Triangles, \(N=5\): no packing has edge cosine \(< -1/8\) | Lean, modulo `native_decide`: `N5Native.FullR1.n5_no_packing_below`, by shrinking the triangles (`SphereTriangles.N5Shrink.exists_shrink`, standard axioms) and uniqueness. `N5Native.FullR1.n5_hRed` proves the hypothesis `hRed : GlobalToLocalReduction` of `n5_sharp_upper_bound` and `n5_equilateral_spherical_triangles_sharp_bound`; `n5_nonempty_iff`: a packing with edge cosine \(c\) exists iff \(-1/8\le c<1\) |
| Triangles, \(N=6\): local certificate about the \(D_3\) antiprism | `results/n6/n6_local.json`. The script's own note says floating-point with explicit margins and Taylor remainders, not interval arithmetic. Global optimality is not proved |
| Triangles, \(N=8\): edge cosine \(\ge 0\), attained by the octants; every packing at cosine \(0\) is a twisted octahedron, and the corner-to-corner ones are the regular octahedron | Lean: `N8.n8_sharp_bound`, `N8.n8_not_unique`, `N8.n8_classification`, `N8.n8_corner_to_corner_octahedron`. The argument is `docs/N8_CLASSIFICATION.md` |
| Squares, \(N=2\): \(\cos^2 R=0\), opposite hemispheres | Lean, unconditional: `SquaresN2.n2_squares_antipodal`, `n2_squares_attained`, `n2_hemisphere_interior`, `n2_cos_sq_zero_iff`. The centers are antipodal. A rotation to the north pole is not constructed |
| Squares, \(N=3\): \(\cos^2 R\ge 1/7\), attained by the right prism; at equality the centers sum to zero and each spin is the prism spin | Lean, unconditional: `SquaresN3.n3_squares_bound`, `n3_squares_attained`, `n3_squares_equality_centres`, `n3_squares_forced_axis` |
| Squares, \(N=5\): \(\cos^2 R\ge 1/3\), the cube minus one face, unique up to rotation | Bound and attainment Lean, unconditional: `SquaresN5.n5_squares_bound`, `n5_squares_attained`, `n5_squares_sharp` (via `no_five_pairwise_neg`, the elementary part of the Tammes theorem for 5 points). Uniqueness is a paper proof (announcement, Theorem on five squares), not Lean |
| Squares, \(N=6\): \(\cos^2 R\ge 1/3\), the cube, unique up to rotation | Lean, unconditional: `n6_squares_bound`, `n6_squares_attained`, `n6_squares_cube`, `n6_squares_unique`. The named map is orthogonal; reversing one frame vector when the determinant is \(-1\) makes it a rotation and does not change the cube |
| Triangles, \(N=7\): octahedron minus one triangle, conjectured \(\theta^*=90^\circ\) | Conjecture. Not Lean. No saved \(N=7\) search. The configuration is seven faces of the \(N=8\) octahedron |
| Triangles, \(N=19\): the icosahedron minus one face (\(\theta=72^\circ\)) is not optimal; \(72.02^\circ<\theta^*(19)\le72.63^\circ\) | Lean, unconditional: `N19.n19_exists` (19 exact rational equilateral triangles with edge cosine \(37618800/84254041<1/\sqrt5\), \(\theta\approx72.0207^\circ\), pairwise separated; integer checks by `decide +kernel`). Packing found by R. Schlafly, best numerical \(\theta=72.0289377397^\circ\), \(C_3\) symmetric; data in `programs/n19_triangles` |
| Squares, \(N=4\): \(R^*\le R_{\mathrm{opt}}(4)<\mathrm{fl}(R^*)+0.01\), with \(R^*=\arctan\sqrt{1+\sqrt{5}}\) and \(\cos^2 R^*=\sqrt{5}-2\) | Exact lower bound in `n4_upper_exact.py`. Upper bound by the interval branch-and-bound in `results/squares/`, with the paper lemmas and the `ivsmax` gap stated in `manuscripts/squares.md`. Not a Lean theorem. Exact optimality is open |
| Three regular \(n\)-gons, any \(n\ge3\): \(\tan R^*=\sqrt{1-2\cos(2\pi\lfloor n/2\rfloor/n)}/\cos(\pi/n)\) bounds every packing with \(0<R<\pi/2\) and is attained; unique up to rotation for even \(n\); exactly two classes for odd \(n\) | Lean, unconditional: `NGonN3.n3_ngon_packing_theorem`; compared statements `NGonN3.ngon_bound`, `ngon_attained`, `ngon_even_unique`, `ngon_odd_two_classes` (`lean/comparator_ngon.json`) |
| Three regular pentagons: \(R^*=\arctan 2\); icosahedral and mixed packings, exactly two classes | Lean, unconditional: `PentagonN3.n3_regular_pentagon_sharp`, `n3_equality_classification`, `mixedPacking_not_congruent_icosahedral`; also the case \(n=5\) of the \(n\)-gon theorem (`NGonN3.ngon_Rstar_five`) |

## How to verify

**Start with [`VERIFY.md`](VERIFY.md)**, a step-by-step guide for readers new to Lean. It covers the prerequisites, the build, the axiom check, a status table for every result, and how to check the \(N=5\) proof (Level 1, the checkers' soundness, in `lake build`; Level 2 the whole `native_decide` proof; Level 3 a sample of cells). The \(N=5\) proof is in `lean/N5Pilot/`, `lean/N5Far/`, `lean/N5F64/`, `lean/N5Native/`, with documentation, generators and build scripts in [`n5native/`](n5native). It is the only part of the project that uses `native_decide`, and it is not in the default build.

Lean, from `lean/` after [elan](https://github.com/leanprover/elan) is installed:

```bash
lake exe cache get
lake build
bash ../docs/print_axioms.sh
# Windows:  pwsh -File ..\docs\print_axioms.ps1
```

The pinned toolchain is `leanprover/lean4:v4.35.0-rc2`. Mathlib is the tag `v4.35.0-rc2` at revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`, whose `lean-toolchain` matches the project. Details, the declaration table, and the axiom listing are in [`docs/LEAN.md`](docs/LEAN.md).

Python checks that finish in seconds, from a environment with NumPy 2.4.1, mpmath, sympy, and python-flint:

```bash
python3 programs/n5/n5_exact_verify.py
python3 programs/squares/n4_upper_exact.py
python3 programs/squares/n4_verify_chain.py results/squares
python3 programs/n5/n5_local.py
```

`n4_verify_chain.py` prints `CHAIN OK` on NumPy 2.4.x and fails one endpoint inclusion on NumPy 1.26, by one unit in the last place. The long searches are documented in [`programs/README.md`](programs/README.md) and are not quick checks. The \(72\) million node \(N=4\) run was not repeated here.

## Layout

```text
summary/         announcement of the results (summary.tex and summary.pdf)
manuscripts/announcement/  "Optimal Packings on the Sphere" (announcement.tex, announcement.pdf, figures/)
manuscripts/     n5-triangles, n234-triangles, squares  (.md, .tex, and .pdf)
lean/            Lean 4 project (do not treat build products as sources)
VERIFY.md        how to check everything, including the N=5 proof
docs/            LEAN.md, HISTORY.md (removed material), axiom scripts, and the Pages viewer
n5native/        N=5 native_decide proof: documentation, generators, build scripts, timings, axiom listing
viewer pages     docs/viewer/index.html  (self-contained; no local model files)
RP2 viewer       docs/viewer/rp2.html  (self-contained; models/ holds the colored .glb and uncolored .stl copies)
N=19 viewer      docs/viewer/n19.html  (self-contained; animated morph; models/n19_*.glb, .stl)
All viewers      docs/viewer/viewers.html  (clickable list of every viewer, with thumbnails)
background/      course notes and working notes, with TeX and PDF
programs/        scripts for the published computer checks
figures/         figures cited by the manuscripts, plus three glTF models
results/         small logs. No per-leaf search certificates
SUMMARY.md       what is proved, and what is left for a later paper
```

**All viewers in one list:** [`docs/viewer/viewers.html`](docs/viewer/viewers.html) links every viewer below, grouped by topic (triangles on S² by N, saddle points, 19 triangles, squares, pentagons, RP²), with a thumbnail and a Lean/numerical tag for each. It also links the 3D `.glb` gallery for N = 3 and N = 5 ([`docs/viewer/s2-triangles-glb.html`](docs/viewer/s2-triangles-glb.html), copied from `sphere-triangles/viewer.html` in the math repository, with the four N = 3 saddle points), the N = 3 pentagon packings ([`docs/viewer/pentagons-n3.html`](docs/viewer/pentagons-n3.html), see `lean/PentagonN3`), and the best numerical RP² packing with N = 5 ([`docs/viewer/rp2-n5.html`](docs/viewer/rp2-n5.html)). Builders and a link checker are in [`programs/viewers/`](programs/viewers).

Pictures of the packings are in [`docs/viewer/index.html`](docs/viewer/index.html). After GitHub Pages is enabled for this repository, the same file is intended at `https://schlafly1.github.io/sphere-packing/viewer/index.html` when the Pages source is the `docs/` folder on `main`. The page does not load other files from the repository. Enabling Pages is the owner's step. GitHub serves Pages for a private repository only on a paid plan; a public repository can use the free Pages hosting.

Packings of the projective plane RP² by equilateral triangles (N = 1, 2, 3, 4, 10, with the N = 3 fan, hybrid, and pinwheel types and continuous morphs through the hybrid and pinwheel families) are in [`docs/viewer/rp2.html`](docs/viewer/rp2.html), intended at `https://schlafly1.github.io/sphere-packing/viewer/rp2.html` under the same Pages setup. The page builds its models from vertex data embedded in the file and does not need a server; the matching `.glb` files are in [`docs/viewer/models/`](docs/viewer/models) and are linked from the page with relative paths. The models are generated and checked numerically by [`programs/rp2_viewer/make_rp2_glb.py`](programs/rp2_viewer/make_rp2_glb.py). Each model also has an uncolored binary `.stl` copy in the same folder (written by [`programs/rp2_viewer/make_rp2_stl.py`](programs/rp2_viewer/make_rp2_stl.py)); GitHub's file view renders `.stl` files in 3D, for example [`rp2_n3_pinwheel_lean.stl`](docs/viewer/models/rp2_n3_pinwheel_lean.stl). The `.glb` files are the colored versions; GitHub does not render them. The captions say which statements are proved in Lean (`lean/RP2`) and which are numerical.

19 equilateral triangles: [`docs/viewer/n19.html`](docs/viewer/n19.html) (intended at `https://schlafly1.github.io/sphere-packing/viewer/n19.html`) shows R. Schlafly's packing with θ = 72.0289377°, the exact Lean packing of `lean/SphereTriangles/N19.lean` (θ ≈ 72.0207°), the icosahedron minus a face (θ = 72°), and an animated morph between the icosahedron minus a face and Schlafly's packing (θ increases monotonically along it). The `.glb` files (including the animated `n19_morph.glb`) and `.stl` copies are in [`docs/viewer/models/`](docs/viewer/models); the generators are in [`programs/n19_triangles/`](programs/n19_triangles) (`make_n19_glb.py`, `build_n19_viewer.py`, `make_n19_preview.py`). Lean proves only θ > 72° for the exact packing; the other values and the morph path are numerical.

![RP² packings: each RP² triangle is drawn with its antipode in a lighter shade; gold dots are shared RP² vertices](docs/viewer/rp2_preview.png)

## Follow-up, not claimed here

A finished global search for six triangles, and exact optimality for four squares. The eight-triangle classification is `N8.n8_classification`. The three-square spin is `SquaresN3.n3_squares_forced_axis`.

## License

The repository is under the Apache License 2.0. See [`LICENSE`](LICENSE). A journal has not been chosen.
