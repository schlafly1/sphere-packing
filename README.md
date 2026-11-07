# Sphere packing of congruent equilateral triangles and regular squares

This repository records what is proved, as of the development snapshot used to assemble it, about packing congruent equilateral spherical triangles and congruent regular spherical squares on the unit sphere \(S^2\). The author is R. Schlafly.

Three kinds of evidence are kept separate.

- **Unconditional Lean theorems.** The Lean kernel accepts the statement with no extra hypothesis.
- **Lean theorems modulo a named hypothesis.** The statement is a Lean theorem whose hypothesis is not discharged inside Lean.
- **A published interval or exact computer search.** The statement rests on a Python script and a log. Lean has not checked the search boxes.

Nothing in this repository asserts more than those three. In particular, Lean does not check the \(N=5\) search boxes, the \(N=6\) global search is unfinished, and exact optimality for four squares is open.

## Theorems

| Statement | Status |
|---|---|
| Triangles, \(N=3\): edge cosine \(\ge -1/3\) (\(\theta\le 120^\circ\)), attained | Lean, unconditional: `n3_packing_cos_edge_ge`, `n3_n4_sharp_bound` |
| Triangles, \(N=3\): every optimal packing is Class I or Class II up to an orthogonal map and a cyclic relabelling; the classes are distinct | Lean, unconditional: `n3_classification`, `classI_not_map_classII` |
| Triangles, \(N=4\): the same bound, attained by the regular tetrahedron, and unique as vertex sets under an orthogonal map | Lean, unconditional: `n4_packing_cos_edge_ge`, `n4_existence_at_optimal_angle`, `n4_uniqueness`. The Lean bound does not use Girard |
| Triangles, \(N=2\): a packing at edge cosine \(-1/3\) exists. The supremum \(\theta^*(2)=180^\circ\) is not attained | Existence at \(120^\circ\) is `n2PackingAt120`. The supremum is the argument in the \(N=2,3,4\) paper, not a Lean theorem. `girard_area_bound_n2` assumes the area inequality |
| Triangles, \(N=5\): the \(C_{3h}/K_{2,3}\) packing over \(\mathbb{Q}(\sqrt{3})\) exists at \(\cos a=-1/8\) (\(\cos\theta=-1/7\)) | Lean, unconditional: `n5_existence_at_optimal_angle` |
| Triangles, \(N=5\): no packing has edge cosine \(< -1/8\), and equality is unique up to \(\mathrm{O}(3)\) and relabelling | Lean, assuming `hRed : GlobalToLocalReduction`: `n5_sharp_upper_bound`, `n5_uniqueness_at_optimal_angle`. The instance of `hRed` is the Python search in `results/n5/`, not a Lean check of those boxes |
| Triangles, \(N=6\): local certificate about the \(D_3\) antiprism | `results/n6/n6_local.json`. The script's own note says floating-point with explicit margins and Taylor remainders, not interval arithmetic. Global optimality is not proved |
| Triangles, \(N=8\): edge cosine \(\ge 0\), attained by the octants; every packing at cosine \(0\) is a twisted octahedron, and the corner-to-corner ones are the regular octahedron | Bound and non-uniqueness are Lean: `N8.n8_sharp_bound`, `N8.n8_not_unique`. The classification is the paper proof in `docs/N8_CLASSIFICATION.md`. Lean proves the octant form and orthogonal pullback (`N8.octant_det_eq_one`, `N8.edgeNormal_eq_vertex`, `N8.closedCone_cover`, `N8.vertex_not_mem_openCone`, `N8.pullTri_disjoint`, `N8.pull_octant_vertex`). `n8_classification` is not yet a Lean theorem |
| Squares, \(N=3\): \(\cos^2 R\ge 1/7\), attained by the right prism; at equality the centres sum to zero | Lean, unconditional: `SquaresN3.n3_squares_bound`, `n3_squares_attained`, `n3_squares_equality_centres`. Spin uniqueness is open |
| Squares, \(N=4\): \(R^*\le R_{\mathrm{opt}}(4)<\mathrm{fl}(R^*)+0.01\), with \(R^*=\arctan\sqrt{1+\sqrt{5}}\) and \(\cos^2 R^*=\sqrt{5}-2\) | Exact lower bound in `n4_upper_exact.py`. Upper bound by the interval branch-and-bound in `results/squares/`, with the paper lemmas and the `ivsmax` gap stated in `manuscripts/squares.md`. Not a Lean theorem. Exact optimality is open |

## How to verify

Lean, from `lean/` after [elan](https://github.com/leanprover/elan) is installed:

```bash
lake exe cache get
lake build
bash ../docs/print_axioms.sh
```

The pinned toolchain is `leanprover/lean4:v4.14.0`. Mathlib is `v4.14.0` at revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`. Details, the declaration table, and the axiom listing are in [`docs/LEAN.md`](docs/LEAN.md).

Python checks that finish in seconds, from a environment with NumPy 2.4.1, mpmath, sympy, and python-flint:

```bash
python3 programs/n5/n5_exact_verify.py
python3 programs/squares/n4_upper_exact.py
python3 programs/squares/n4_verify_chain.py results/squares
python3 programs/n5/n5_local.py
```

`n4_verify_chain.py` prints `CHAIN OK` on NumPy 2.4.x and fails one endpoint inclusion on NumPy 1.26, by one unit in the last place. The long searches are documented in [`programs/README.md`](programs/README.md) and are not quick checks. The \(13\) million box \(N=5\) run and the \(72\) million node \(N=4\) run were not repeated here.

## Layout

```text
manuscripts/     n5-triangles, n234-triangles, squares  (.md and .tex)
lean/            Lean 4 project (do not treat build products as sources)
docs/LEAN.md     declaration table and axiom check
programs/        scripts for the published computer checks
figures/         figures cited by the manuscripts, plus three glTF models
results/         small logs. No per-leaf search certificates
SUMMARY.md       what is proved, and what is left for a later paper
```

## Follow-up, not claimed here

A Lean proof of `hRed`, a finished global search for six triangles, exact optimality for four squares, spin uniqueness for three squares, and the remaining Lean steps for the eight-triangle classification (the link of a vertex, the hemisphere tiling, and `n8_classification`; the paper argument is `docs/N8_CLASSIFICATION.md`).

## Open choices

No license file is included. Some Lean headers say “Released under Apache 2.0 license,” and the source archive contained no `LICENSE` file. Adding one is the author's choice. A journal has not been chosen.
