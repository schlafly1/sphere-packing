# Publication summary

This file replaces the development outline. That outline is not copied here. Two of its status lines are wrong for this snapshot, and they are corrected below.

## What can be published now

### Equilateral triangles, \(N=2,3,4\)

Manuscript: `manuscripts/n234-triangles.md` and `manuscripts/n234-triangles.tex`.

Lean proves the sharp bound and attainment for \(N=3\) and \(N=4\) with no extra hypothesis (`SeparationBound.lean`). The \(N=4\) bound restricts a four-triangle packing to three triangles and does not assume Girard's formula. The manuscript also gives a Girard proof of the same \(N=4\) bound. Both arguments are in the sources. Lean proves uniqueness for \(N=4\) (`n4_uniqueness`) and the classification of optimal \(N=3\) packings into two distinct classes (`n3_classification`, `classI_not_map_classII`).

\(\theta^*(2)=180^\circ\) is the interior angle, attained by degenerate opposite hemispheres. That is Proposition 1.2 and the Lean file `TrianglesN2.lean`. `girard_area_bound_n2` still takes the area inequality as a hypothesis. A rotation of an arbitrary pole is not constructed. The path-component statement for the two \(N=3\) classes is not a named Lean declaration. The saddle and anti-optimum algebraic identities listed in the manuscript's Lean section are Lean theorems in `N3Optimal.lean`.

### Equilateral triangles, \(N=5\)

Manuscript: `manuscripts/n5-triangles.md` and `manuscripts/n5-triangles.tex`.

- Lean, unconditional: the \(C_{3h}/K_{2,3}\) packing exists at edge cosine \(-1/8\), i.e. \(\cos\theta=-1/7\), with coordinates in \(\mathbb{Q}(\sqrt{3})\) (`n5_existence_at_optimal_angle`). The local Positivstellensatz and the soundness lemmas for the pruning rules are also unconditional.
- Lean, assuming `hRed : GlobalToLocalReduction`: `n5_sharp_upper_bound` and `n5_uniqueness_at_optimal_angle`.
- The instance of `hRed` is the Python interval search, not a Lean check of the boxes. `results/n5/n5_far.json` records a completed far run at the optimal angle outside a \(6^\circ\) collar: \(13{,}235{,}121\) boxes, \(0\) survivors, \(55{,}129\) collar boxes, `search_s` \(19052.58\) on 24 workers. The same file's `collar_peel_theta_star` object records \(160{,}542\) boxes processed, \(0\) survivors outside \(2.62^\circ\), \(75{,}323\) boxes inside that ball, and `boxes_pending` \(17{,}671\). `programs/n5/n5_local.py` is the spin bridge into the \(2.65^\circ\) cube; a rerun here reported 13 steps and 0 survivors outside that cube, in \(0.66\) seconds. There is no per-leaf log of the far search. The shipped `n5_far.py` has no `--peel-collar` flag.

The natural-number fields `far_boxes_verified` and `peel_boxes_verified` on the Lean structure `GlobalBranchAndBoundCertificate` are default values. They are not a proof that those boxes were searched.

An earlier draft of the \(N=5\) markdown abstract gave the surface fraction as \(69.034254\%\). The value \(5(3\theta^*-\pi)/(4\pi)\) is \(79.610856\%\), which is what `manuscript.tex` already said. The markdown now matches.

The high-angle rows in that draft (for example \(405\) boxes at \(104^\circ\)) do not match `n5_far.json` (\(1{,}255\) boxes at \(104^\circ\)). The manuscript table now follows the JSON.

### Equilateral triangles, \(N=8\)

Not a separate manuscript. Lean proves `N8.n8_sharp_bound` (edge cosine at least \(0\), attained by the coordinate octants) and `N8.n8_not_unique` (a twist by the angle with cosine \(3/5\) is a second optimal packing, not the orthogonal image of the octants). `N8.n8_cover` says that at edge cosine \(0\) the eight closed cones cover \(\mathbb{R}^3\).

The classification is `N8.n8_classification` in `N8ClassMain.lean`, with the argument written in `docs/N8_CLASSIFICATION.md`: every packing at edge cosine \(0\) is a twisted octahedron. After an orthogonal map, the vertex sets are the four upper coordinate octants and the four lower coordinate octants rotated about the \(z\)-axis by an angle with cosine \(c\) and sine \(s\), \(c^2+s^2=1\). Corner-to-corner packings are exactly the case \(c=0\) or \(s=0\), i.e. the regular octahedron, which is `N8.n8_corner_to_corner_octahedron`. The T-junction branch is closed by filling the quarter an edge leaves open (`N8.se_of_apex0`) and reading the partner's link. Axioms of both theorems: `propext`, `Classical.choice`, `Quot.sound`.

### Regular squares, \(N=3\), \(N=4\), and \(N=6\)

Manuscript: `manuscripts/squares.md` and `manuscripts/squares.tex`, written from `N3_PROOF.md`, `N4_THEOREM.md`, `N4_PROOF.md`, and the Lean file `SquaresN3.lean`.

\(N=3\) bound, attainment, center equality, and the forcing of each spin are unconditional Lean theorems. `SquaresN3.n3_squares_forced_axis` says that at equality every frame has an axis along the inward tangent of each neighbouring cap. If it does not, the contact point lies in the open square and a push into the neighbouring cap lies in both open squares. A quarter-turn of the frame does not change the square, and the two neighbours determine the same axis, so the square is the prism square once the centers are placed. The centers are the equilateral triple already given by `n3_squares_equality_centres`, so the packing is the prism up to an orthogonal map. Axioms of the spin theorem: `propext`, `Classical.choice`, `Quot.sound`. The flat estimates \(r d^2/2\) and \(r d^2/8\) are not the spherical penetration; on the unit sphere the contact point crosses the turned edge by \((\sqrt{3}/4)(1-\cos d)\).

\(N=6\): `n6_squares_bound` and `n6_squares_attained` give \(\cos^2 R\ge 1/3\), attained by the cube. `n6_squares_cube` and `n6_squares_unique` in `SquaresN6Unique.lean` classify every equality packing as that cube in an orthonormal frame and compare two such packings by the orthogonal map `frameMap`. Reversing one frame vector when the determinant is \(-1\) makes the map a rotation and does not change the cube. Axioms of those four theorems: `propext`, `Classical.choice`, `Quot.sound`.

\(N=4\): \(R^*=\arctan\sqrt{1+\sqrt{5}}\), so \(\cos^2 R^*=\sqrt{5}-2\). The exact packing is checked by `n4_upper_exact.py`. The interval search finished. It is not still running. The three passes in `N4_THEOREM.md` are the files in `results/squares/`:

| Pass | Nodes | Survivors | Finished |
|---|---:|---:|---|
| main | 44,399,176 | 98 | 2026-11-02 |
| tail | 25,117,144 | 36 | 2026-11-03 |
| tail2 | 2,793,246 | 0 | 2026-11-04 |

`n4_verify_chain.py` on NumPy 2.4.1 prints `CHAIN OK`. The theorem is
\[
R^*\le R_{\mathrm{opt}}(4)<\mathrm{fl}(R^*)+0.01=1.0734400235777521,
\]
with the paper lemmas (gauge, caps, Tammes for four points, motion, monotonicity, compactness) and with the `ivsmax` rounding gap recorded in `N4_THEOREM.md`. There is no per-leaf kill certificate. Exact optimality is open.

The local collar shipped in `results/squares/n4_local_iv.json` has \(\rho_w=0.016169038107441098\). `N4_THEOREM.md` still quotes an earlier collar \(9.733\times 10^{-3}\). The JSON matches the later development entry \(1.617\times 10^{-2}\). The \(0.01\) theorem does not use the collar.

## What the old outline got wrong

The outline said the \(N=6\) far search had 0 survivors, and it said the \(N=4\) squares interval search at \(\eta=0.01\) was still running.

- **Six triangles.** `results/n6/n6_far.json` does not contain a finished search at the candidate angle. The object at \(\theta\approx 96.0002279457552^\circ\) has `"complete": false` and a status string beginning `INCOMPLETE`. A `survivors` field of 0 on an unfinished run is not a zero-survivor theorem. The same file records finished runs at \(99^\circ\), \(98^\circ\), \(97^\circ\), and \(96.5^\circ\) with 0 survivors outside a collar. Those runs do not prove optimality of the candidate. The local certificate is `results/n6/n6_local.json`. Its `rigor_note` says the arithmetic is floating-point with explicit safety margins and Taylor remainders, not interval arithmetic. Global optimality of six triangles is a later paper.
- **Four squares.** The \(\eta=0.01\) interval search finished on 2026-11-04 with 0 survivors on the last pass, as in the table above.

## Left for a later paper

1. Discharge `hRed` inside Lean, including a leaf log of the \(N=5\) search. No such log is in this repository. The development notes say `n5_far.py` does not keep one.
2. Finish a global search for six triangles at the candidate angle.
3. Prove \(R_{\mathrm{opt}}(4)=R^*\) for squares, or prove that the gap \(R^*<R<R_T\) outside the local neighbourhood is empty.
4. The three-square spin is the Lean theorem `SquaresN3.n3_squares_forced_axis`, recorded in `manuscripts/squares.md`.
5. The eight-triangle classification is the Lean pair `N8.n8_classification` and `N8.n8_corner_to_corner_octahedron`. The argument is `docs/N8_CLASSIFICATION.md`.
6. Choose a license and a journal. Some Lean headers mention Apache 2.0. The source archive had no `LICENSE` file, and this repository does not add one.
