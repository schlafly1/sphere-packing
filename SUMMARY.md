# Publication summary

This file says what is proved in the repository, and what is still open. Lean names, build instructions, and the axiom check are in [`README.md`](README.md), [`VERIFY.md`](VERIFY.md), and [`docs/LEAN.md`](docs/LEAN.md).

## Equilateral triangles, \(N=2,3,4\)

Manuscript: `manuscripts/n234-triangles.md` and `manuscripts/n234-triangles.tex`.

Lean proves the sharp bound and attainment for \(N=3\) and \(N=4\) with no extra hypothesis (`SeparationBound.lean`). The \(N=4\) bound restricts a four-triangle packing to three triangles and does not assume Girard's formula. The manuscript also gives a Girard proof of the same \(N=4\) bound. Both arguments are in the sources. Lean proves uniqueness for \(N=4\) (`n4_uniqueness`) and the classification of maximal \(N=3\) packings into two distinct classes (`n3_classification`, `classI_not_map_classII`).

\(\theta^*(2)=180^\circ\) is the interior angle, attained by degenerate opposite hemispheres. That is Proposition 1.2 and the Lean file `TrianglesN2.lean`. `girard_area_bound_n2` still takes the area inequality as a hypothesis. A rotation of an arbitrary pole is not constructed. The path-component statement for the two \(N=3\) classes is not a named Lean declaration. The saddle and anti-optimum algebraic identities listed in the manuscript's Lean section are Lean theorems in `N3Optimal.lean`. The packing-level \(N=3\) saddle theorems (Farkas certificates, first-order contact derivatives, and the not-a-local-maximum or minimum families) are in `lean/SphereTriangles/N3Saddles.lean`, formalized in Lean 4.35 with no `sorry` and only the standard axioms. Contact completeness of the listed tight contacts is still a SymPy check, not a Lean theorem (`programs/n3_saddles/contact_completeness.py`).

## Equilateral triangles, \(N=5\)

Manuscript: `manuscripts/n5-triangles.md` and `manuscripts/n5-triangles.tex`.

- Lean, standard axioms: the \(C_{3h}/K_{2,3}\) packing exists at edge cosine \(-1/8\), i.e. \(\cos\theta=-1/7\), with coordinates in \(\mathbb{Q}(\sqrt{3})\) (`n5_existence_at_optimal_angle`). The local Positivstellensatz, the shrinking argument (`N5Shrink.exists_shrink`), and the soundness lemmas for the pruning rules are also unconditional.
- Lean, modulo `native_decide` (8,108 compiled checks): every packing at edge cosine \(-1/8\) is congruent, by an orthogonal map and a relabeling, to the \(C_{3h}/K_{2,3}\) packing (`N5Native.FullR1.n5_unique`, with the pose-level form `n5`). Axioms: `propext`, `Classical.choice`, `Quot.sound`, and one auxiliary axiom per `native_decide` call. The soundness of the checkers is proved in the kernel; the trust is that the compiled code evaluated the 8,108 checks correctly. The proof is the non-default Lean library `N5NativeProof` (about 556 core-hours). See `n5native/README.md`.
- Lean, modulo `native_decide`: the strict bound, no packing with edge cosine \(<-1/8\) (`N5Native.FullR1.n5_no_packing_below`), and the whole theorem in the `SphereTriangles` form (`n5_optimal`: existence, the bound, and `CongruentPacking P optimalK23Packing` for every packing at \(-1/8\)). A packing with edge cosine \(c\) exists iff \(-1/8\le c<1\) (`n5_nonempty_iff`). The bound follows from uniqueness by shrinking the triangles of a larger packing: the shrunk packing would have no touching triangles, but the unique packing at \(-1/8\) does. `n5_hRed` proves the hypothesis `hRed : GlobalToLocalReduction` of the default-build theorems `n5_sharp_upper_bound`, `n5_uniqueness_at_optimal_angle` and `n5_equilateral_spherical_triangles_sharp_bound` (`n5_main` is the last one applied to it).
- The Python far search that used to be cited as the instance of `hRed` (`n5_far.py`, summary `results/n5/n5_far.json`) had a soundness bug in one pruning cut, found on November 11, 2026, so its archived run did not certify the far region. It was removed; see `docs/HISTORY.md`. `programs/n5/n5_local.py` (the spin bridge into the \(2.65^\circ\) cube) and `programs/n5/n5_exact_verify.py` are kept.

The natural-number fields `far_boxes_verified` and `peel_boxes_verified` on the Lean structure `GlobalBranchAndBoundCertificate` are default values. They are not a proof that those boxes were searched. On 21 November 2026, `leanchecker -v --fresh N5Native.FullR1.N5` replayed the cell import tree and the theorems `n5` and `n5_unique` through the kernel on one machine; the replay accepts `native_decide` as axioms and does not re-run the compiled checks (`n5native/results/lean4checker.txt`). On 22 November 2026, `leanchecker -v --fresh N5Native.Optimal` replayed the optimality module and its import tree, including `n5_optimal`, `n5_no_packing_below`, `n5_nonempty_iff` and `n5_hRed`, on a second machine (ARM64 Linux; exit 0, wall 7,475.2 s, peak 17.59 GiB), with the same treatment of `native_decide`.

## Equilateral triangles, \(N=8\)

Not a separate manuscript. Lean proves `N8.n8_sharp_bound` (edge cosine at least \(0\), attained by the coordinate octants) and `N8.n8_not_unique` (a twist by the angle with cosine \(3/5\) is a second maximal packing, not the orthogonal image of the octants). `N8.n8_cover` says that at edge cosine \(0\) the eight closed cones cover \(\mathbb{R}^3\).

The classification is `N8.n8_classification` in `N8ClassMain.lean`, with the argument written in `docs/N8_CLASSIFICATION.md`: every packing at edge cosine \(0\) is a twisted octahedron. After an orthogonal map, the vertex sets are the four upper coordinate octants and the four lower coordinate octants rotated about the \(z\)-axis by an angle with cosine \(c\) and sine \(s\), \(c^2+s^2=1\). Corner-to-corner packings are exactly the case \(c=0\) or \(s=0\), i.e. the regular octahedron, which is `N8.n8_corner_to_corner_octahedron`. The T-junction branch is closed by filling the quarter an edge leaves open (`N8.se_of_apex0`) and reading the partner's link. Axioms of both theorems: `propext`, `Classical.choice`, `Quot.sound`.

## Equilateral triangles, \(N=19\)

Lean proves `N19Opt.n19opt_beats_ico`: an exact packing of 19 equilateral triangles with edge cosine `cFeas` \(<1/\sqrt5\) and vertex angle \(\theta=\arccos(cFeas/(1+cFeas))>2\pi/5\), so the icosahedron minus a face (\(\theta=72^\circ\)) is not maximal. The decimal \(\theta\approx 72.0289377397^\circ\) is a numerical conversion of that Lean angle, not a Lean decimal theorem. An earlier rational packing is `N19.n19_exists` (edge cosine \(37618800/84254041<1/\sqrt5\), \(\theta\approx 72.0207^\circ\)); integer checks use `decide +kernel` (no `native_decide`). Lean also proves that the icosahedron minus a face is not a local maximum: `N19Local.ico19_not_locally_optimal` and the explicit family `ico19_family` (`lean/SphereTriangles/N19Local.lean`, standard axioms). In an explicit collar around the best known packing, Lean proves an isolated strict local maximum (`N19Opt.Kz.collar_strict_max`, `N19Opt.Kz.collar_isolated`; see `programs/n19_local/README.md`). The upper bound \(\theta^*(19)\le 60^\circ+240^\circ/19\approx 72.63^\circ\) is the area bound (paper, not a named Lean theorem). The conjecture is \(\theta^*(19)=\theta_s=72.028937739719986429\ldots^\circ\). Global maximality is not proved. Data in `programs/n19_triangles` and `programs/n19_local`.

## Regular squares, \(N=3\), \(N=4\), \(N=5\), and \(N=6\)

Manuscript: `manuscripts/squares.md` and `manuscripts/squares.tex`, together with the Lean files `SquaresN3.lean`, `SquaresN5.lean`, and `SquaresN6.lean`. Development notes: `docs/squares/N3_PROOF.md`, `docs/squares/N4_THEOREM.md`, and `docs/squares/N4_PROOF.md`.

\(N=3\) bound, attainment, center equality, and the forcing of each spin are unconditional Lean theorems. `SquaresN3.n3_squares_forced_axis` says that at equality every frame has an axis along the inward tangent of each neighboring cap. If it does not, the contact point lies in the open square and a push into the neighboring cap lies in both open squares. A quarter-turn of the frame does not change the square, and the two neighbors determine the same axis, so the square is the prism square once the centers are placed. The centers are the equilateral triple already given by `n3_squares_equality_centres`, so the packing is the prism up to an orthogonal map. Axioms of the spin theorem: `propext`, `Classical.choice`, `Quot.sound`. The flat estimates \(r d^2/2\) and \(r d^2/8\) are not the spherical penetration; on the unit sphere the contact point crosses the turned edge by \((\sqrt{3}/4)(1-\cos d)\).

\(N=5\): `SquaresN5.n5_squares_bound`, `n5_squares_attained`, and `n5_squares_sharp` give \(\cos^2 R\ge 1/3\), attained by the cube minus one face (via `no_five_pairwise_neg`). Those three names are unconditional Lean theorems. Uniqueness up to rotation is a paper proof in the announcement, not Lean.

\(N=6\): `n6_squares_bound` and `n6_squares_attained` give \(\cos^2 R\ge 1/3\), attained by the cube. `n6_squares_cube` and `n6_squares_unique` in `SquaresN6Unique.lean` classify every equality packing as that cube in an orthonormal frame and compare two such packings by the orthogonal map `frameMap`. Reversing one frame vector when the determinant is \(-1\) makes the map a rotation and does not change the cube. Axioms of those four theorems: `propext`, `Classical.choice`, `Quot.sound`.

\(N=4\): \(R^*=\arctan\sqrt{1+\sqrt{5}}\), so \(\cos^2 R^*=\sqrt{5}-2\). The exact packing is checked by `programs/squares/n4_upper_exact.py`. The interval search finished. The three passes described in `manuscripts/squares.md` are the files in `results/squares/`:

| Pass | Nodes | Survivors | Finished |
|---|---:|---:|---|
| main | 44,399,176 | 98 | 2026-11-02 |
| tail | 25,117,144 | 36 | 2026-11-03 |
| tail2 | 2,793,246 | 0 | 2026-11-04 |

`n4_verify_chain.py` on NumPy 2.4.1 prints `CHAIN OK`. The computational result (not a theorem) is
\[
R^*\le R_{\mathrm{opt}}(4)<\mathrm{fl}(R^*)+0.01=1.0734400235777521,
\]
with the paper lemmas (gauge, caps, Tammes for four points, motion, monotonicity, compactness) and with the `ivsmax` rounding gap recorded in `manuscripts/squares.md`. There is no per-leaf kill certificate. Exact maximality is a conjecture and is open.

**Lean reduction for \(N=4\) (December 9, 2026).** With realfp's campaign (`schlafly1/realfp`, commit 7920c89) the upper bound \(R_{\mathrm{opt}}(4)<R_T\le R_0+1/100\), \(R_T=4834344090189339/2^{52}\), is a Lean theorem modulo one paper lemma. `FourSquares.GaugeLemma` (rotation, reflection, relabeling, closest pair, inscribed cap, Tammes' theorem for four points) is the only hypothesis. `FourSquares.not_admissible_of_atomCover` shows, with standard axioms only, that an admissible configuration falsifies each of realfp's 59 overlap atoms (5 `minpair`, 6 `mid`, 48 `vert`); `no_packing_at_RT_realfp`, `circumradius_lt_RT_realfp` and `circumradius_lt_R0_add_realfp` (standard axioms) take `AtomCover`, two box facts and `hRT` as hypotheses. In `lean-realfp/` (Lean 4.36) `FourSqRealfp.circumradius_lt_RT` and `circumradius_lt_R0_add'` discharge them: the box facts and `RT_le_R0_add` by `interval` (standard axioms), and `AtomCover` by realfp's widest-split campaign (4096 chunks, one pass, 46.8M nodes, 23.2M leaves, 1 h 49 min on 32 threads), which uses `native_decide` and adds 11 axioms (`FourSqRealfp.Pilot4c.G000.ok` ... `G010.ok`). This replaces the 5040 Python certificates (78.7M nodes, 7.5 GB) of `manuscripts/four-squares-certified/`, which stay in the repository for comparison and whose Lean reduction is conditional on `CertificateFacts`. The bound is a theorem only given the gauge lemma and the 11 `native_decide` axioms. Exact maximality is still open.

The local collar shipped in `results/squares/n4_local_iv.json` has \(\rho_w=0.016169038107441098\). An earlier development note quoted \(9.733\times 10^{-3}\); the manuscript follows the JSON. The \(0.01\) result does not use the collar.

## Equilateral triangles, \(N=20\)

The area bound gives \(\theta^*(20)=72^\circ\), attained by the regular icosahedron. The inequality is also a Lean theorem, `RP2.s2_ico_bound`. Uniqueness up to rotation is a paper proof in the announcement (theorem on twenty triangles), not Lean: equality forces a tiling; a vertex cannot lie inside another triangle's edge, because around a vertex the angles satisfy \(360^\circ=72^\circ a+180^\circ b\) with \(a\ge1\), and if \(b=1\), the remaining \(180^\circ\) would be a multiple of \(72^\circ\); so the tiling is edge-to-edge, and it is determined by any one triangle.

## Regular pentagons and regular \(n\)-gons

Announcement, sections on pentagons and \(n\)-gons; the Lean statements for three polygons are described in `manuscripts/three-polygons-lean/three_polygons_lean.tex` (and `.pdf`). Lean libraries `NGonN3` (including `NGonN3/Many`) and `PentagonN3`. All Lean theorems here use only the standard axioms.

- Three regular \(n\)-gons, every \(n\ge3\): sharp bound \(\tan R^*=\sqrt{1-2\cos(2\pi\lfloor n/2\rfloor/n)}/\cos(\pi/n)\), attainment, uniqueness for even \(n\), and exactly two classes for odd \(n\) (`NGonN3.n3_ngon_packing_theorem`). Three pentagons: \(R^*=\arctan 2\), two classes (also `PentagonN3`).
- Two regular \(n\)-gons: \(R^*=90^\circ\), opposite hemispheres (`NGonN3.two_ngon_*`). This includes pentagons, \(N=2\).
- Four regular \(n\)-gons: \(\tan R\cos(\pi/n)\le\sqrt2\); for \(3\mid n\) attained by the tetrahedron faces and unique up to rotation (`four_ngon_*`). For \(3\nmid n\) the bound is not attained (paper).
- Five and six regular \(n\)-gons: \(\tan R\cos(\pi/n)\le1\). Six: for \(4\mid n\) attained by the cube and unique (`six_ngon_*`); for \(4\nmid n\) not attained (paper). Five: for \(4\mid n\) attained by the cube minus a face (`five_ngon_*`). On paper, five \(n\)-gons attain the bound exactly when \(n\) is even, and the maximal classes correspond to partitions \(n=a+b+c\) with \(a,b,c\ge n/4\); so the maximum is not unique for \(n=8\) (two classes), \(12\) (three), or \(14\) (two).
- Eleven and twelve regular \(n\)-gons, \(5\mid n\): \(\tan R^*=(\sqrt5-1)/(2\cos(\pi/n))\), the dodecahedron faces (minus one), unique. Paper proof from the Tammes theorems for 11 and 12 points, not Lean. For pentagons this is \(R^*=\arctan(3-\sqrt5)\).

## Equilateral triangles on \(\mathrm{RP}^2\)

Lean (`lean/RP2`): sharp bounds for \(N=1,2,3,4,10\), the classifications for \(N=2,3\), and the octahedron for \(N=4\). Uniqueness for \(N=10\) (the regular icosahedron) is a paper proof, not Lean: the 20 lifts form a maximal packing of twenty triangles on \(S^2\). \(N=5\) has only a numerical best packing. \(N=9\) is conjectured to be \(72^\circ\) (the icosahedron minus an antipodal pair of faces); the area bound gives only \(11\pi/27\approx73.33^\circ\).

## Six triangles

`results/n6/n6_far.json` does not contain a finished search at the candidate angle. The object at \(\theta\approx 96.0002279457552^\circ\) has `"complete": false` and a status string beginning `INCOMPLETE`. A `survivors` field of 0 on an unfinished run is not a zero-survivor theorem. The same file records finished runs at \(99^\circ\), \(98^\circ\), \(97^\circ\), and \(96.5^\circ\) with 0 survivors outside a collar. Those runs do not prove maximality of the candidate. The local certificate is `results/n6/n6_local.json`. Its `rigor_note` says the arithmetic is floating-point with explicit safety margins and Taylor remainders, not interval arithmetic. Global maximality of six triangles is open.

## Left open

1. Finish a global search for six triangles at the candidate angle.
2. Prove \(R_{\mathrm{opt}}(4)=R^*\) for squares, or prove that the gap \(R^*<R<R_T\) outside the local neighborhood is empty.
3. Prove or refute the conjecture for seven triangles (the octahedron minus a face) and for nine triangles on \(\mathrm{RP}^2\). An external proof of both parts of the seven-triangle conjecture was announced by Hekai Wu, [*Optimal packings of seven equilateral spherical triangles*](https://hexagonmath.org/2612.06665v1) (Hexagon:2612.06665v1, December 23, 2026); Lean 4 sources: [WHK1453/seven-spherical-triangles at commit `1366b1c`](https://github.com/WHK1453/seven-spherical-triangles/tree/1366b1cf2c3998a816a3e08e4e5e3629ad97d4d5).
4. Formalize the paper uniqueness proofs (twenty triangles, ten triangles on \(\mathrm{RP}^2\), five squares) and the strictness results for four, five, and six \(n\)-gons.
5. Choose a journal. The repository is under the Apache License 2.0 (`LICENSE`). Copyright (c) 2026 Roger Schlafly.
