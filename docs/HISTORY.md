# History: superseded N = 5 material

The N = 5 theorem is now proved in Lean with `native_decide` (`n5native/README.md`). Three earlier routes to the
global part of the N = 5 proof were removed from the repository on November 21, 2026. They are in the git history:
the last commit that contains all of them is `3759f47`.

## The Python far search (`programs/n5/n5_far.py`)

`n5_far.py` (with `n5_bnb.py`, `n5_stage.py`, `n5_pair.py`) was a floating-point/interval branch-and-bound over the
far region, outside a 6° collar around the optimum, followed by a "collar peel" down to 2.62°. Its summary log was
`results/n5/n5_far.json` (13,235,121 boxes, 0 survivors at θ*). It was the instance of the Lean hypothesis
`hRed : GlobalToLocalReduction` in `SphereTriangles/Theorem.lean`; Lean never checked its boxes, and it kept no
per-leaf log.

**Erratum (found November 11, 2026).** In `FarBnB.filter_and_tighten`, for pairs (0, j) where both t₁ = hi
corners fail (`m_1hi`), the upper root of f(t₁) = (1 − cos t_j) cos t₁ − c_min sin t_j sin t₁ was computed with
the sign of (a, b) reversed, so `_root_dn` returned the root on the wrong side and the upper bound of t₁ could be
cut below the true root, deleting feasible boxes (with the fix, 1,132 boxes survive at depth 12 instead of 802).
So the archived θ* run does not certify the far region. The fix (an environment switch `N5_T1ROOT_OLD=1` kept the
old behavior) was on the branch `cursor/publication-repo-ca34` (commit `00bc010`, never merged; the branch was
deleted with this cleanup). The bug was found by a Lean per-face replay checker in the author's development
repository. The far run was not redone with the fix: the Lean proof below replaced it.

Removed: `programs/n5/n5_far.py`, `n5_bnb.py`, `n5_stage.py`, `n5_pair.py`, `results/n5/n5_far.json`. Kept:
`programs/n5/n5_exact_verify.py` (exact check of the optimal packing) and `programs/n5/n5_local.py` (the local
Positivstellensatz and spin bridge), which do not depend on the far search. `hRed` and the theorems that assume it
are still in `SphereTriangles`; `N5Native.FullR1.n5_hRed` now proves `hRed` (modulo `native_decide`), and
`N5Native.FullR1.n5_optimal` states the whole theorem. Until November 21, 2026, `lean/N5Pilot/SP` carried a copy
of the `SphereTriangles` definitions, so the two developments could not be imported together; the copy was
replaced by imports.

## The compiled far checker (`lean/n5check`, `n5far/`)

The first Lean route checked the certificate trees of the C++ far search (36,415 units, about 522 GiB compressed)
with a compiled Lean program `n5check`, built from the proved checker `N5Far.Comp`. It needed the certificate data
on every host and an estimated 180 to 850 core-days; it was stopped unfinished on November 21, 2026 (no unit had
been rejected), after the `native_decide` proof had finished. It would not have produced a Lean theorem
(the run was outside Lean, glued together by `n5far/dist/assemble.py`), only a "modulo compiled run" claim.

Removed: `lean/n5check/` (the checker program and its benchmark), `n5far/` (design notes `DESIGN.md`, the
per-host driver `run_n5check.py`, `assemble.py`, the ARM cross-build script, the authors' status script, the
kernel spot check `spot/` with its results — 40 random units, 1,545 pieces re-checked by the kernel, none
rejected — and development converters), and `n5far/N5FarFinal.lean`. Kept: `lean/N5Far/`, the proved checker
and `N5Far.farSearchClaimRoot_of_chk`, on which the 64-bit checker `lean/N5F64` and the native proof build.

## `native_decide` pilots (`lean/Experimental`)

The non-default library `Experimental` held the first attempts to load search data into Lean with
`native_decide` (`Certs/`, `EtaTest/`, `TableRows`, `CTDecode`), a toy AC-3 example (`AC3Example`) and a smoke test
for `FarEtaCert` (`FarEtaCertExample`). Nothing depended on it. Removed.

## The C++ far search and the collar peel

The C++ search `rfar` (which produced the certificates for `n5check`, and whose settings the untrusted planner
`lean/N5Native/Gen.lean` ports) and a later collar-peel run were never in this repository. Both are superseded.

## November 22, 2026: regular n-gons, and the uniqueness proofs for N = 20 and RP² N = 10

Commit `3918d8c` added `lean/NGonN3/Many`: Lean theorems for two, four, five, and six congruent regular
\(n\)-gons (bounds, attainment by the tetrahedron when \(3\mid n\) and by the cube when \(4\mid n\), and
uniqueness for four and six \(n\)-gons), 13 new statements in `ChallengeNGon.lean` and `comparator_ngon.json`, and 18
names in `docs/print_axioms.sh` (183 in the default build, 199 with the N = 5 checkers). The announcement gained the
paper proofs of uniqueness for twenty triangles and for ten triangles on RP² (formerly a conjecture), the theorem on
eleven and twelve \(n\)-gons, and a citation of Cohn's table of spherical codes. A structural check of the Comparator
definitions that predates this commit was not rerun and is no longer cited; Comparator runs are recorded in
`docs/LEAN.md`.
