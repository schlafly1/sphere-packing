# Lean 4 Formalization (`SphereTriangles`)

This directory is a Lean 4 formalization (`leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2`) of packing congruent equilateral spherical triangles and congruent regular spherical squares on the unit sphere $S^2$. The proof files have no `sorry` and no custom `axiom`. `lake build` may still print linter warnings.

For five triangles, `SphereTriangles` proves existence of the $C_{3h}/K_{2,3}$ packing at edge cosine $-1/8$ (`n5_existence_at_optimal_angle`) and a local Positivstellensatz certificate (`local_uniqueness_from_positivstellensatz`); its statements `n5_sharp_upper_bound`, `n5_uniqueness_at_optimal_angle`, and `n5_equilateral_spherical_triangles_sharp_bound` assume `hRed : GlobalToLocalReduction`. Global uniqueness at $-1/8$ is proved, modulo `native_decide`, by `N5Native.FullR1.n5_unique` (libraries `N5Pilot`, `N5Far`, `N5F64`, `N5Native`; the full proof is the non-default target `N5NativeProof`, see `../n5native/README.md`). With the shrinking argument (`SphereTriangles/N5Shrink.lean`, `N5Optimal.lean`, standard axioms only), `N5Native/Optimal.lean` proves the strict bound `n5_no_packing_below`, the full theorem `n5_optimal`, and `hRed` itself (`n5_hRed`), also modulo `native_decide`. The manuscript value

$$\arccos\!\left(-\frac{1}{7}\right) = 2\arctan\!\left(\frac{2}{\sqrt{3}}\right)$$

is the angle of the existing packing. It is not an unconditional Lean upper bound in the default build.

Unconditional Lean results also include triangles for $N=2$, $N=3$ (bound, classification, and Class I distinct from Class II), $N=4$ (bound, tetrahedron, uniqueness), and $N=8$ (bound and twisted-octahedron classification, including the corner-to-corner octahedron), and squares for $N=2$, $N=3$ (bound, attainment, centers, and forced axis, not a final congruence), and $N=6$ (the cube, up to an orthogonal map). The declaration table is in `../docs/LEAN.md`.

The same project also contains two libraries on three congruent regular spherical polygons. `NGonN3` proves, for every \(n\ge3\), the sharp bound \(R\le R^*(n)\) with \(\tan R^*(n)=\sqrt{1-2\cos(2\pi\lfloor n/2\rfloor/n)}/\cos(\pi/n)\) for circumradius \(0<R<\pi/2\), attainment, uniqueness up to rotation for even \(n\), and exactly two congruence classes for odd \(n\) (`NGonN3.n3_ngon_packing_theorem`). `PentagonN3` is the earlier proof of the case \(n=5\) (\(R^*=\arctan 2\), icosahedral and mixed classes). Both are unconditional, with axioms `propext`, `Classical.choice`, and `Quot.sound`. Their compared statements are in `ChallengeNGon.lean` / `SolutionNGon.lean` with `comparator_ngon.json`.

## Building & Verifying

With `elan` (`leanprover/lean4:v4.35.0-rc2`) on `PATH`:

```bash
cd lean
lake update
lake exe cache get
lake build
```

To inspect the foundational axioms used across all five modules (`Basic.lean`, `OptimalConfig.lean`, `LocalCertificate.lean`, `GlobalCertificate.lean`, and `Theorem.lean`) and confirm zero `sorryAx` and zero custom axioms:

```bash
lake env lean --stdin << 'LEAN'
import SphereTriangles.Basic
import SphereTriangles.OptimalConfig
import SphereTriangles.LocalCertificate
import SphereTriangles.GlobalCertificate
import SphereTriangles.Theorem

-- Layer 1: Exact Q(√3) K_{2,3} bipyramid construction & pairwise interior disjointness
#print axioms SphereTriangles.cramer3_identity
#print axioms SphereTriangles.disjoint_of_edge_separates
#print axioms SphereTriangles.disjoint_of_plane_separates
#print axioms SphereTriangles.optimalK23Packing
#print axioms SphereTriangles.n5_existence_at_optimal_angle

-- Layer 2: Exact Q(√3) Positivstellensatz local uniqueness certificate & spin bridge identities
#print axioms SphereTriangles.jacobian_right_null
#print axioms SphereTriangles.jacobian_left_null
#print axioms SphereTriangles.shape_slope_exact
#print axioms SphereTriangles.flex_curvature_exact
#print axioms SphereTriangles.positivstellensatz_quadratic_identity
#print axioms SphereTriangles.cubic_flex_cancellation
#print axioms SphereTriangles.multiplier_pos_on_cube_3deg
#print axioms SphereTriangles.multiplier_pos_on_cube_2p65deg
#print axioms SphereTriangles.local_uniqueness_from_positivstellensatz
#print axioms SphereTriangles.local_uniqueness_from_positivstellensatz_2p65deg
#print axioms SphereTriangles.stage2_combined_F0_gradient
#print axioms SphereTriangles.stage2_combined_F1_gradient
#print axioms SphereTriangles.stage2_combined_F2_gradient
#print axioms SphereTriangles.stage2_spin_isolation_m0
#print axioms SphereTriangles.stage2_spin_isolation_m1
#print axioms SphereTriangles.stage2_spin_isolation_m2
#print axioms SphereTriangles.verifiedLocalCertificate

-- Layer 3: Global branch-and-bound, AC-3 spin pruning, and main theorem synthesis
#print axioms SphereTriangles.cosEdgeFromCosTheta_optimal
#print axioms SphereTriangles.cosCircumradiusSq_optimal
#print axioms SphereTriangles.cosTwoCircumradius_optimal
#print axioms SphereTriangles.cosTwoInradius_optimal
#print axioms SphereTriangles.cosEdgeFromCosTheta_strictMono
#print axioms SphereTriangles.mem_openInterior_of_pos_barycentric
#print axioms SphereTriangles.lipschitz_box_overlap_sound
#print axioms SphereTriangles.bilinear_four_corner_gt
#print axioms SphereTriangles.ac3PruneSchedule_sound
#print axioms SphereTriangles.ac3_empty_domain_infeasible
#print axioms SphereTriangles.ac3BoolCertificate_sound
#print axioms SphereTriangles.example_ac3_infeasible
#print axioms SphereTriangles.branch_and_bound_cover_sound
#print axioms SphereTriangles.collar_peel_lt_bridge_lt_positivstellensatz
#print axioms SphereTriangles.verifiedGlobalCertificate
#print axioms SphereTriangles.n5_sharp_upper_bound
#print axioms SphereTriangles.n5_uniqueness_at_optimal_angle
#print axioms SphereTriangles.n5_equilateral_spherical_triangles_sharp_bound
LEAN
```

## Project Layout & Verification Status

- `lean-toolchain` & `lakefile.lean`: Lake configuration targeting Lean `v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`.
- `SphereTriangles/Basic.lean` (**Complete — 0 `sorry`, 0 custom `axiom`**):
  - Defines `Vec3`, inner product `dot`, cross product `cross`, scalar triple product `det3`, and `UnitSphere`.
  - Defines `SphericalTriangle` as an ordered triple of positively oriented unit vertices (`det3 > 0`) together with its three inward edge normals $n_k = v_{k+1} \times v_{k+2}$, closed half-space intersection `closedRegion`, and open half-space intersection `openInterior`.
  - Proves the 3D Cramer / dual-basis polynomial identity (`cramer3_identity`):
    $$\det(v_0, v_1, v_2)\,\langle n, x\rangle = \langle v_1 \times v_2, x\rangle\,\langle n, v_0\rangle + \langle v_2 \times v_0, x\rangle\,\langle n, v_1\rangle + \langle v_0 \times v_1, x\rangle\,\langle n, v_2\rangle.$$
  - Proves `dot_nonpos_of_mem_openInterior`, `dot_pos_of_mem_openInterior`, `disjoint_of_edge_separates`, `disjoint_of_plane_separates`, and `DisjointInteriors.symm`.
  - Defines `FiveTrianglePacking`.
- `SphereTriangles/OptimalConfig.lean` (**Complete — 0 `sorry`, 0 custom `axiom`**):
  - Defines the exact algebraic vertex coordinates `v_TN, v_TS, v_E0, v_E1, v_E2` in $\mathbb{Q}(\sqrt{3})$ at $\cos\theta^* = -1/7$ ($\cos a^* = -1/8$).
  - Constructs the five `SphericalTriangle` instances `T_N, T_S, E_0, E_1, E_2` (`unit_vertices` and `pos_oriented` with $\det = 9\sqrt{3}/16 > 0$).
  - Proves `T_N_equilateral`, `T_S_equilateral`, `E_0_equilateral`, `E_1_equilateral`, `E_2_equilateral`, and `optimalTriangles_equilateral` ($\cos a^* = -1/8$).
  - Proves all 10 pairwise interior-disjointness theorems (`disjoint_TN_TS`, `disjoint_TN_E0`, `disjoint_TN_E1`, `disjoint_TN_E2`, `disjoint_TS_E0`, `disjoint_TS_E1`, `disjoint_TS_E2`, `disjoint_E0_E1`, `disjoint_E0_E2`, `disjoint_E1_E2`) and `optimalTriangles_pairwise_disjoint`.
  - Constructs `def optimalK23Packing : FiveTrianglePacking optimalCosEdge`.
- `SphereTriangles/LocalCertificate.lean` (**Complete — 0 `sorry`, 0 custom `axiom`**):
  - Defines the 12-D intrinsic tangent perturbation space `Vec12` and $12 \times 12$ matrices `Mat12` around the $C_{3h} / K_{2,3}$ optimum (`x = (a_S, b_S, c_S, a_0, b_0, c_0, a_1, b_1, c_1, a_2, b_2, c_2)`).
  - Formalizes the exact $\mathbb{Q}(\sqrt{3})$ Jacobian $J$, weighted Lagrangian Hessian $L_{xx} = \sum_{k=0}^{11} \lambda_k \nabla^2 g_k(0)$, Positivstellensatz multiplier matrix $K_0$, right nullvector $d_{\text{flex}} \in \ker J$ ($\|d_{\text{flex}}\|_2^2 = 11$), positive left nullvector $\lambda = (1,1,1,1,1,1,6,6,6,6,6,6)^T \in \ker(J^T)$, shape derivative $\partial g/\partial\rho$, and directional third-derivative matrix $D^3_{d,d}$.
  - Proves `jacobian_right_null` ($J d_{\text{flex}} = 0$), `jacobian_left_null` ($J^T \lambda = 0$), `first_order_lagrangian_stationarity` ($\lambda^T J x = 0$), `shape_slope_exact` ($-\langle\lambda, \partial g/\partial\rho\rangle = 315/4 > 0$), and `flex_curvature_exact` ($-d^T L_{xx} d = 105\sqrt{3}/4 > 0$).
  - Proves the **Exact 12-Variable Positivstellensatz Quadratic Identity** (`positivstellensatz_quadratic_identity`):
    $$\frac{1}{2} x^T L_{xx} x - (J x)^T (K_0 x) = -\frac{105\sqrt{3}}{88}\left(\frac{\langle d, x\rangle^2}{11} + \frac{11}{5}\left(\|x\|_2^2 - \frac{\langle d, x\rangle^2}{11}\right)\right),$$
    establishing exact cross-term cancellation between $\mathbb{R} d$ and $d^\perp$ and strict negative definiteness (`positivstellensatz_quadratic_eq_zero_iff`) as a polynomial identity over $\mathbb{Q}(\sqrt{3})[x_0,\dots,x_{11}]$.
  - Proves `cubic_flex_cancellation` ($\frac{1}{6} \lambda^T D^3_{d,d} - \frac{1}{2} (K_0 d)^T H_{0,d,d} = 0$ componentwise in $\mathbb{Q}(\sqrt{3})$).
  - Proves exact row-wise $\ell_1$ Hölder bounds for $K_0$ (`mulVec12_K0_le_row_l1`) and componentwise positivity of $\Lambda(x) = \lambda - K_0 x$ on both $[-3.00^\circ, 3.00^\circ]^{12}$ ($\Lambda_k(x) \ge 0.055536 > 0$, `multiplier_pos_on_cube_3deg`) and $[-2.65^\circ, 2.65^\circ]^{12}$ ($\Lambda_k(x) \ge 0.165723 > 0$, `multiplier_pos_on_cube_2p65deg`).
  - Proves positive definiteness of the $2 \times 2$ comparison matrix $M$ on $[-3.00^\circ, 3.00^\circ]^{12}$ ($\det_2(M) \ge 0.276006 > 0$) and $[-2.65^\circ, 2.65^\circ]^{12}$ ($\det_2(M) \ge 1.931577 > 0$), and proves `local_uniqueness_from_positivstellensatz` and `local_uniqueness_from_positivstellensatz_2p65deg`: any contact-feasible perturbation $g \ge 0$ with $\Delta\rho \ge 0$ satisfying the Taylor-Positivstellensatz upper bound forces $\Delta\rho = 0$ and $x = 0$.
  - Proves the exact Stage-2 spin-bridge gradient cancellation identities (`stage2_paired_gradient_p1_m0..m2`, `stage2_paired_gradient_p2_m0..m2`, `stage2_combined_F0..F2_gradient`, and `stage2_spin_isolation_m0..m2`).
- `SphereTriangles/GlobalCertificate.lean` (**Complete — 0 `sorry`, 0 custom `axiom`**):
  - Proves the exact spherical trigonometric identities and strict monotonicity of $\cos a(\theta)$, $\cos^2 R(\theta)$, $\cos(2R(\theta))$, and $\cos(2r(\theta))$ around $\cos\theta^* = -1/7$ (`cosEdgeFromCosTheta_optimal`, `cosCircumradiusSq_optimal`, `cosTwoCircumradius_optimal`, `cosTwoInradius_optimal`, `cosEdgeFromCosTheta_strictMono`, `cosCircumradiusSq_lt_of_lt_optimal`, `cosTwoInradius_lt_of_lt_optimal`).
  - Proves barycentric interior-point membership (`mem_openInterior_of_pos_barycentric`) and soundness of Lipschitz midpoint-penetration box overlap pruning (`not_disjointInteriors_of_common_interior_point`, `lipschitz_box_overlap_sound`).
  - Proves the 4-corner bilinear envelope lemma (`bilinear_four_corner_gt`) used by the former Python search `n5_far.py` (removed; `docs/HISTORY.md`) to prune colatitude rectangles $[t_{i,\text{lo}}, t_{i,\text{hi}}] \times [t_{j,\text{lo}}, t_{j,\text{hi}}]$.
  - Proves soundness of single-step and multi-step AC-3 arc-consistency spin-domain pruning (`ac3PruneArc_sound`, `ac3PruneSchedule_sound`, `ac3_empty_domain_infeasible`), implements a computable boolean AC-3 propagator (`ac3BoolPruneArc`, `ac3BoolPruneSchedule`, `ac3BoolDomainEmpty`) with its soundness theorem (`ac3BoolCertificate_sound`), The concrete toy 3-ring AC-3 certificate example (`example_ac3_certificate_verified`, `example_ac3_infeasible`) uses `native_decide` and lives in the non-default `Experimental` library (`Experimental/AC3Example.lean`).
  - Proves branch-and-bound partition soundness (`branch_and_bound_cover_sound`) and the strict collar hierarchy $2.62^\circ < 2.65^\circ < 3.00^\circ$ (`collar_peel_lt_bridge_lt_positivstellensatz`, `inCube_mono`, `inCube_3deg_of_inCube_2p65deg`).
- `SphereTriangles/Theorem.lean` (**Complete — 0 `sorry`, 0 custom `axiom`**):
  - Proves **Layer 1 Existence (`n5_existence_at_optimal_angle`)**: `Nonempty (FiveTrianglePacking optimalCosEdge)` unconditionally from `⟨optimalK23Packing⟩`.
  - Constructs **Layer 2 Verified Local Certificate (`verifiedLocalCertificate : LocalPositivstellensatzCertificate`)** and **Layer 3 Verified Global Foundations (`verifiedGlobalCertificate : GlobalBranchAndBoundCertificate`)**.
  - Proves **existence** (`n5_existence_at_optimal_angle`) with no extra hypothesis. The statements **`n5_sharp_upper_bound`**, **`n5_uniqueness_at_optimal_angle`**, and **`n5_equilateral_spherical_triangles_sharp_bound`** are proved from the hypothesis `GlobalToLocalReduction`, together with `local_uniqueness_from_positivstellensatz`. The hypothesis is proved, modulo `native_decide`, by `N5Native.FullR1.n5_hRed`.
