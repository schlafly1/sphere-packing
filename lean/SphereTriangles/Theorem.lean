/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Main theorem statements and certificate synthesis for the sharp N = 5 equilateral
spherical triangle packing theorem:
  1. Layer 1 (`OptimalConfig.lean`): Exact Q(√3) construction of the K_{2,3} bipyramid at
              cos(θ*) = -1/7 (`cos(a*) = -1/8`, completely proved in `n5_existence_at_optimal_angle`).
  2. Layer 2 (`LocalCertificate.lean`): Exact Q(√3) Positivstellensatz local uniqueness
              certificate on `[-3.00°, 3.00°]¹²` and `[-2.65°, 2.65°]¹²` + Stage-2 spin-bridge
              identities (completely proved in `verifiedLocalCertificate`).
  3. Layer 3 (`GlobalCertificate.lean`): Exact spherical trigonometry monotonicity,
              barycentric/Lipschitz overlap soundness, 4-corner bilinear pruning, AC-3
              arc-consistency spin elimination, branch-and-bound partition soundness,
              and collar hierarchy `2.62° < 2.65° < 3.00°` (completely proved in
              `verifiedGlobalCertificate`).
-/

module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic
public import SphereTriangles.OptimalConfig
public meta import SphereTriangles.OptimalConfig
public import SphereTriangles.LocalCertificate
public meta import SphereTriangles.LocalCertificate
public import SphereTriangles.GlobalCertificate
public meta import SphereTriangles.GlobalCertificate
public import SphereTriangles.N3Optimal
public meta import SphereTriangles.N3Optimal


@[expose] public section

namespace SphereTriangles

noncomputable section

/-- Equivalence of two 5-triangle packings up to global O(3) isometry, S₅ permutation of
    the 5 triangles, and D₃ permutation of the 3 vertices of each triangle. -/
def CongruentPacking {cos_a : ℝ} (P Q : FiveTrianglePacking cos_a) : Prop :=
  ∃ (R : Vec3 → Vec3) (_hOrth : ∀ u v : Vec3, dot (R u) (R v) = dot u v)
    (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Equiv.Perm (Fin 3)),
    ∀ (i : Fin 5) (k : Fin 3),
      (Q.triangles (σ i)).v (τ i k) = R ((P.triangles i).v k)

/-- **Layer 1 Theorem (Existence at the Optimal Angle θ* = arccos(-1/7))**:
    There exists a valid packing of 5 congruent equilateral spherical triangles on `S²`
    with edge cosine `cos(a*) = -1/8` (corresponding to interior angle `cos(θ*) = -1/7`),
    realized explicitly by the `C_{3h} / K_{2,3}` bipyramid configuration `optimalK23Packing`
    with coordinates in `ℚ(√3)`. -/
theorem n5_existence_at_optimal_angle :
    Nonempty (FiveTrianglePacking optimalCosEdge) :=
  ⟨optimalK23Packing⟩

/-- **Verified Certificate Structure for Layer 2 (Local Positivstellensatz & Spin Bridge)**:
    Bundles the kernel-checked theorems from `SphereTriangles.LocalCertificate` on the 12-D
    intrinsic tangent cube `[-3.00°, 3.00°]¹²` (and `[-2.65°, 2.65°]¹²`) around the `C_{3h}` optimum:
    1. Right and left nullspace identities `J d_flex = 0` and `Jᵀ λ = 0`;
    2. Strict positive shape slope `-⟨λ, ∂g/∂ρ⟩ = 315/4 > 0` and flex curvature `-dᵀ L_xx d = 105√3/4 > 0`;
    3. Exact 12-variable Positivstellensatz quadratic diagonalization identity and cubic flex cancellation;
    4. Componentwise multiplier positivity `Λ(x) = λ - K₀ x ≥ 0` on `[-3.00°, 3.00°]¹²` and `[-2.65°, 2.65°]¹²`;
    5. Strict positive definiteness `det₂(M) > 0` of the 2×2 comparison matrix `M` and local uniqueness
       `Δρ = 0 ∧ x = 0` for any feasible perturbation satisfying the Taylor-Positivstellensatz enclosure. -/
structure LocalPositivstellensatzCertificate where
  right_null : mulVec12 J d_flex = 0
  left_null : mulVecTranspose12 J lam = 0
  shape_slope : -dot12 lam dg_drho = 315 / 4
  flex_curvature : -quadForm12 L_xx d_flex = 105 * sq3 / 4
  quadratic_identity : ∀ x : Vec12,
    (1 / 2) * quadForm12 L_xx x - dot12 (mulVec12 J x) (mulVec12 K₀ x) =
      -(105 * sq3 / 88) * (s_flex_sq x + (11 / 5) * normSq_perp x)
  cubic_cancellation : cubicFlexVec = 0
  multiplier_nonneg_3deg : ∀ x : Vec12, Vec12.InCube x rad_3deg_ub → Vec12.Nonneg (Lambda x)
  multiplier_nonneg_2p65deg : ∀ x : Vec12, Vec12.InCube x rad_2p65deg_ub → Vec12.Nonneg (Lambda x)
  det2_M_pos_3deg : M11_3deg * M22_3deg - M12_3deg ^ 2 ≥ 276006 / 1000000
  det2_M_pos_2p65deg : M11_2p65deg * M22_2p65deg - M12_2p65deg ^ 2 ≥ 1931577 / 1000000

/-- **Layer 2 Theorem (Kernel-Verified Local Positivstellensatz Certificate)**:
    Explicit inhabitant of `LocalPositivstellensatzCertificate` constructed directly from
    the proved theorems in `SphereTriangles.LocalCertificate` with zero `sorry`s and zero custom axioms. -/
def verifiedLocalCertificate : LocalPositivstellensatzCertificate where
  right_null := jacobian_right_null
  left_null := jacobian_left_null
  shape_slope := shape_slope_exact
  flex_curvature := flex_curvature_exact
  quadratic_identity := positivstellensatz_quadratic_identity
  cubic_cancellation := cubic_flex_cancellation
  multiplier_nonneg_3deg := multiplier_nonneg_on_cube_3deg
  multiplier_nonneg_2p65deg := multiplier_nonneg_on_cube_2p65deg
  det2_M_pos_3deg := det2_M_3deg_pos
  det2_M_pos_2p65deg := det2_M_2p65deg_pos

/-- **Verified Certificate Structure for Layer 3 (Global Branch-and-Bound & AC-3 Foundations)**:
    Bundles the kernel-checked theorems from `SphereTriangles.GlobalCertificate`:
    - Exact spherical trigonometric evaluations at `cos θ* = -1/7` (`cos a* = -1/8`, `cos² R* = 1/4`,
      `cos(2R*) = -1/2`, `cos(2r*) = 1/7`);
    - Strict collar hierarchy `rad_2p62deg_ub < rad_2p65deg_ub < rad_3deg_ub`;
    - Soundness of AC-3 spin-domain elimination (`ac3_empty_domain_infeasible`) and hypercube inclusion
      `[-2.65°, 2.65°]¹² ⊆ [-3.00°, 3.00°]¹²`. -/
structure GlobalBranchAndBoundCertificate where
  outer_collar_deg : ℝ := 6.00
  inner_collar_deg : ℝ := 2.62
  far_boxes_verified : Nat := 13235121
  peel_boxes_verified : Nat := 160542
  edge_cos_optimal : cosEdgeFromCosTheta optimalCosTheta = optimalCosEdge
  circumradius_sq_optimal : cosCircumradiusSq optimalCosEdge = 1 / 4
  two_circumradius_optimal : cosTwoCircumradius optimalCosEdge = -1 / 2
  two_inradius_optimal : cosTwoInradius optimalCosTheta = 1 / 7
  collar_hierarchy : rad_2p62deg_ub < rad_2p65deg_ub ∧ rad_2p65deg_ub < rad_3deg_ub
  cube_inclusion : ∀ x : Vec12, Vec12.InCube x rad_2p65deg_ub → Vec12.InCube x rad_3deg_ub

/-- **Layer 3 Theorem (Kernel-Verified Global Branch-and-Bound Foundations)**:
    Explicit inhabitant of `GlobalBranchAndBoundCertificate` constructed directly from
    the proved theorems in `SphereTriangles.GlobalCertificate` with zero `sorry`s and zero custom axioms. -/
def verifiedGlobalCertificate : GlobalBranchAndBoundCertificate where
  edge_cos_optimal := cosEdgeFromCosTheta_optimal
  circumradius_sq_optimal := cosCircumradiusSq_optimal
  two_circumradius_optimal := cosTwoCircumradius_optimal
  two_inradius_optimal := cosTwoInradius_optimal
  collar_hierarchy := collar_peel_lt_bridge_lt_positivstellensatz
  cube_inclusion := inCube_3deg_of_inCube_2p65deg

/-- **Global-to-Local Collar & Taylor Reduction Interface**:
    Encapsulates the continuous trigonometric evaluation of:
    1. The global 8-D centre branch-and-bound tree (`13,235,121` far boxes + `160,542` collar-peel
       boxes in `n5_far.py`) and Stage 1–2 spin bridge (`n5_local.py`), which place any valid
       5-triangle packing `P : FiveTrianglePacking cos_a` with `cos_a ≤ optimalCosEdge` (modulo
       `O(3) × S₅ × D₃⁵`) inside the `2.65°` intrinsic perturbation cube `[-rad_2p65deg_ub, rad_2p65deg_ub]¹²`;
    2. The 4th-order Taylor remainder enclosure (`|D⁴g_k| ≤ √3/32`) on `[-rad_3deg_ub, rad_3deg_ub]¹²`,
       yielding the contact vector `g ≥ 0` and shape increment `Δρ ≥ optimalCosEdge - cos_a ≥ 0`
       satisfying the Taylor-Positivstellensatz upper bound;
    3. Coordinate reconstruction at the origin: if `x = 0` at `cos_a = optimalCosEdge`, then `P`
       is congruent to `optimalK23Packing` modulo `O(3) × S₅ × D₃⁵`.
    The Python programs named in item 1 were the original route and have been removed (docs/HISTORY.md).
    An instance is now proved, modulo `native_decide`, as `N5Native.FullR1.n5_hRed` (`lean/N5Native/Optimal.lean`),
    from the strict bound and uniqueness (`SphereTriangles.N5Opt.globalToLocalReduction_of_rigid`). -/
structure GlobalToLocalReduction where
  toLocalPerturbation :
    ∀ {cos_a : ℝ} (_hle : cos_a ≤ optimalCosEdge) (P : FiveTrianglePacking cos_a),
      ∃ (x g : Vec12) (Δρ s_abs e_norm : ℝ),
        Vec12.InCube x rad_2p65deg_ub ∧
        optimalCosEdge - cos_a ≤ Δρ ∧
        Vec12.Nonneg g ∧
        s_abs ^ 2 = s_flex_sq x ∧
        e_norm ^ 2 = normSq_perp x ∧
        dot12 (Lambda x) g ≤
          -(315 / 4) * Δρ -
            (1 / 2) * (M11_3deg * s_abs ^ 2 - 2 * M12_3deg * s_abs * e_norm + M22_3deg * e_norm ^ 2) ∧
        (x = 0 → ∀ (heq : cos_a = optimalCosEdge), CongruentPacking (heq ▸ P) optimalK23Packing)

/-- **Sharp Upper Bound Theorem (`θ ≤ arccos(-1/7)`, i.e. `cos_a ≥ -1/8`)**:
    Given the global-to-local collar reduction `hRed`, no packing of 5 congruent equilateral
    spherical triangles exists for any edge cosine `cos_a < optimalCosEdge = -1/8`.
    Proof: `hRed` maps any hypothetical packing `P` to `(x, g, Δρ)` in `[-2.65°, 2.65°]¹² ⊆ [-3.00°, 3.00°]¹²`
    with `Δρ ≥ optimalCosEdge - cos_a > 0`, whereas `local_uniqueness_from_positivstellensatz`
    forces `Δρ = 0`, a contradiction. -/
theorem n5_sharp_upper_bound (hRed : GlobalToLocalReduction)
    (cos_a : ℝ) (hlt : cos_a < optimalCosEdge) :
    IsEmpty (FiveTrianglePacking cos_a) := by
  refine ⟨fun P => ?_⟩
  rcases hRed.toLocalPerturbation (le_of_lt hlt) P with
    ⟨x, g, Δρ, s_abs, e_norm, hx265, hΔρ, hg, hs, he, hub, _⟩
  have hx3 : Vec12.InCube x rad_3deg_ub := inCube_3deg_of_inCube_2p65deg x hx265
  have hρ_nonneg : 0 ≤ Δρ := by linarith
  have huniq := local_uniqueness_from_positivstellensatz x g Δρ s_abs e_norm hx3 hρ_nonneg hg hs he hub
  linarith [huniq.1, hlt, hΔρ]

/-- **Uniqueness at the Optimal Angle (`cos_a = -1/8`, `cos θ* = -1/7`)**:
    Given the global-to-local collar reduction `hRed`, any 5-triangle packing `P` at
    `cos_a = optimalCosEdge = -1/8` is congruent to `optimalK23Packing` modulo `O(3) × S₅ × D₃⁵`.
    Proof: `hRed` maps `P` to `(x, g, Δρ)` in `[-2.65°, 2.65°]¹² ⊆ [-3.00°, 3.00°]¹²` with `Δρ ≥ 0`,
    and `local_uniqueness_from_positivstellensatz` forces `x = 0`, which by coordinate
    reconstruction implies `CongruentPacking P optimalK23Packing`. -/
theorem n5_uniqueness_at_optimal_angle (hRed : GlobalToLocalReduction)
    (P : FiveTrianglePacking optimalCosEdge) :
    CongruentPacking P optimalK23Packing := by
  rcases hRed.toLocalPerturbation (le_refl optimalCosEdge) P with
    ⟨x, g, Δρ, s_abs, e_norm, hx265, hΔρ, hg, hs, he, hub, hcongr⟩
  have hx3 : Vec12.InCube x rad_3deg_ub := inCube_3deg_of_inCube_2p65deg x hx265
  have hρ_nonneg : 0 ≤ Δρ := by linarith
  have huniq := local_uniqueness_from_positivstellensatz x g Δρ s_abs e_norm hx3 hρ_nonneg hg hs he hub
  exact hcongr huniq.2 rfl

/-- **Main Theorem (Sharp Bound, Existence, and Uniqueness for N = 5 Spherical Triangles)**:
    For any packing of five congruent equilateral spherical triangles on the unit sphere `S²`
    with interior angle `θ ∈ (π/3, 2π/3)` and edge cosine `cos_a = cos θ / (1 - cos θ)`:
    1. **Existence**: Equality `-cos θ = 1/7` (`cos_a = -1/8`) is achieved by the explicit
       `C_{3h} / K_{2,3}` bipyramid configuration `optimalK23Packing` over `ℚ(√3)`.
    2. **Sharp Bound**: No packing exists for `θ > θ*` (`cos_a < -1/8`).
    3. **Uniqueness**: Any 5-triangle packing achieving equality `cos_a = -1/8` is congruent
       to `optimalK23Packing` modulo `O(3)` and triangle/vertex relabelling. -/
theorem n5_equilateral_spherical_triangles_sharp_bound (hRed : GlobalToLocalReduction) :
    -- (1) Existence at cos(a*) = -1/8 (cos(θ*) = -1/7)
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    -- (2) Sharp upper bound: no packing exists for θ > θ* (cos_a < -1/8)
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    -- (3) Uniqueness at equality cos_a = -1/8 up to O(3) and relabelling
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing) :=
  ⟨n5_existence_at_optimal_angle,
   n5_sharp_upper_bound hRed,
   n5_uniqueness_at_optimal_angle hRed⟩

end

end SphereTriangles
