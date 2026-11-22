# A Sharp Bound for Packing Five Congruent Equilateral Spherical Triangles on the Unit Sphere

**R. Schlafly**

> **Revision note (November 21, 2026).** Earlier drafts used a Python search, `n5_far.py`, for the global step.
> It had an unsound pruning cut and has been removed from the repository (`docs/HISTORY.md`). The global step
> is now a computation inside Lean (Section 4.5), and Theorem 1.1 is a Lean theorem (Section 5).

---

## Abstract

We determine the exact maximum size of five congruent non-overlapping equilateral spherical triangles that can be packed on the unit sphere $S^2$. Specifically, let $T_0, T_1, T_2, T_3, T_4 \subset S^2$ be five congruent equilateral spherical triangles with interior vertex angle $\theta \in (\pi/3, 2\pi/3)$, spherical edge length $a$, and circumradius $R$, whose open interiors are pairwise disjoint. We prove a three-part sharp theorem:

1. **Sharp Upper Bound**: The interior vertex angle satisfies
   $$-\cos\theta \le \frac{1}{7} \qquad\Longleftrightarrow\qquad \theta \le \theta^*(5) = \arccos\!\left(-\frac{1}{7}\right) = 2\arctan\!\left(\frac{2}{\sqrt{3}}\right) \approx 98.21321070173819^\circ,$$
   which is equivalent to spherical edge length $a \le \arccos(-1/8) \approx 97.18075578^\circ$, circumradius $R \le 60^\circ$, inradius $r \le \arctan(\sqrt{3}/2) \approx 40.89339465^\circ$, and surface area fraction $\frac{5(3\theta - \pi)}{4\pi} \le 79.610856\%$.
2. **Existence**: Equality $-\cos\theta = 1/7$ is achieved by an explicit closed-form triangular bipyramid configuration of point group symmetry $C_{3h}$ (order 6) and contact graph $K_{2,3}$, all 15 of whose vertex coordinates lie in the quadratic field $\mathbb{Q}(\sqrt{3})$.
3. **Uniqueness**: Any five-triangle packing on $S^2$ achieving $\theta = \theta^*(5)$ differs from this $C_{3h} / K_{2,3}$ configuration by a global orthogonal transformation in $\mathrm{O}(3)$, up to relabeling of the triangles and their vertices.

All three parts are Lean theorems. Existence (`n5_existence_at_optimal_angle` in `lean/SphereTriangles/Theorem.lean`) uses only the standard axioms. The whole theorem is `N5Native.FullR1.n5_optimal` in `lean/N5Native/Optimal.lean`. It rests, in addition, on $8{,}108$ computations certified with `native_decide`: a branch-and-bound search over the positions of the triangle centers, run as compiled Lean code (about $556$ core-hours). See Section 5 for exactly what this trusts.

The proof is computer-assisted and has four components: (i) an exact symbolic feasibility verification over $\mathbb{Q}(\sqrt{3})$ exhibiting explicit separating planes for all 10 triangle pairs (`programs/n5/n5_exact_verify.py`); (ii) an exact linear Positivstellensatz multiplier $\Lambda(x) = \lambda - K_0 x \in \mathbb{Q}(\sqrt{3})[x]^{12}$ on the 12-dimensional tangent cube $[-3.00^\circ, 3.00^\circ]^{12}$ around the optimum, which resolves a rank-11 Jacobian degeneracy caused by a 1-D $C_3$-symmetric twisting flex locked at second order with curvature $\kappa = 105\sqrt{3}/44$ (`programs/n5/n5_local.py`, proved in Lean in `LocalCertificate.lean`); (iii) a step from a collar of the optimum into the Positivstellensatz cube (a two-stage interval spin bridge in `programs/n5/n5_local.py`; in Lean, about $830$ kernel-checked modules of `lean/N5Pilot` starting from a $6^\circ$ collar); and (iv) a global 8-dimensional branch-and-bound search over the triangle centers, run inside Lean as $8{,}108$ `native_decide` computations (`lean/N5Native`, `n5native/README.md`), which shows that every packing at $\theta^*$ lies in the $6^\circ$ collar. We also document the two other jammed local maxima discovered during numerical optimization ($\theta_2 \approx 97.6283722^\circ$ and $\theta_3 \approx 97.6247189^\circ$), provide the three glTF models in `docs/viewer/models/`, and give the Lean status in Section 5. The two asymmetric local maxima are numerical; they are not certified.

---

## 1. Introduction

### 1.1 Problem Formulation and Spherical Trigonometry

A fundamental problem in discrete and spherical geometry asks how many congruent non-overlapping copies of a given spherical polygon can be placed on the unit sphere $S^2 = \{x \in \mathbb{R}^3 : \|x\|_2 = 1\}$, or dually, how large $N$ congruent copies can be made without intersecting in their open interiors.

Let $T \subset S^2$ be a geodesically convex equilateral spherical triangle with spherical side length $a \in (0, \pi)$ and interior vertex angle $\theta \in (\pi/3, 2\pi/3)$. By the spherical law of cosines for angles and sides of an equilateral triangle, $a$ and $\theta$ determine one another uniquely via
$$\cos a = \frac{\cos\theta}{1 - \cos\theta} \qquad\Longleftrightarrow\qquad \cos\theta = \frac{\cos a}{1 + \cos a}.$$
Let $c \in S^2$ denote the spherical circumcenter (and incenter) of $T$. Connecting $c$ to the three vertices $v_0, v_1, v_2$ of $T$ partitions $T$ into three congruent isosceles spherical triangles with apex angle $2\pi/3$ at $c$ and base angles $\theta/2$ at the vertices. Applying Napier's rules to the right spherical triangle formed by $c$, a vertex $v_k$, and the midpoint of an adjacent edge gives the circumradius $R \in (0, \pi/2)$ and inradius $r \in (0, \pi/2)$:
$$\cos^2 R = \frac{1 + \cos\theta}{3(1 - \cos\theta)} = \frac{1 + 2\cos a}{3}, \qquad \sin^2 R = \frac{2(1 - 2\cos\theta)}{3(1 - \cos\theta)} = \frac{2}{3}(1 - \cos a),$$
$$\tan r = \frac{1}{2}\tan R, \qquad \cos\frac{\theta}{2} = \frac{\sqrt{3}}{2}\cos r \qquad\Longleftrightarrow\qquad \cos^2 r = \frac{2(1 + \cos\theta)}{3}.$$
Whenever $\theta < 2\pi/3$ (so $R < \pi/2$), $T$ is strictly contained in the open hemisphere $\{x \in S^2 : \langle c, x\rangle > 0\}$ and coincides with the intersection of $S^2$ with three closed linear half-spaces in $\mathbb{R}^3$:
$$T = \left\{x \in S^2 : \langle n_k, x\rangle \ge 0 \text{ for } k \in \{0, 1, 2\}\right\}, \qquad n_k = v_{k+1} \times v_{k+2},$$
where indices are taken modulo 3 and $(v_0, v_1, v_2)$ is positively oriented ($\det(v_0, v_1, v_2) > 0$). By Girard's spherical excess formula, the surface area of $T$ is $\operatorname{Area}(T) = 3\theta - \pi$.

Given $\theta \in (\pi/3, 2\pi/3)$, let $N(\theta)$ denote the maximum number of congruent equilateral spherical triangles of interior angle $\theta$ that can be packed on $S^2$ with pairwise disjoint open interiors, and for each integer $N \ge 2$, let
$$\theta^*(N) = \sup\left\{\theta \in (\pi/3, 2\pi/3) : N(\theta) \ge N\right\}$$
be the maximum interior angle of $N$ non-overlapping congruent equilateral triangles on $S^2$.

### 1.2 Platonic Tiling Cases vs. the First Non-Tiling Case $N = 5$

When three equilateral spherical triangles meet at every vertex, $\theta = 2\pi/k$ for $k \in \{3, 4, 5\}$ produces the three equilateral Platonic tessellations of $S^2$:
- **$N = 4$ (Regular Tetrahedron)**: $\theta^*(4) = 120^\circ$ ($\cos\theta = -1/2$, $a = \arccos(-1/3) \approx 109.4712^\circ$, $100\%$ coverage).
- **$N = 8$ (twisted octahedron)**: $\theta^*(8) = 90^\circ$ ($\cos\theta = 0$, $a = 90^\circ$, $100\%$ coverage). Every packing at this angle is a twisted octahedron: after an orthogonal map, four octants fill one hemisphere and the opposite four are those octants rotated about the pole. A twist by a multiple of $90^\circ$ is the regular octahedron, and that is exactly the corner-to-corner case. The argument is `docs/N8_CLASSIFICATION.md`, and the Lean theorems are `N8.n8_classification` and `N8.n8_corner_to_corner_octahedron`.
- **$N = 20$ (Regular Icosahedron)**: $\theta^*(20) = 72^\circ$ ($\cos\theta = \frac{\sqrt{5}-1}{4}$, $a = \arccos(\frac{\sqrt{5}}{5}) \approx 63.4349^\circ$, $100\%$ coverage).

For $N = 2$, two hemispheres give $\theta^*(2) = 180^\circ$ ($a = 120^\circ$). Remarkably, for **$N = 3$**, even though three triangles of angle $120^\circ$ cover only $3/4$ of $S^2$, the optimal angle is locked at the tetrahedral value $\theta^*(3) = 120^\circ = \theta^*(4)$ ($a^* = \arccos(-1/3) \approx 109.4712^\circ$), attained by **two non-isometric global maximum classes** over $\mathbb{Q}(\sqrt{3})$: Class I $(F_0^+, F_1^+, F_2^+)$ (3 faces of the regular tetrahedron, $C_{3v}$, $2/8 = 25\%$ of lune states) and Class II $(F_0^+, F_1^+, F_2^-)$ (where the third triangle is flipped to the antipodal pole of its $120^\circ$ lune, $C_s$, $6/8 = 75\%$ of lune states), The bound, both classes, and their distinctness are proved in Lean (`n3_packing_cos_edge_ge`, `n3_classification`, `classI_not_map_classII`); see the companion paper on $N=2,3,4$. Thus, immediately above the tetrahedral threshold $N = 4$, the case **$N = 5$ is the first case whose optimal angle is a non-Platonic-tiling value**. Because five equilateral triangles cannot tile $S^2$ edge-to-edge without leaving uncovered lunes or polar regions, the optimal configuration for $N = 5$ is governed by nontrivial boundary contacts—specifically, vertices sliding along the interior of opposing geodesic edges—rather than vertex-to-vertex incidence.

### 1.3 Classical Upper Bounds for $N = 5$

Two classical geometric arguments provide immediate rigorous upper bounds on $\theta^*(5)$, both of which are more than $6^\circ$ above the true maximum:

1. **Girard Area Bound ($\theta < 108^\circ$)**:
   Since the five open interiors are disjoint, the total area of the five triangles cannot exceed the area $4\pi$ of $S^2$:
   $$5(3\theta - \pi) \le 4\pi \implies \theta \le \frac{3\pi}{5} = 108^\circ, \qquad -\cos\theta \le \frac{\sqrt{5}-1}{4} \approx 0.30901699.$$
2. **Tammes / Inscribed-Cap Bound ($\theta \le \arccos(-1/4) \approx 104.47751219^\circ$)**:
   Each equilateral triangle $T_i$ contains an open inscribed spherical cap of angular radius $r(\theta)$ centered at $c_i$. Because the triangles have disjoint interiors, their five inscribed caps are pairwise disjoint, so $\min_{0 \le i < j \le 4} d_{S^2}(c_i, c_j) \ge 2r(\theta)$. By the Tammes theorem for $N = 5$ points on $S^2$ (Schütte and van der Waerden [2], Fejes Tóth [3]), any five points on $S^2$ contain at least one pair at geodesic distance at most $90^\circ$. Hence $r(\theta) \le 45^\circ$, so $\cos r \ge 1/\sqrt{2}$ and
   $$\cos\frac{\theta}{2} = \frac{\sqrt{3}}{2}\cos r \ge \frac{\sqrt{6}}{4} \implies \cos\theta = 2\cos^2\frac{\theta}{2} - 1 \ge -\frac{1}{4}, \qquad \theta \le \arccos\!\left(-\frac{1}{4}\right) \approx 104.47751219^\circ.$$

### 1.4 Related Work

The study of optimal packings on $S^2$ dates back to Tammes's 1930 problem on pollen grains [1]. Complete solutions to the Tammes problem for $N$ spherical caps are known only for $N \in \{1,\dots,14\}$ and $N = 24$, through the work of Schütte and van der Waerden [2], Fejes Tóth [3], Danzer [7], Robinson [8], and Musin and Tarasov [4, 5]. Hales et al. [6] completed the formal proof of the Kepler conjecture (Flyspeck), establishing the modern paradigm for combining global branch-and-bound interval arithmetic, local nonlinear optimality certificates, and formal proof assistants.

Packing equilateral spherical triangles introduces three challenges absent from spherical caps:
1. **Orientation degrees of freedom ($\mathrm{SO}(3)$ vs. $S^2$)**: Each triangle carries a spin coordinate $\phi_i \in [0, 2\pi/3)$ in addition to its two center coordinates $(t_i, \psi_i) \in S^2$, enlarging the reduced configuration space for $N = 5$ from $2N - 3 = 7$ dimensions to $3(N - 1) = 12$ dimensions.
2. **Piecewise-smooth boundary contacts**: Two spherical triangles have 6 vertex-inside-triangle and 9 edge-crossing conditions, governed by 6 candidate edge-plane normals per pair.
3. **First-order flex degeneracy at the optimum**: As shown in Section 2.2 and Section 4.3, the optimal $N = 5$ configuration has 12 active vertex-on-edge incidences whose $12 \times 12$ Jacobian has rank 11 rather than 12. A 1-dimensional $C_3$-symmetric twisting mode leaves all 12 active constraints stationary to first order and is locked only at second order ($\kappa = 105\sqrt{3}/44 > 0$), defeating standard first-order interval linear programming near the optimum.

### 1.5 Statement of the Main Theorem

**Theorem 1.1 (Sharp Bound, Existence, and Uniqueness for $N = 5$ Equilateral Spherical Triangles).**
*Let $T_0, T_1, T_2, T_3, T_4 \subset S^2$ be five congruent equilateral spherical triangles with interior vertex angle $\theta \in (\pi/3, 2\pi/3)$, spherical side length $a$, circumradius $R$, and pairwise disjoint open interiors. Then:*
1. *(Sharp Bound)* $-\cos\theta \le 1/7$, *or equivalently* $\theta \le \theta^*(5) = \arccos(-1/7) = 2\arctan(2/\sqrt{3}) \approx 98.21321070173819^\circ$, $\cos a \ge -1/8$ ($a \le 97.18075578^\circ$), *and* $R \le 60^\circ$.
2. *(Existence)* *Equality $-\cos\theta = 1/7$ is achieved by the explicit $C_{3h}$-symmetric triangular bipyramid configuration $(T_N, T_S, E_0, E_1, E_2)$ over $\mathbb{Q}(\sqrt{3})$ defined in Section 2.2.*
3. *(Uniqueness)* *Any configuration of five congruent equilateral spherical triangles on $S^2$ with pairwise disjoint open interiors and $\theta = \theta^*(5)$ differs from $(T_N, T_S, E_0, E_1, E_2)$ by an orthogonal transformation in $\mathrm{O}(3)$, up to permutation of the five triangles and their vertices.*

The formal statements in Lean are phrased in terms of the edge cosine, not $\theta$ or $R$. A packing is a term of the structure `FiveTrianglePacking` in `lean/SphereTriangles/Basic.lean`: five spherical triangles, each with unit vertices and positive orientation, each equilateral with a common edge cosine `cos_a` (every pair of distinct vertices has inner product `cos_a`), and with pairwise disjoint open interiors. The constant `optimalCosEdge` in `OptimalConfig.lean` is `-(1 : ℝ) / 8`, and `optimalCosEdge_eq` is the lemma `optimalCosEdge = -1 / 8`. Congruence of two packings at the same edge cosine is `CongruentPacking` in `Theorem.lean`: an inner-product-preserving map $\mathbb{R}^3\to\mathbb{R}^3$ (that is, a map in $\mathrm{O}(3)$), a permutation of the five triangles, and a permutation of the three vertices of each triangle. The $\theta$ and $R$ forms in part (1) are the usual spherical-trigonometric translations of the edge-cosine bound for an equilateral triangle (the identities in Section 1.1); the packing-level Lean theorems themselves speak only about `cos_a`. The setup of Theorem 1.1 assumes $\theta\in(\pi/3,2\pi/3)$; `FiveTrianglePacking` does not impose that restriction. Lean also proves a complete range of feasible edge cosines, `n5_nonempty_iff`, which is not part of Theorem 1.1.

The Lean statements, copied from `lean/N5Native/Optimal.lean` and `lean/N5Native/FullR1/N5.lean` (namespace `N5Native.FullR1`), are:

```lean
structure FiveTrianglePacking (cos_a : ℝ) where
  triangles : Fin 5 → SphericalTriangle
  equilateral : ∀ i : Fin 5, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 5, i ≠ j → DisjointInteriors (triangles i) (triangles j)

def optimalCosEdge : ℝ := -(1 : ℝ) / (Nat.cast 8 : ℝ)

def CongruentPacking {cos_a : ℝ} (P Q : FiveTrianglePacking cos_a) : Prop :=
  ∃ (R : Vec3 → Vec3) (_hOrth : ∀ u v : Vec3, dot (R u) (R v) = dot u v)
    (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Equiv.Perm (Fin 3)),
    ∀ (i : Fin 5) (k : Fin 3),
      (Q.triangles (σ i)).v (τ i k) = R ((P.triangles i).v k)

theorem n5_no_packing_below (c : ℝ) (hc : c < -1 / 8) : IsEmpty (FiveTrianglePacking c)

theorem n5_optimal :
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing)

theorem n5_nonempty_iff (c : ℝ) : Nonempty (FiveTrianglePacking c) ↔ -1 / 8 ≤ c ∧ c < 1

theorem n5_unique (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧
        ∀ (n : Fin 5) (p : Fin 3), (P'.triangles (σ n)).v p = toVec (vtx n p)
```

Here `n5_no_packing_below` is the strict bound: there is no packing with edge cosine strictly less than $-1/8$. Together with existence at `optimalCosEdge`, that is part (1) of Theorem 1.1 in the edge-cosine form, and the first two conjuncts of `n5_optimal`. The third conjunct of `n5_optimal` is part (3): every packing at `-1/8` is `CongruentPacking` to the explicit configuration `optimalK23Packing`. The companion theorem `n5_unique` says the same uniqueness in the search coordinates: after a `Congr` (an inner-product-preserving map of $\mathbb{R}^3$, possibly improper, together with a relabeling of the vertices of each triangle) and an injective relabeling $\sigma$ of the five triangles, the vertices match the reference configuration `vtx`. The lemma `optimalK23Packing_eq_vtx` identifies `vtx` with `optimalK23Packing` vertex by vertex, so `n5_unique` and the uniqueness clause of `n5_optimal` have the same meaning. The bound is strict in Lean (`c < -1/8` and `cos_a < optimalCosEdge`), which is the same as the non-strict geometric bound $\cos a \ge -1/8$ once existence at `-1/8` is included. `n5_nonempty_iff` adds the upper end of the range: a packing exists if and only if $-1/8 \le c < 1$.

---

## 2. The Optimal Configuration and Apparent Local Maxima

### 2.1 Discovery via Smooth Optimization on $\mathrm{SO}(3)^5$

To survey the landscape of 5-triangle packings without combinatorial assumptions, `programs/n5/n5_search.py` and `python/pack_search.py` formulate the packing problem as a smooth optimization on $\mathrm{SO}(3)^5 \times (\pi/3, 3\pi/5)$ using quaternion parameterizations and log-sum-exp smoothing over separating planes, followed by direct SLSQP polishing on active incidences.

Out of 500 independent random starts on $\mathrm{SO}(3)^5$, **392 runs converged cleanly** to jammed local maxima (`results/n5_best.json`). Every converged run landed on one of **three distinct interior angles**:

| Rank | Configuration Name | Angle $\theta$ | $-\cos\theta$ | Edge $a$ | Point Group | Contact Topology | Active Incidences | Converged Runs | 3D Model |
|:---:|---|:---:|:---:|:---:|:---:|---|:---:|:---:|---|
| **1** | **$C_{3h} / K_{2,3}$ Bipyramid** | **$98.2132107017^\circ$** | **$1/7 \approx 0.1428571$** | $97.18075578^\circ$ | $C_{3h}$ (order 6) | $K_{2,3}$ (6 partial edge–edge) | 12 | $285 / 392$ ($72.7\%$) | [`models/n5_optimal_98p2132.glb`](../docs/viewer/models/n5_optimal_98p2132.glb) |
| **2** | **$4+1$ Equatorial Band** | $97.6283722493^\circ$ | $0.1327462$ | $96.736885^\circ$ | $C_1$ (order 1) | 7 edges (5 edge–edge + 2 vertex–edge) | 12 | $43 / 392$ ($11.0\%$) | [`models/n5_local2_97p6284.glb`](../docs/viewer/models/n5_local2_97p6284.glb) |
| **3** | **$K_5 \setminus 2e$ Asymmetric** | $97.6247188889^\circ$ | $0.1326831$ | $96.734101^\circ$ | $C_1$ (order 1) | 8 edges (4 edge–edge + 4 vertex–edge) | 12 | $64 / 392$ ($16.3\%$) | [`models/n5_local3_97p6247.glb`](../docs/viewer/models/n5_local3_97p6247.glb) |

In addition, an exhaustive constrained search over all **34 non-isomorphic contact graphs on 5 vertices** (`results/n5_graphs.json`) confirmed that the 7 graphs containing $K_{2,3}$ as a subgraph achieve $98.2132107^\circ$, whereas all 27 non-$K_{2,3}$ graphs are bounded by $97.998^\circ$.

### 2.2 Explicit Algebraic Construction of the Optimal $C_{3h} / K_{2,3}$ Configuration

At $\cos\theta^* = -1/7$, the circumradius is exactly $R^* = 60^\circ$ ($\cos R^* = 1/2$, $\sin R^* = \sqrt{3}/2$) and the edge cosine is $\cos a^* = 1 - \frac{3}{2}\sin^2 R^* = -1/8$. The five triangles partition into:
- **Two polar triangles $T_N$ and $T_S$**, centered at the North Pole $(0, 0, 1)$ and South Pole $(0, 0, -1)$, which are mirror images across the equator $z = 0$:
  $$T_N : \quad v_{N,k} = \left(\frac{\sqrt{3}}{2}\cos\frac{2\pi k}{3},\; \frac{\sqrt{3}}{2}\sin\frac{2\pi k}{3},\; \frac{1}{2}\right), \quad k \in \{0, 1, 2\},$$
  $$T_S : \quad v_{S,0} = \left(\frac{\sqrt{3}}{2}, 0, -\frac{1}{2}\right), \quad v_{S,1} = \left(-\frac{\sqrt{3}}{4}, -\frac{3}{4}, -\frac{1}{2}\right), \quad v_{S,2} = \left(-\frac{\sqrt{3}}{4}, \frac{3}{4}, -\frac{1}{2}\right).$$
- **Three equatorial triangles $E_0, E_1, E_2$**, generated from $E_0$ by $120^\circ$ rotations $R_z(2\pi m/3)$ ($m \in \{0, 1, 2\}$) around the $z$-axis. The center of $E_0$ lies on the equator at azimuth $-30^\circ$:
  $$c_{E_0} = \left(\frac{\sqrt{3}}{2},\; -\frac{1}{2},\; 0\right),$$
  and its three vertices lie strictly in $\mathbb{Q}(\sqrt{3})^3$:
  $$v_{E_0, 0} = \left(\frac{\sqrt{3}}{4},\; -\frac{1}{4},\; -\frac{\sqrt{3}}{2}\right), \qquad v_{E_0, 1} = \left(\frac{3\sqrt{3}}{8},\; -\frac{5}{8},\; \frac{\sqrt{3}}{4}\right), \qquad v_{E_0, 2} = \left(\frac{\sqrt{3}}{8},\; \frac{7}{8},\; \frac{\sqrt{3}}{4}\right).$$

![Figure 1: Optimal C_{3h} / K_{2,3} Configuration](../figures/fig1_optimal_k23.png)

Every polar–equatorial pair $(P, E_m) \in \{T_N, T_S\} \times \{E_0, E_1, E_2\}$ shares a **partial edge-on-edge contact**, contributing $2 \times 6 = 12$ scalar vertex-on-edge incidences:
- For $(T_N, E_m)$: vertex $v_{N,m}$ of $T_N$ lies on the interior of edge $(v_{E_m,0}, v_{E_m,1})$ of $E_m$, and vertex $v_{E_m,1}$ of $E_m$ lies on the interior of edge $(v_{N,m+2}, v_{N,m})$ of $T_N$.
- For $(T_S, E_m)$: vertex $v_{S,-m \bmod 3}$ of $T_S$ lies on the interior of edge $(v_{E_m,2}, v_{E_m,0})$ of $E_m$, and vertex $v_{E_m,2}$ of $E_m$ lies on the interior of edge $(v_{S,-m \bmod 3}, v_{S,1-m \bmod 3})$ of $T_S$.
- The three equatorial triangles $E_0, E_1, E_2$ are strictly separated from one another (minimum vertex-to-edge-plane determinant $\frac{3(2 - \sqrt{3})}{64} \approx +0.01256 > 0$, corresponding to a $0.822^\circ$ geodesic gap), and $T_N, T_S$ lie in opposite hemispheres ($z = \pm 1/2$).

### 2.3 The Two Runner-Up Local Maxima ($\theta_2 \approx 97.6284^\circ$ and $\theta_3 \approx 97.6247^\circ$)

Figure 2 compares all three jammed local maxima found on $\mathrm{SO}(3)^5$:
- **Rank 2 ($\theta_2 \approx 97.6283722^\circ$, $4+1$ band)**: Four triangles form a cycle of partial edge-on-edge contacts around an equatorial band while the fifth sits as a polar cap, with 5 partial edge-on-edge contacts ($5 \times 2 = 10$ incidences) and 2 single vertex-on-edge contacts ($2 \times 1 = 2$ incidences), totaling 12 active constraints with a full-rank ($12 \times 12$) Jacobian.
- **Rank 3 ($\theta_3 \approx 97.6247189^\circ$, $K_5 \setminus 2e$)**: An asymmetric packing with 8 contacting pairs (4 partial edge-on-edge contacts + 4 single vertex-on-edge contacts = 12 incidences) and a full-rank Jacobian.

![Figure 2: Comparison of the Three Local Maxima](../figures/fig2_local_maxima.png)

---

## 3. High-Level Sketch of the Proof

Proving Theorem 1.1 requires overcoming two major obstacles:
1. **The 12-D Global Curse of Dimensionality**: After fixing $T_0$ at the North Pole, the remaining four triangles have $3 \times 4 = 12$ real degrees of freedom. Naive 12-D interval branch-and-bound requires $\sim 10^{12}$ boxes even at $\theta = 104^\circ$.
2. **The Rank-11 Jacobian Flex at $K_{2,3}$**: At the optimal $C_{3h}$ configuration, the 12 active incidence functions $g_0(x),\dots,g_{11}(x)$ have a $12 \times 12$ Jacobian $J = \partial g/\partial x$ of **rank 11**, not 12. Its 1-D right nullspace is spanned by a $C_3$-symmetric twisting mode $d \in \ker J$ in which all three equatorial triangles tilt and spin in unison while $T_S$ counter-rotates at twice the rate around the $z$-axis. Because $J d = 0$, first-order linear programming cannot certify any neighborhood of $x = 0$.

The proof resolves both obstacles with a four-stage global-to-local architecture (Figure 3). The Lean proof follows the same outline; the global stage is the Lean computation of Section 4.5.

![Figure 3: Computer-Assisted Proof Architecture](../figures/fig3_proof_architecture.png)

1. **Concentric Monotonicity Reduction to $\theta = \theta^*$**: If five triangles pack at any $\theta \ge \theta^*$ with centers $c_i$ and spins $\phi_i$, shrinking $\theta$ down to $\theta^*$ while keeping $(c_i, \phi_i)$ fixed shrinks each $T_i(\theta^*)$ concentrically inside $T_i(\theta)$ (and strictly inside for $\theta > \theta^*$). A packing with $\theta > \theta^*$ would therefore give a packing at $\theta^*$ whose closed triangles are pairwise disjoint, while the optimal packing has touching triangles. Thus proving that $K_{2,3}$ is the unique feasible configuration at $\theta = \theta^*$ proves both the upper bound $\theta \le \theta^*$ and uniqueness at equality. In Lean this is `SphereTriangles.N5Shrink.exists_shrink` and `SphereTriangles.N5Opt.no_packing_below`.
2. **Pillar 1 — Exact Algebraic Feasibility (`programs/n5/n5_exact_verify.py`)**: Exact arithmetic in $\mathbb{Q}(\sqrt{3})$ verifies the 10 separating planes of the $C_{3h}/K_{2,3}$ configuration.
3. **Pillar 2 — Local Positivstellensatz Certificate & Spin Bridge (`programs/n5/n5_local.py`)**:
   - In intrinsic $C_{3h}$-symmetric coordinates, the orthogonal reflection-rotation isometry $Q = R_z(30^\circ)\operatorname{diag}(1,-1,1)$ maps the center coordinates of the global search to those of `n5_local.py` with **zero nonlinear coordinate distortion**: $a_m = -\delta\psi_{\pi(m)}$, $b_m = \delta t_{\pi(m)}$, $c_m = -\delta\phi_{\pi(m)}$.
   - A **2-stage interval spin bridge** contracts the 4 spin coordinates from the canonical $\mathbb{Z}_3$ fundamental domain $[-60^\circ, 60^\circ]^4$ into $[-2.65^\circ, 2.65^\circ]^{12}$ in $0.67\text{ s}$ (13 steps, 0 survivors outside $[-2.65^\circ, 2.65^\circ]^{12}$) by exploiting exact cancellation of opposing North and South first-order derivatives in $(b_m, c_m)$.
   - On the single unsplit 12-D cube $[-3.00^\circ, 3.00^\circ]^{12} \supset [-2.65^\circ, 2.65^\circ]^{12}$, an explicit **linear Positivstellensatz multiplier** $\Lambda(x) = \lambda - K_0 x \in \mathbb{Q}(\sqrt{3})[x]^{12}$ cancels both the quadratic cross-term $s_x e_\perp^T L_{xx} \hat{d}$ and the cubic flex coefficient $d^T C^{(j)} d = 0$, certifying $\Lambda(x)^T g(x) < 0$ for all $x \ne 0$ via 120-bit interval arithmetic and an exact 4th-order Leibniz bound.
4. **Pillar 3 — Global 8-D Center-Space Branch-and-Bound (Lean, `native_decide`)**:
   - In normalized coordinates of the four other triangle centers (colatitude and azimuth relative to $T_0$), every packing at $\theta^*$ lies within $6^\circ$ of the optimum in each of the first seven coordinates (`FarSearchClaimRoot`, proved as `N5Native.FullR1.far_root`).
   - The search box is covered by one half-box and $8{,}107$ cells, each certified by `native_decide` (Section 4.5). A Python version of this search (`n5_far.py`) was used first; it has been removed from the repository (`docs/HISTORY.md`).

---

## 4. Proof Details and Computational Verification

### 4.1 Exact Symbolic Feasibility (`programs/n5/n5_exact_verify.py`)

For two spherical triangles $T_A, T_B \subset S^2$ of circumradius $R < \pi/2$, their open interiors are disjoint if and only if they have no vertex of one strictly inside the other and no pair of edges crossing—which at $\theta^* = \arccos(-1/7)$ is certified by exhibiting for each pair $(T_A, T_B)$ an explicit edge normal $n_{A,k} = v_{A,k+1} \times v_{A,k+2}$ (or $-n_{B,k}$) such that all three vertices of the other triangle satisfy $\langle n_{A,k}, v_{B,j}\rangle \le 0$.

Running `python3 programs/n5/n5_exact_verify.py` represents every entry of the 15 vertices in exact symbolic arithmetic $a + b\sqrt{3}$ (`a, b in fractions.Fraction`) and checks:
- $\langle v_{i,k}, v_{i,k}\rangle = 1$ for all 15 vertices and $\langle v_{i,j}, v_{i,k}\rangle = -1/8$ for all 15 edges;
- For each of the 6 polar–equatorial pairs $(P, E_m)$, both separating edge planes have determinants $\{0, -27\sqrt{3}/64, -27\sqrt{3}/64\}$ and $\{0, -9\sqrt{3}/32, -9\sqrt{3}/16\}$;
- For each of the 3 equatorial pairs $(E_m, E_{m+1})$, edge $0$ of $E_m$ separates $E_{m+1}$ with strict determinants $\{-3(2-\sqrt{3})/64,\; -3(13+7\sqrt{3})/64,\; -3(5+4\sqrt{3})/64\} < 0$;
- For $(T_N, T_S)$, $z = 0$ separates the two triangles with $z_{T_N} = +1/2$ and $z_{T_S} = -1/2$.

### 4.2 Intrinsic $C_{3h}$ Coordinates and Zero-Distortion Isometry with the Global-Search Coordinates

In `programs/n5/n5_local.py`, $T_N$ is fixed at the North Pole, $T_S$ has pose $R_z(a_S) R_y(b_S) R_x(c_S) R_S^*$, and each equatorial triangle $E_m$ ($m \in \{0,1,2\}$, $\Psi_m = 120^\circ m$) is parameterized in its intrinsic $\Psi_m$-rotated frame:
$$R_{E_m}(a_m, b_m, c_m) = R_z(\Psi_m)\, R_z(a_m) R_y(b_m) R_x(c_m)\, R_z(-\Psi_m)\, R_{E_m}^*.$$
Under the orthogonal reflection-rotation isometry $Q = R_z(30^\circ)\operatorname{diag}(1, -1, 1)$ mapping the global-search frame to the frame of `n5_local.py` ($Q T_0^{\text{far}} = T_N$, $Q T_1^{\text{far}} = E_0$, $Q T_3^{\text{far}} = E_1$, $Q T_2^{\text{far}} = E_2$, $Q T_4^{\text{far}} = T_S$), the algebraic identities
$$Q\, R_z(\psi) R_y(t) R_z(\phi)\, Q^T = R_z(30^\circ - \psi) R_y(t) R_z(-\phi - 30^\circ), \qquad R_y\!\left(\frac{\pi}{2} + \delta t\right) R_z(-\delta\phi) R_y\!\left(-\frac{\pi}{2}\right) = R_y(\delta t) R_x(-\delta\phi)$$
give an **exact linear coordinate identity with zero nonlinear distortion** for all three equatorial triangles:
$$a_m = -\delta\psi_{\pi(m)}, \qquad b_m = \delta t_{\pi(m)}, \qquad c_m = -\delta\phi_{\pi(m)},$$
while for $T_S$ (at colatitude $t_4 = \pi - \delta t_4$), $\cos b_S \cos c_S = \cos \delta t_4 \implies \max(|b_S|, |c_S|) \le \delta t_4$. Consequently, every configuration whose first seven global-search coordinates are within $2.62^\circ$ of their optimal values satisfies
$$|b_S|,\, |c_S|,\, |a_0|,\, |b_0|,\, |a_1|,\, |b_1|,\, |a_2|,\, |b_2| \le 2.62^\circ < 2.65^\circ,$$
with the 4 spin coordinates $(a_S, c_0, c_1, c_2)$ in the canonical $\mathbb{Z}_3$ fundamental domain $[-60^\circ, 60^\circ]^4$.

### 4.3 Exact $\mathbb{Q}(\sqrt{3})$ Positivstellensatz Certificate on $[-3.00^\circ, 3.00^\circ]^{12}$

Let $x = (a_S, b_S, c_S, a_0, b_0, c_0, a_1, b_1, c_1, a_2, b_2, c_2) \in \mathbb{R}^{12}$ and let $g_k(x) = \langle n_{j_k}(x), v_{i_k}(x)\rangle \ge 0$ ($k = 0,\dots,11$) denote the 12 oriented vertex-on-edge incidence functions at $\theta = \theta^*$. In exact arithmetic over $\mathbb{Q}(\sqrt{3})$ (`programs/n5/n5_local.py`):
- The $12 \times 12$ Jacobian $J = \partial g/\partial x|_{x=0}$ has **rank 11**, with 1-D right nullspace spanned by the $C_3$-symmetric flex
  $$d = \left(2,\, 0,\, 0,\; 1,\, \frac{\sqrt{3}}{3},\, -1,\; 1,\, \frac{\sqrt{3}}{3},\, -1,\; 1,\, \frac{\sqrt{3}}{3},\, -1\right)^T, \qquad \|d\|_2^2 = 11,$$
  and unique strictly positive left nullvector (stress) $\lambda = (1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6)^T$ ($\lambda^T J = 0$).
- The radial shape derivative satisfies $c = -\lambda^T (\partial g/\partial \rho)|_{x=0} = \frac{315}{4} = 78.75 > 0$, and on the flex direction the Lagrangian Hessian $L_{xx} = \sum_{k=0}^{11} \lambda_k \nabla^2 g_k(0)$ has strict negative curvature:
  $$\kappa = -\frac{d^T L_{xx} d}{\|d\|_2^2} = \frac{105\sqrt{3}}{44} \approx 4.13330315 > 0.$$
- Setting $\hat{d} = d/\sqrt{11}$, $P_\perp = I_{12} - \hat{d}\hat{d}^T$, and $\gamma = \frac{11}{5}\kappa = \frac{21\sqrt{3}}{4} \approx 9.093267$, we solve the exact linear system in $\mathbb{Q}(\sqrt{3})$:
  $$J^T K_0 = P_\perp L_{xx} \hat{d}\hat{d}^T + \frac{1}{2}\left(P_\perp L_{xx} P_\perp + \gamma P_\perp\right),$$
  and shift each column $j \in \{0,\dots,11\}$ of $K_0$ along $\lambda \in \ker(J^T)$ by $\alpha_j \in \mathbb{Q}(\sqrt{3})$ so that the cubic flex coefficient vanishes identically:
  $$d^T C^{(j)} d = 0 \quad \forall j \in \{0,\dots,11\}, \qquad C^{(j)} = \frac{1}{6}\sum_{k=0}^{11} \lambda_k D^3 g_k(0)[e_j, \cdot, \cdot] - \frac{1}{2}\sum_{k=0}^{11} K_{0,k,j} \nabla^2 g_k(0).$$
- Decomposing any $x \in [-w, w]^{12}$ as $x = s_x \hat{d} + e_\perp$ ($s_x = \hat{d}^T x$, $e_\perp = P_\perp x$) and bounding the 4th-order Taylor remainder via Leibniz's rule on the bilinear rotation product ($c_4 = \frac{1}{24}\cdot\frac{3\sqrt{3}}{4} = \frac{\sqrt{3}}{32}$), the multiplier $\Lambda(x) = \lambda - K_0 x$ satisfies
  $$\Lambda(x)^T g(x) \le -\frac{1}{2}\begin{pmatrix} |s_x| & \|e_\perp\|_2 \end{pmatrix} \begin{pmatrix} M_{11} & -M_{12} \\ -M_{12} & M_{22} \end{pmatrix} \begin{pmatrix} |s_x| \\ \|e_\perp\|_2 \end{pmatrix}.$$
  Verified in 120-bit interval arithmetic (`mpmath.iv`) on a **single unsplit 12-D cube** (`results/n5_local.json`):

| Certified 12-D Domain | $\min_{k,x} \Lambda_k(x)$ | $M_{11}$ | $M_{22}$ | $M_{12}$ | $\det_2(M) = M_{11}M_{22} - M_{12}^2$ | Status |
|---|:---:|:---:|:---:|:---:|:---:|:---:|
| $[-2.65^\circ, 2.65^\circ]^{12}$ | $0.165724 > 0$ | $1.829890$ | $1.707839$ | $1.092511$ | **$+1.931577 > 0$** | **Certified** |
| $[-3.00^\circ, 3.00^\circ]^{12}$ | $0.055536 > 0$ | $1.756958$ | $1.145710$ | $1.317937$ | **$+0.276006 > 0$** | **Certified** |
| Anisotropic ($2.65^\circ$ center, $3.50^\circ$ spin) | $0.044831 > 0$ | $1.771312$ | $1.225716$ | $1.305765$ | **$+0.466105 > 0$** | **Certified** |

Since $\Lambda(x) > 0$ componentwise and $M \succ 0$, having $g_k(x) \ge 0$ for all $k = 0,\dots,11$ forces $s_x = 0$ and $\|e_\perp\|_2 = 0$, proving that $x = 0$ is the **unique** feasible configuration in $[-3.00^\circ, 3.00^\circ]^{12}$.

### 4.4 Two-Stage Collar-to-Local Spin Bridge (`programs/n5/n5_local.py`)

To bridge such a collar (where spins $(a_S, c_0, c_1, c_2)$ range over $[-60^\circ, 60^\circ]^4$) into the $[-2.65^\circ, 2.65^\circ]^{12}$ Positivstellensatz cube:
1. **Stage 1 (Contraction of $[-60^\circ, 60^\circ]^4$ and certification of active incidences)**: Using all 6 vertex-outside-triangle inequalities per polar–equatorial pair $(T_N, E_m)$ and $(T_S, E_m)$ on $|b_S|, |c_S|, |a_m|, |b_m| \le 2.65^\circ$, 9 bisection steps contract $a_S \in [-9.38^\circ, 22.50^\circ]$ ($125$ boxes in $(a_S, b_S, c_S)$) and $c_m \in [-5.63^\circ, 11.25^\circ]$ ($41$ boxes in $(a_m, b_m, c_m)$). On all $125 \times 41$ surviving boxes, all 24 non-touching edge determinants of the 12 incidences are strictly negative ($\le -0.274780 < 0$), proving that every non-overlapping packing in the $2.65^\circ$ collar satisfies all 12 touching-edge inequalities $g_0(x),\dots,g_{11}(x) \ge 0$.
2. **Stage 2 (Paired North+South gradient cancellation)**: Because the North-Pole and South-Pole contacts of each $E_m$ have equal and opposite first-order derivatives in $(b_m, c_m)$ at $x = 0$, summing the paired combinations $g_m + g_{3+m}$, $g_{6+2m} + g_{7+2m}$, $g_m + g_{7+2m}$, $g_{6+2m} + g_{3+m}$, and $F_m = (g_m + g_{3+m}) + 6(g_{6+2m} + g_{7+2m})$ before taking interval bounds cancels the large $(b_m, c_m)$ gradients identically. In 13 steps ($0.67\text{ s}$), Stage 2 prunes to **0 survivors** every box in the $2.65^\circ$ collar with $\max(|a_S|, |c_0|, |c_1|, |c_2|) > 2.65^\circ$.

Stages 1 and 2 are floating-point interval computations in `programs/n5/n5_local.py`. They started from a $2.62^\circ$ collar produced by the removed Python search. In the Lean proof the corresponding steps, from the $6^\circ$ collar to the cube $[-2.65^\circ,2.65^\circ]^{12}$ and from the cube to $x=0$, are about $830$ modules of `lean/N5Pilot` (Taylor-model and slab certificates checked by the kernel with `decide`).

### 4.5 The Global Search in Lean

The far-search claim is proved by computation inside Lean (`lean/N5Native`; build and reproduction notes in `n5native/README.md`). The root box is split at $t_4 = 120^\circ$. The half $t_4 \le 120^\circ$ is one `native_decide` (`r0_ok`). The other half is cut by an explicit binary tree of box splits into $8{,}107$ cells, and each cell `c` is a theorem `genAndChk c = true` proved by `native_decide`.

1. **Planner and checker.** `genAndChk` runs a planner and a checker. The planner uses floating point (a small linear program over the edge normals, and `sin`/`cos` from the C library) to propose how to split a box or which pruning rule to try. The checker re-decides every proposal with interval arithmetic on 64-bit integers (`lean/N5F64`); a rejected proposal falls back to a split. Its soundness (`gc_sound`, `genAndChk_acc`) is proved in Lean. So the result does not depend on the floating-point planner, only on the faithful evaluation of the compiled code.
2. **Second-chance checker.** In 19 of the 600 modules into which the cells are packed, the first checker returned `false` on some cell. Those modules were rerun with `genAndChk2` (`gc2`), which adds arc consistency and splits below the planner's minimum box size; all passed. That gives $7{,}841$ cells checked by `gc`, $266$ by `gc2`, and the half-box `r0_ok`: $8{,}108$ uses of `native_decide`.
3. **Composition.** The tree of splits is checked by the kernel (`decide`) in 37 part modules and a root module, giving `acc_r1`, then `far_root`, `n5_unique` and, with the shrinking argument, `n5_optimal`.
4. **Cost.** The cell modules took about $556$ core-hours ($540$ measured, about $17$ estimated for 18 modules whose timing was lost), at most $2.3$ CPU-hours and $0.85$ GB of RAM per module. They were built on five Linux hosts (x86-64 and ARM64) between November 20 and 21, 2026 (about $25.6$ hours of wall time). Per-module data are in `n5native/results/cells.csv`.

| Stage | Domain | Boxes | Survivors | Time |
|---|---|:---:|:---:|:---:|
| Lean `native_decide` search | root box, half $t_4 \ge 120^\circ$, outside the $6^\circ$ collar | $8{,}107$ cells | 0 | $\approx 556$ core-hours |
| Lean `native_decide` (`r0_ok`) | root box, half $t_4 \le 120^\circ$ | 1 | 0 | --- |
| `n5_local.py` bridge (floating point) | $\le 2.65^\circ$ collar $\to [-2.65^\circ, 2.65^\circ]^{12}$ | $125 \times 41$ + 13 steps | 0 | $0.67$ s |
| `n5_local.py` Positivstellensatz | $[-3.00^\circ, 3.00^\circ]^{12}$ cube | 1 unsplit cube | 1 ($x = 0$) | $10.61$ s |

The `n5_local.py` rows are floating-point runs outside Lean; the corresponding steps of the Lean proof are checked by the kernel.

---

## 5. Formal Verification in Lean 4

The Lean 4 development is in `lean/` (Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`). A declaration table and the axiom check are in `docs/LEAN.md`; the global search is described in `n5native/README.md`.

1. **Standard axioms only.** `n5_existence_at_optimal_angle` states that `FiveTrianglePacking optimalCosEdge` is nonempty, with `optimalCosEdge = -1/8`. The inhabitant is `optimalK23Packing` in `OptimalConfig.lean`, with coordinates in $\mathbb{Q}(\sqrt{3})$, equilateral edges, and all ten pairs of open interiors disjoint. `LocalCertificate.lean` proves the exact Positivstellensatz identity, multiplier positivity on $[-3.00^\circ,3.00^\circ]^{12}$ and $[-2.65^\circ,2.65^\circ]^{12}$, and `local_uniqueness_from_positivstellensatz`. `SphereTriangles.N5Shrink.exists_shrink` (shrinking a packing to a larger edge cosine) and the reduction `SphereTriangles.N5Opt.no_packing_below` also use only `propext`, `Classical.choice` and `Quot.sound`.
2. **Modulo `native_decide`.** `N5Native.FullR1.n5_unique` (every packing at $-1/8$ is carried onto the explicit configuration by a map preserving inner products), `n5_no_packing_below` (no packing with edge cosine $c < -1/8$), `n5_optimal` (Theorem 1.1), `n5_hRed` (an instance of the hypothesis `hRed : GlobalToLocalReduction` of the earlier statements `n5_sharp_upper_bound` and `n5_uniqueness_at_optimal_angle`), `n5_main` (`n5_equilateral_spherical_triangles_sharp_bound` applied to `n5_hRed`) and `n5_nonempty_iff` (a packing with edge cosine $c$ exists if and only if $-1/8 \le c < 1$). Their axioms are the three standard ones and the $8{,}108$ auxiliary axioms that Lean creates for the uses of `native_decide`. These statements use the definitions of `lean/SphereTriangles/Basic.lean`; the global-search library imports them rather than carrying a copy.
3. **What is not machine-checked.** A `native_decide` step trusts that compiled code evaluated a Boolean function correctly: the Lean compiler, the C compiler, the runtime and the hardware. On 21 November 2026, `leanchecker -v --fresh N5Native.FullR1.N5` replayed the import tree of that module, including the cell `.olean` files built on several machines and the theorems `n5` and `n5_unique`, through the kernel on one machine. On 22 November 2026, `leanchecker -v --fresh N5Native.Optimal` replayed the optimality module and its import tree, including `n5_optimal`, `n5_no_packing_below`, `n5_nonempty_iff` and `n5_hRed` (statements in Section 1.5), on a second machine, an ARM64 Linux host (exit 0, 7,475.2 s, peak 17.59 GiB). Both replays accept each `native_decide` step as an auxiliary axiom and do not re-execute the compiled checks; see `n5native/results/lean4checker.txt`. The floating-point runs of `n5_local.py` in the table of Section 4.5 are not part of the Lean proof.

## References

1. P. M. L. Tammes, *On the origin of number and arrangement of the places of exit on the surface of pollen-grains*, Recueil des travaux botaniques néerlandais **27** (1930), 1–84.
2. K. Schütte and B. L. van der Waerden, *Auf der Kugel liegende Punktmengen mit maximalem Mindestabstand*, Mathematische Annalen **123** (1951), 96–124.
3. L. Fejes Tóth, *Lagerungen in der Ebene, auf der Kugel und im Raum*, Grundlehren der mathematischen Wissenschaften, vol. 65, Springer-Verlag, Berlin, 1953.
4. O. R. Musin and A. S. Tarasov, *The strong thirteen spheres problem*, Discrete & Computational Geometry **48** (2012), no. 1, 128–141.
5. O. R. Musin and A. S. Tarasov, *The Tammes problem for $N = 14$*, Experimental Mathematics **24** (2015), no. 4, 460–468.
6. T. Hales, M. Adams, G. Bauer, T. D. Dang, J. Harrison, L. T. Hoang, C. Kaliszyk, V. Magron, S. McLaughlin, T. T. Nguyen, Q. T. Nguyen, T. Nipkow, S. Obua, J. Pleso, J. Rute, A. Solovyev, T. H. Ta, N. T. Tran, T. D. Trieu, J. Urban, K. Vu, and R. Zumkeller, *A formal proof of the Kepler conjecture*, Forum of Mathematics, Pi **5** (2017), e2, 1–29.
7. L. Danzer, *Endliche Punktmengen auf der 2-Sphäre mit möglichst großem Minimalabstand*, Habilitationsschrift, Universität Göttingen, 1963.
8. R. M. Robinson, *Arrangement of 24 points on a sphere*, Mathematische Annalen **144** (1961), 17–48.
