> In this repository the Lean project is the folder `lean/`, and the programs are under `programs/`. Where these notes say `python/`, read `programs/`.
>
> **Update (November 21, 2026).** These notes were written when the global step of the proof was the Python search `n5_far.py`. That program had an unsound pruning cut and has been removed (`docs/HISTORY.md`). The global step is now a search run inside Lean with `native_decide` (`lean/N5Native`, `n5native/README.md`), and the whole theorem is the Lean theorem `N5Native.FullR1.n5_optimal`. Q1 is rewritten for this. Q5, Q6 and the toy example still describe `n5_far.py` because they explain the ideas behind such a search; its box counts are not part of the proof.

# Companion Explanatory Notes: How the $N = 5$ Spherical Triangle Proof Actually Works

This companion document explains the intuition, mechanics, and division of labor behind the proof that five congruent non-overlapping equilateral spherical triangles on the unit sphere $S^2$ have maximum vertex angle
$$\theta^*(5) = \arccos\!\left(-\frac{1}{7}\right) \approx 98.2132107^\circ.$$
It is organized around the exact questions a skeptical mathematician or computer scientist should ask when reading `manuscripts/n5-triangles.pdf`, the Python scripts (`python/`), and the Lean 4 formalization (`lean/`).

---

## Q1. How does Lean check the global search?

In two ways. The first version of the Lean formalization (`lean/SphereTriangles/`) verified **the algebraic certificates and the logical soundness of the pruning rules**, and left the search itself as a hypothesis:
```lean
theorem n5_equilateral_spherical_triangles_sharp_bound
    (hRed : GlobalToLocalReduction) : ...
```
The hypothesis `hRed : GlobalToLocalReduction` says that every packing at the optimal angle, written in suitable coordinates, lands in the $2.65^\circ$ cube around the optimum and satisfies the local certificate inequalities. It used to be supplied by the Python searches. It is now a Lean theorem, `N5Native.FullR1.n5_hRed`.

1. **What Lean proves with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):**
   - **Layer 1 (`Basic.lean`, `OptimalConfig.lean`):** The exact $\mathbb{Q}(\sqrt{3})$ construction of the $C_{3h} / K_{2,3}$ bipyramid configuration at $\cos\theta^* = -1/7$ ($\cos a^* = -1/8$), the 3D Cramer/Lagrange separating-plane lemma (`disjoint_of_edge_separates`), and the proof that all $\binom{5}{2} = 10$ pairs of triangles have disjoint open interiors (`n5_existence_at_optimal_angle`).
   - **Layer 2 (`LocalCertificate.lean`):** The exact symbolic algebra in $\mathbb{Q}(\sqrt{3})$ at the $K_{2,3}$ optimum:
     - the $12 \times 12$ Jacobian $J$, its right nullvector $d \in \ker J$, and its positive left nullvector $\lambda = (1,1,1,1,1,1,6,6,6,6,6,6)^T \in \ker(J^T)$;
     - the exact 12-variable polynomial identity (`positivstellensatz_quadratic_identity`)
       $$\frac{1}{2} x^T L_{xx} x - (J x)^T (K_0 x) = -\frac{105\sqrt{3}}{88}\left(s_x^2 + \frac{11}{5}\|e_\perp(x)\|_2^2\right);$$
     - the exact cubic flex cancellation (`cubic_flex_cancellation`);
     - the positivity of the multiplier $\Lambda(x) = \lambda - K_0 x \ge 0.055536 > 0$ on $[-3^\circ, 3^\circ]^{12}$ and positive definiteness of the $2 \times 2$ comparison matrix $M$ (`det2_M_3deg_pos`);
     - the Stage-2 North+South paired gradient cancellation identities (`stage2_combined_F0..F2_gradient`).
   - **Layer 3 (`GlobalCertificate.lean`):** Soundness lemmas for pruning rules of the kind a box search uses:
     - if a box midpoint has interior penetration exceeding the Lipschitz bound $D_{\text{lip}}$, no disjoint configuration exists in that box (`lipschitz_box_overlap_sound`);
     - if a bilinear function is positive at all 4 corners of a rectangle, it is positive on the whole rectangle (`bilinear_four_corner_gt`);
     - if AC-3 arc consistency empties a triangle's spin bitmask, no compatible 5-tuple of spins exists (`ac3_empty_domain_infeasible`).
   - **Shrinking (`N5Shrink.lean`, `N5Optimal.lean`):** a packing with a smaller edge cosine can be shrunk to one at $-1/8$ whose triangles do not touch (`exists_shrink`), so uniqueness at $-1/8$ gives the bound (`no_packing_below`).
   - **From the $6^\circ$ collar to the optimum (`lean/N5Pilot`):** about 830 modules of interval and Taylor-model certificates, checked by the kernel with `decide`.
2. **What Lean proves using `native_decide` (`lean/N5Native`):**
   - The global search: every packing at $\cos a = -1/8$ lies within $6^\circ$ of the optimum in the first seven center coordinates (`far_root`). The search box is covered by one half-box and $8{,}107$ cells. For each cell a floating-point planner proposes splits and pruning rules, and a checker on 64-bit integer intervals (`lean/N5F64`), whose soundness is proved in Lean, accepts or rejects them. Each cell is a theorem proved by `native_decide`, and the kernel checks that the cells cover the box. The cells took about 556 core-hours.
   - The results: `n5_unique`, `n5_no_packing_below`, `n5_optimal`, `n5_hRed` and `n5_nonempty_iff` (a packing with edge cosine $c$ exists if and only if $-1/8 \le c < 1$). Their axioms are the three standard ones and the $8{,}108$ auxiliary axioms that `native_decide` creates. Such an axiom trusts the Lean compiler, the C compiler and the hardware to evaluate a Boolean function correctly.

---

## Q2. How can a floating-point or interval computation prove a *sharp* inequality ($\theta \le \arccos(-1/7)$)?

At first glance, this seems impossible: floating-point numbers have roundoff error, and interval arithmetic always widens intervals slightly. If every interval gets slightly padded, shouldn't interval arithmetic only be able to prove $\theta \le 98.2132108^\circ$ rather than the exact sharp bound $\theta \le \arccos(-1/7) \approx 98.2132107017^\circ$?

The answer is **the division between away-from-the-optimum boxes (strict inequalities) and the neighborhood of the optimum (exact algebra + Taylor bounding)**:

1. **Away from the optimal configuration ($x \notin [-2.65^\circ, 2.65^\circ]^{12}$):**
   - Outside the tiny neighborhood of the $K_{2,3}$ bipyramid, five triangles of angle $\theta^* = \arccos(-1/7)$ do not merely touch—at least two triangles **strictly overlap** by a macroscopic margin (at least $0.05^\circ$ to $30^\circ$).
   - Proving that a box of configurations overlaps only requires showing a **strict inequality** of the form
     $$\text{penetration}(x) \ge \text{midpoint\_penetration} - \text{Lipschitz\_bound} > 0.$$
   - Because $0.05^\circ$ is millions of times larger than floating-point roundoff ($10^{-16}$), rigorous interval arithmetic (or conservative Lipschitz padding) easily certifies that $\text{penetration}(x) > 0$ on the entire box.

2. **Right at the optimal configuration ($x = 0$):**
   - At $x = 0$, the overlap is **zero** ($g_k(0) = 0$ for all 12 contacts). No amount of numerical subdivision can ever prove $g_k(x) < 0$ at $x = 0$, because $x = 0$ is feasible!
   - Instead, on the whole cube $x \in [-3^\circ, 3^\circ]^{12}$ around $x = 0$, we do **not** subdivide into smaller and smaller boxes. We prove a **single analytical inequality** that holds simultaneously for every $x \in [-3^\circ, 3^\circ]^{12}$:
     $$\Lambda(x)^T g(x, \Delta\rho) \le -\frac{315}{4}\,\Delta\rho \;-\; \frac{1}{2}\begin{pmatrix} |s_x| & \|e_\perp\|_2 \end{pmatrix} M \begin{pmatrix} |s_x| \\ \|e_\perp\|_2 \end{pmatrix} \;\le\; 0.$$
   - Look closely at why this proves a **sharp** inequality even when the entries of the $2 \times 2$ matrix $M$ are computed with conservative interval arithmetic:
     - The constant term at $x = 0, \Delta\rho = 0$ is $g(0, 0) = 0$ **by exact symbolic algebra over $\mathbb{Q}(\sqrt{3})$** (no floating-point error).
     - The linear term $\lambda^T J x = 0$ vanishes **by exact symbolic algebra over $\mathbb{Q}(\sqrt{3})$** (`first_order_lagrangian_stationarity` in Lean).
     - The quadratic cross-term between $s_x$ and $e_\perp$ and the cubic flex term $s_x^3$ vanish **by exact symbolic algebra over $\mathbb{Q}(\sqrt{3})$** (`positivstellensatz_quadratic_identity` and `cubic_flex_cancellation` in Lean).
     - Where is interval arithmetic (`mpmath.iv`) used? **Only to bound the coefficients of the $2 \times 2$ matrix $M$ multiplying $(|s_x|, \|e_\perp\|_2)$!**
     - The exact symbolic curvature gives $M_{11} \approx 4.133, M_{22} \approx 9.093$. Even after subtracting conservative bounds for the higher-order Taylor remainder on $[-3^\circ, 3^\circ]^{12}$, the interval lower bounds satisfy
       $$M_{11} \ge 3.5535, \qquad M_{22} \ge 3.6316, \qquad |M_{12}| \le 3.5546, \qquad \det_2(M) = M_{11}M_{22} - M_{12}^2 \ge 0.2760 > 0.$$
     - Because $\det_2(M) > 0$ is a **strict** inequality on the *coefficients* of the quadratic form, the quadratic form $-\frac{1}{2} v^T M v$ is strictly negative for **every** non-zero $x \in [-3^\circ, 3^\circ]^{12} \setminus \{0\}$, right down to $\|x\| = 10^{-1000}$ and all the way to $x \to 0$!

That is the entire secret of how computer-assisted proofs (like Hales's Kepler proof or Musin–Tarasov for $N=13, 14$ Tammes) prove sharp results: **exact symbolic algebra handles the zeros at the optimum, and interval arithmetic only has to certify strict positivity ($\det_2 M > 0$) of the quadratic Taylor coefficient matrix.**

---

## Q3. What is a "Positivstellensatz", and why do we need one here?

In real algebraic geometry, a **Positivstellensatz** ("positive-locus theorem", due to Krivine, Stengle, Schmüdgen, and Putinar) is a generalization of Farkas's Lemma from linear inequalities to nonlinear polynomial/smooth inequalities.

- **Farkas's Lemma (linear case):** To prove that a system of linear inequalities $g_0(x) \ge 0, \dots, g_{11}(x) \ge 0$ has no solution with $\Delta\rho > 0$, you find non-negative multipliers $\lambda_0, \dots, \lambda_{11} \ge 0$ such that
  $$\sum_{k=0}^{11} \lambda_k g_k(x) < 0.$$
  Since each $\lambda_k \ge 0$ and each $g_k(x) \ge 0$, their sum must be $\ge 0$ at any valid packing—so if the sum is $< 0$, no valid packing exists.

- **Why constant multipliers $\lambda_k$ aren't enough for $N = 5$:**
  At our optimal $K_{2,3}$ bipyramid, there are 12 active contacts ($g_0, \dots, g_{11}$) in a 12-dimensional configuration space $x \in \mathbb{R}^{12}$. However, the $12 \times 12$ Jacobian matrix $J = \frac{\partial g}{\partial x}\big|_{x=0}$ has **rank 11**, not rank 12!
  - Why? Because there is a 1-dimensional **first-order flex** $d = (2,0,0, 1,\frac{\sqrt{3}}{3},-1, 1,\frac{\sqrt{3}}{3},-1, 1,\frac{\sqrt{3}}{3},-1)^T \in \ker J$ where the South triangle $T_S$ twists by $2\epsilon$ around the $z$-axis while all three equatorial triangles $E_0, E_1, E_2$ simultaneously tilt and twist in $C_3$-symmetric unison.
  - Because $J$ has rank 11, there is a unique (up to scaling) constant Farkas multiplier vector $\lambda = (1,1,1,1,1,1,6,6,6,6,6,6)^T > 0$ such that $\lambda^T J = 0$.
  - What happens if you just use constant multipliers $\lambda$ and look at the second-order Taylor expansion $\lambda^T g(x) \approx \frac{1}{2} x^T L_{xx} x$?
    Along the flex direction $d$, the curvature is negative ($d^T L_{xx} d = -\frac{105\sqrt{3}}{4} < 0$, which is good—the flex is blocked at second order!). **However**, on the 11-dimensional orthogonal subspace $d^\perp$, the matrix $L_{xx}$ is **indefinite** (it has positive eigenvalues!), and there is a huge cross-term $s_x\, d^T L_{xx} e_\perp$ between the flex direction $d$ and $d^\perp$.
  - Why does $L_{xx}$ have positive eigenvalues on $d^\perp$? Because on $d^\perp$, it was the *first-order* term $J e_\perp \ne 0$ that prevented motion, and multiplying by the constant vector $\lambda \in \ker(J^T)$ **threw away all information from $J e_\perp$** ($\lambda^T J e_\perp = 0$)!

- **How the non-constant Positivstellensatz multiplier $\Lambda(x) = \lambda - K_0 x$ fixes this:**
  Instead of multiplying $g(x) \ge 0$ by the constant vector $\lambda$, we multiply $g(x)$ by a **position-dependent linear multiplier vector**
  $$\Lambda(x) = \lambda - K_0 x \in \mathbb{R}^{12},$$
  where $K_0$ is a carefully chosen $12 \times 12$ matrix over $\mathbb{Q}(\sqrt{3})$.
  - On the cube $x \in [-3^\circ, 3^\circ]^{12}$, $\|K_0 x\|_\infty \le 0.944464$, whereas every entry of $\lambda$ is at least $1$ ($\lambda_k \in \{1, 6\}$). Thus every component of $\Lambda(x)$ is **strictly positive** on the entire cube ($\Lambda_k(x) \ge 1 - 0.944464 = 0.055536 > 0$).
  - Now expand the dot product $\Lambda(x)^T g(x) = (\lambda - K_0 x)^T (J x + \frac{1}{2} H(x,x) + \dots)$:
    $$\Lambda(x)^T g(x) = \underbrace{\lambda^T J x}_{=\,0} \;+\; x^T\!\left(\frac{1}{2} L_{xx} - J^T K_0\right) x \;+\; O(\|x\|^3).$$
  - Look at the new quadratic term: $-x^T (J^T K_0) x = -(J x)^T (K_0 x)$! Because $J$ has full rank 11 on $d^\perp$, we can choose $K_0$ over $\mathbb{Q}(\sqrt{3})$ so that $-J^T K_0$:
    1. **Completely cancels** the cross-term between the flex direction $d$ and $d^\perp$,
    2. **Replaces** the indefinite matrix $\frac{1}{2} P_\perp L_{xx} P_\perp$ on $d^\perp$ with the strictly negative-definite scalar multiple $-\frac{11}{10}\kappa P_\perp$, and
    3. Uses the remaining freedom in $\ker(J^T) = \mathbb{R}\lambda$ to **cancel the third-order cubic flex term** along $d$!
  - In real algebraic geometry, an identity of the form
    $$\sum_{k=0}^{11} \Lambda_k(x)\, g_k(x) = -(\text{sum of squares}) < 0 \quad\text{with }\Lambda_k(x) > 0\text{ on the box}$$
    is a degree-1 **Schmüdgen/Putinar Positivstellensatz certificate** of infeasibility.

---

## Q4. What is the "4th-order Leibniz bound" ($c_4 = \sqrt{3}/32$), and did we really compute 4th derivatives of a 12-variable function?

We **did** bound all $12^4 = 20{,}736$ fourth partial derivatives $\frac{\partial^4 g_k}{\partial x_p \partial x_q \partial x_r \partial x_s}$ on $[-3^\circ, 3^\circ]^{12}$—**without ever having to compute or store a 20,736-entry tensor**, thanks to a remarkably clean property of rotation matrices!

Here is why:
1. **Why do we need a 4th-derivative bound at all?**
   - Our Positivstellensatz certificate uses the Taylor expansion of $g_k(x)$ at $x = 0$ up to degree 3 (linear $J$, quadratic $H^{(k)}$, and cubic $C^{(k)}$ along $d$).
   - By Taylor's theorem with Lagrange remainder, the exact difference between the true trigonometric function $g_k(x)$ and its degree-3 Taylor polynomial is bounded by
     $$|R_4(g_k; x)| \le \frac{1}{4!} \max_{\xi \in [-r, r]^{12}} \left| \sum_{p,q,r,s=1}^{12} \frac{\partial^4 g_k}{\partial x_p \partial x_q \partial x_r \partial x_s}(\xi)\, x_p x_q x_r x_s \right|.$$

2. **Why is the 4th derivative of $g_k(x)$ so easy to bound analytically?**
   - Look at what $g_k(x)$ actually is as a function of the 12 Euler-angle perturbations $x = (a_S, b_S, c_S, a_0, b_0, c_0, \dots)$:
     $$g_k(x) = -\langle n_{\text{polar}}(a_S, b_S, c_S),\; v_{\text{eq}}(a_m, b_m, c_m)\rangle.$$
   - For the 6 North–Equatorial contacts ($k = 0,\dots,5$), the North polar triangle $T_N$ is **fixed**! So $g_k(x)$ only depends on the **3** variables $(a_m, b_m, c_m)$ of a single equatorial triangle $E_m$:
     $$g_k(a_m, b_m, c_m) = -\langle n_{N,k},\; R_z(\Psi_m) R_z(a_m) R_y(b_m) R_x(c_m) R_z(-\Psi_m) v_{E_m}^*\rangle.$$
   - Every rotation matrix $R_z(a_m)$, $R_y(b_m)$, $R_x(c_m)$ is a linear combination of $1, \cos(\cdot), \sin(\cdot)$.
   - What happens when you differentiate $R_z(a_m) R_y(b_m) R_x(c_m) v^*$ **any number of times** with respect to $a_m, b_m, c_m$?
     Differentiating $R_z(a_m)$ just multiplies by the skew-symmetric generator $A_z = \begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$, which has operator norm $\|A_z\|_2 = 1$!
     Therefore, for **any** multi-index $(\alpha, \beta, \gamma)$ of total order $\alpha + \beta + \gamma = 4$,
     $$\left\| \frac{\partial^4}{\partial a_m^\alpha \partial b_m^\beta \partial c_m^\gamma} R(a_m, b_m, c_m) v^* \right\|_2 \le \|A_z\|_2^\alpha \|A_y\|_2^\beta \|A_x\|_2^\gamma \|v^*\|_2 \le 1!$$
     And since the unnormalized edge normal $n_{N,k} = v_{N,1} \times v_{N,2}$ has Euclidean length $\|n_{N,k}\|_2 = \sin(a^*) = \frac{3\sqrt{7}}{8} < \frac{3\sqrt{3}}{4}$, every single 4th partial derivative is bounded uniformly across the entire sphere!
   - Even better, for the 6 South–Equatorial contacts ($k = 6,\dots,11$), $g_k$ is a dot product between $R_S(a_S, b_S, c_S) n_S^*$ (depending on 3 variables) and $R_{E_m}(a_m, b_m, c_m) v_{E_m}^*$ (depending on 3 variables). By the **generalized Leibniz product rule** for the 4th derivative of a product $(u \cdot v)^{(4)} = \sum_{j=0}^4 \binom{4}{j} u^{(j)} \cdot v^{(4-j)}$, the sum of absolute 4th partial derivatives is bounded by a single closed-form constant $c_4 = \frac{\sqrt{3}}{32} \approx 0.0541266$.
   - And for the third derivatives $C^{(k)}_{pqr}$ at $x = 0$ (which only have $6^3 = 216$ non-zero entries per contact because each contact touches at most 2 triangles = 6 variables), `n5_local.py` evaluates those exact polynomials at $x = 0$ in $\mathbb{Q}(\sqrt{3})$.

---

## Q5. Why did previous branch-and-bound searches get stuck at $\sim 10^{12}$ boxes, and how did `n5_far.py` finish in $1.3 \times 10^7$ boxes?

*(`n5_far.py` has been removed: one of its pruning cuts was unsound, so its box count is not a proof. The spin elimination described here is still the main idea; the Lean search in `lean/N5Native` uses its own split tree and checker.)*

A naive branch-and-bound search over 5 triangles on $S^2$ has **12 continuous degrees of freedom** (after fixing $T_0$ at the North Pole): 4 triangle centers $(\theta_i, \phi_i) \in S^2$ (8 dimensions) plus 4 spin angles $\gamma_i \in [0, 2\pi/3)$ (4 dimensions).
- In 12 dimensions, splitting every coordinate just 10 times creates $2^{120} \approx 10^{36}$ boxes. Even pruning most of them leaves $\sim 10^{12}$ boxes near kissing configurations.

`n5_far.py` reduces the search from **12 dimensions to 8 dimensions** by eliminating all 4 spin angles $(\gamma_1, \gamma_2, \gamma_3, \gamma_4)$ analytically on every 8-D center box using **AC-3 arc consistency (`Constraint Satisfaction`) + geodesic parallel transport**:
1. Instead of branching on the 4 spin angles, we discretize each triangle's spin circle $[0, 120^\circ)$ into $M$ bins ($M = 36 \to 108 \to 216 \to 648$, stored as 64-bit integer bitmasks).
2. For each of the $\binom{5}{2} = 10$ pairs of triangles $(i, j)$, whether spin bin $s_i$ of triangle $i$ can coexist with spin bin $s_j$ of triangle $j$ depends **only on the geodesic distance $d_{ij}$ between their centers** (up to a known parallel-transport angle offset $\alpha_{ij}, \alpha_{ji}$)!
3. Therefore, `n5_far.py` precomputes a 1-D lookup table of valid relative spin bitmasks as a function of the single distance parameter $d_{ij} \in [0, 120^\circ]$.
4. On any 8-D center box, checking all $648^2 \approx 420{,}000$ spin pairs for all 10 triangle pairs takes **no trigonometry at all**—just bit-shifts and bitwise `AND`/`OR` operations on 64-bit words, followed by AC-3 domain propagation (`ac3_empty_domain_infeasible` in `GlobalCertificate.lean`). Whenever any one of the 5 triangles has its 648-bit spin mask reduced to `0`, the entire 4-dimensional spin torus $[0, 120^\circ)^4$ is eliminated at once!

---

## Q6. What is the "Zero-Distortion Isometry $Q$" in the Spin Bridge?

When the 8-D global search reaches the $2.62^\circ$ collar around the optimal center positions, the 5 triangle centers are within $2.62^\circ$ of their optimal positions, **but the 4 spins $(\gamma_1, \gamma_2, \gamma_3, \gamma_4)$ could a priori be anywhere in $[-60^\circ, 60^\circ]^4$**.
- Why can't `n5_far.py` eliminate spins that are $5^\circ$ away from optimal when the centers are within $2.62^\circ$? Because `n5_far.py` only tests **pairwise** compatibility $(i, j)$!
- In the optimal $K_{2,3}$ bipyramid, if you tilt an equatorial triangle $E_m$ slightly northward ($b_m > 0$), its top contact with $T_N$ gets tighter ($g_m$ decreases), **while its bottom contact with $T_S$ gets looser by the exact same amount** ($g_{3+m}$ increases)!
- In ordinary spherical coordinates $(\theta, \phi, \psi)$, the transformation between the North contact gradient and the South contact gradient is distorted by spherical curvature terms, leaving a $1.3^\circ$ dead zone where interval arithmetic cannot contract the spins.
- By introducing the reflection-rotation isometry
  $$Q = R_z(30^\circ)\,\operatorname{diag}(1, -1, 1), \qquad Q^T = Q, \qquad \det Q = -1,$$
  which maps the North polar triangle $T_N$ **bijectively** onto the South polar triangle $T_S$ and permutes the equatorial triangles, the intrinsic right-invariant coordinates $(a_m, b_m, c_m)$ satisfy the **exact linear identity** (`stage2_combined_F0..F2_gradient` in `LocalCertificate.lean`):
  $$\nabla\big((g_m + g_{3+m}) + 6(g_{6+2m} + g_{7+2m})\big)\big|_{x=0} \quad\text{has }\mathbf{zero}\text{ }(b_m, c_m)\text{ center components!}$$
- Adding the North and South contact inequalities cancels the unknown center perturbations $(b_m, c_m)$ to **zero**, isolating the spin perturbation $2a_m - a_S$ and contracting the spins from $[-60^\circ, 60^\circ]^4$ into $[-2.65^\circ, 2.65^\circ]^{12}$ in 0.67 seconds (13 interval steps).

---

## Q7. Where is each piece located in the folder?

| Component | File(s) | Role in the Proof |
| :--- | :--- | :--- |
| **Explanatory Notes** | `notes.md`, `notes.pdf` | Plain-language FAQ and conceptual walkthrough (this document) |
| **Main Manuscript** | `manuscripts/n5-triangles.md`, `.tex`, `.pdf` | Formal mathematical paper with theorems, tables, and figures |
| **Interactive 3D Models** | `docs/viewer/index.html`, `docs/viewer/models/*.glb` | Self-contained WebGL viewer & watertight 2-manifold 3D models of the 3 local maxima |
| **Exact $\mathbb{Q}(\sqrt{3})$ Feasibility** | `python/n5_exact_verify.py`, `lean/SphereTriangles/OptimalConfig.lean` | Exact symbolic verification of $K_{2,3}$ at $\cos\theta^* = -1/7$ (Layer 1) |
| **Local Positivstellensatz & Spin Bridge** | `python/n5_local.py`, `lean/SphereTriangles/LocalCertificate.lean` | Exact $\mathbb{Q}(\sqrt{3})$ multiplier $K_0$, flex cancellation, and 13-step spin bridge (Layer 2) |
| **Global 8-D Branch-and-Bound** | `lean/N5Native`, `lean/N5F64`, `lean/N5Far`, `n5native/` (formerly `python/n5_far.py`, removed) | Global 8-D center search outside the $6^\circ$ collar, run inside Lean with `native_decide` |
| **Collar to Local Cube** | `lean/N5Pilot` | Kernel-checked certificates from the $6^\circ$ collar to the optimum |
| **Top-Level Lean 4 Theorems** | `lean/SphereTriangles/Theorem.lean`, `lean/N5Native/Optimal.lean` | `n5_equilateral_spherical_triangles_sharp_bound` (from `hRed`) and `n5_optimal` (the full theorem) |

---

## Q7. A Worked Toy Example: Proving the Global Minimum of $y(x) = (x - 1)^2(0.1 + (x + 1)^2)$

Suppose someone hands you the expanded 4th-degree polynomial
$$y(x) = x^4 - 1.9\,x^2 - 0.2\,x + 1.1$$
(without telling you how it factors), and asks you to prove rigorously that **$y(x) \ge 0$ for all $x \in [-2, 2]$, with a unique global minimum $y(1) = 0$ at $x = 1$**, despite the competing local minimum near $x = -1$ (specifically at $x = -\frac{1}{2} - \frac{\sqrt{5}}{5} \approx -0.9472$, where $y \approx 0.3897$).

Here is how the exact same **box-search + local-certificate** pipeline proves this sharp inequality, and why neither pure box subdivision nor a single local Taylor expansion can do it alone.

### Step 1: Why pure interval box subdivision fails at $x = 1$
If you evaluate $y(X) = X^4 - 1.9\,X^2 - 0.2\,X + 1.1$ using naive interval arithmetic on a small box $X = [1 - \delta, 1 + \delta]$ centered at the global minimum $x = 1$, the **interval dependency effect** (since $X$ appears three times with mixed signs) always gives a **strictly negative lower bound**:
- $\delta = 0.5 \implies y([0.5, 1.5]) = [-3.4125, +5.5875]$
- $\delta = 0.01 \implies y([0.99, 1.01]) = [-0.0796, +0.0804]$
- $\delta = 10^{-6} \implies y([1 - 10^{-6}, 1 + 10^{-6}]) = [-8 \times 10^{-6}, +8 \times 10^{-6}]$

Even if you use the Lipschitz bound $y(x) \ge y(\text{mid}) - L \cdot \delta$, right at $\text{mid} = 1$ you have $y(1) = 0$, so $0 - L\cdot\delta < 0$ for every $\delta > 0$. **Pure box subdivision can never eliminate a box containing the true global minimum!**

### Step 2: Global box search outside the collar $[0.5, 1.5]$ (analog of `n5_far.py`)
Excise the collar $[0.5, 1.5]$ around $x = 1$. On the remaining domain $[-2, 0.5] \cup [1.5, 2.0]$ (which includes the false local minimum at $x \approx -0.9472$), $y(x)$ is strictly positive ($\ge 0.3897$ near $-0.9472$). Running standard interval bisection on $[-2, 0.5] \cup [1.5, 2.0]$ terminates in **15 leaf boxes (28 interval evaluations total)**:

| Leaf box $[a, b]$ | Interval enclosure of $y([a, b])$ | Status |
|---|---|---|
| $[-2.000, -1.688]$ | $[+1.9466, +12.0895]$ | Pruned ($> 0$) |
| $[-1.688, -1.531]$ | $[+1.4934, +5.0917]$ | Pruned ($> 0$) |
| $[-1.531, -1.375]$ | $[+0.4945, +3.3118]$ | Pruned ($> 0$) |
| $[-1.375, -1.297]$ | $[+0.5959, +1.7539]$ | Pruned ($> 0$) |
| $[-1.297, -1.219]$ | $[+0.3544, +1.3659]$ | Pruned ($> 0$) |
| $[-1.219, -1.141]$ | $[+0.1986, +1.0781]$ | Pruned ($> 0$) |
| $[-1.141, -1.062]$ | $[+0.1150, +0.8759]$ | Pruned ($> 0$) |
| $[-1.062, -0.984]$ | $[+0.0909, +0.7458]$ | Pruned ($> 0$, straddles local min) |
| $[-0.984, -0.906]$ | $[+0.1147, +0.6754]$ | Pruned ($> 0$, straddles local min) |
| $[-0.906, -0.750]$ | $[+0.0060, +0.8870]$ | Pruned ($> 0$) |
| $[-0.750, -0.125]$ | $[+0.0565, +1.5367]$ | Pruned ($> 0$) |
| $[-0.125, +0.500]$ | $[+0.5250, +1.1875]$ | Pruned ($> 0$) |
| $[+1.500, +1.625]$ | $[+0.8203, +3.4979]$ | Pruned ($> 0$) |
| $[+1.625, +1.750]$ | $[+1.9042, +5.1367]$ | Pruned ($> 0$) |
| $[+1.750, +2.000]$ | $[+2.4789, +10.9313]$ | Pruned ($> 0$) |

Notice how the false local minimum at $x \approx -0.9472$ causes the boxes near $-1$ to subdivide slightly finer (width $0.078$), just as our $97.628^\circ$ and $97.625^\circ$ local maxima on $S^2$ require finer subdivision in `n5_far.py`, before all 15 boxes are rigorously eliminated.

### Step 3: Local Taylor + Remainder certificate inside the collar $x \in [0.5, 1.5]$ (analog of `n5_local.py`)
Inside the collar $x \in [0.5, 1.5]$, set $u = x - 1 \in [-0.5, 0.5]$ and expand $y(1 + u)$ in its Taylor series at $u = 0$:
$$y(1 + u) = \underbrace{y(1)}_{=\,0} + \underbrace{y'(1)}_{=\,0}\,u + \frac{1}{2}\underbrace{y''(1)}_{=\,8.2}\,u^2 + \frac{1}{6}\underbrace{y'''(1)}_{=\,24}\,u^3 + \frac{1}{24}\underbrace{y^{(4)}(\xi)}_{=\,24}\,u^4 = 4.1\,u^2 + 4\,u^3 + u^4.$$
1. **Exact symbolic zeros:** By exact rational arithmetic, $y(1) = 1 - \frac{19}{10} - \frac{1}{5} + \frac{11}{10} = 0$ and $y'(1) = 4 - \frac{38}{10} - \frac{1}{5} = 0$.
2. **Factor out $u^2$ and bound the coefficient strictly above zero:**
   $$y(1 + u) = u^2\,\Big(4.1 + 4\,u + u^2\Big).$$
   On the collar $u \in [-0.5, 0.5]$, the 3rd-order term $|4u| \le 2.0$ and 4th-order remainder $|u^2| \le 0.25$ are bounded by $2.25$, so the quadratic coefficient satisfies the **strict inequality**
   $$M(u) = 4.1 + 4u + u^2 \;\ge\; 4.1 - 2.0 - 0.25 = 1.85 > 0 \qquad \forall u \in [-0.5, 0.5].$$
   Therefore, on the entire collar $u \in [-0.5, 0.5]$,
   $$y(1 + u) \ge 1.85\,u^2 \ge 0,$$
   with equality **if and only if $u = 0$ ($x = 1$)**!
   *(Alternatively, completing the square gives the exact global sum-of-squares Positivstellensatz identity $y(1+u) = u^2((u+2)^2 + 0.1) \ge 0.1 u^2$ everywhere on $\mathbb{R}$.)*

### Step 4: Two-Variable Constrained Toy Example Showing the Multiplier $\Lambda(u,v) = \lambda - K_0(u,v)$
In our 1-D quartic example, $y''(1) = 8.2 > 0$ was already positive definite in one variable. To see why our $N = 5$ proof needed the **position-dependent Positivstellensatz multiplier $\Lambda(x) = \lambda - K_0 x$**, consider maximizing $\Delta\rho$ near $(u, v) = (0, 0)$ subject to two nonlinear contact inequalities:
$$g_1(u, v, \Delta\rho) = -\Delta\rho + v - u^2 \ge 0, \qquad g_2(u, v, \Delta\rho) = -\Delta\rho - v + 2uv + v^2 \ge 0.$$
- **Why $(0,0)$ has a first-order flex:** At $\Delta\rho = 0$, the linear parts of $g_1, g_2$ are $+v$ and $-v$. Thus the Jacobian $J = \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$ has **rank 1**: $u$ is a first-order flex ($d = (1,0)^T \in \ker J$, analogous to our twisting mode $s_x$), and $v$ is the constrained direction ($e_\perp$).
- **Why constant multipliers $\lambda = (1, 1)^T \in \ker(J^T)$ fail:** Adding the two constraints with constant weights $(1, 1)$ cancels $+v$ and $-v$, leaving
  $$1 \cdot g_1 + 1 \cdot g_2 = -2\,\Delta\rho - u^2 + 2uv + v^2.$$
  Because of $+2uv + v^2$, this quadratic form is **indefinite** (it is $+v^2 > 0$ along $u = 0$), so constant multipliers cannot prove $\Delta\rho \le 0$!
- **How the linear multiplier $\Lambda(u,v) = \lambda - K_0(u,v)$ fixes it:** On the collar $(u, v) \in [-0.4, 0.4]^2$, choose the strictly positive position-dependent multipliers
  $$\Lambda_1(u, v) = 1 - u - v \ge 0.2 > 0, \qquad \Lambda_2(u, v) = 1 + u + v \ge 0.2 > 0.$$
  Now take the positive combination $\Lambda_1(u,v) g_1 + \Lambda_2(u,v) g_2 \ge 0$:
  $$\begin{aligned}
  0 \;\le\; \Lambda_1 g_1 + \Lambda_2 g_2 &= (1 - u - v)(-\Delta\rho + v - u^2) + (1 + u + v)(-\Delta\rho - v + 2uv + v^2) \\
  &= -2\,\Delta\rho \;+\; \underbrace{\big((-u^2 + 2uv + v^2) - 2v(u + v)\big)}_{=\,-(u^2 + v^2)} \;+\; \underbrace{\big(u^3 + u^2 v + 2u^2 v + 2u v^2 + u v^2 + v^3\big)}_{\text{cubic terms } O(\|(u,v)\|^3)}.
  \end{aligned}$$
  Look at what the linear correction $-K_0(u,v) = \mp(u+v)$ did when multiplied by the linear part $\pm v$ of $g_1, g_2$: it generated $-2v(u+v) = -2uv - 2v^2$, which **simultaneously canceled the cross-term $+2uv$ and turned $+v^2$ into $-v^2$**, yielding the exact negative-definite quadratic form $-(u^2 + v^2)$! That is the exact mechanism of `positivstellensatz_quadratic_identity` in `LocalCertificate.lean`.

---

## Q8. What about $N = 2$ and $N = 3$? Can we prove $\theta^*(3) = 120^\circ$ rigorously, and what are its local maxima?

As noted in the problem setup, the exact regular tilings of $S^2$ by congruent equilateral spherical triangles are:
- **$N = 2$ (degenerate dihedron / two hemispheres):** $\theta^*(2) = 180^\circ$, where each hemisphere is bounded by the equator with 3 vertices spaced $120^\circ$ apart ($a = \arccos(-1/2) = 120^\circ$).
- **$N = 4$ (regular tetrahedron):** $\theta^*(4) = 120^\circ$ ($a = \arccos(-1/3) \approx 109.47122063^\circ$).
- **$N = 8$ (regular octahedron):** $\theta^*(8) = 90^\circ$ ($a = 90^\circ$). Attained by the octahedron and also by the twisted packings (southern hemisphere rotated about the axis); the optimum is **not unique** (`N8Twist.lean`).
- **$N = 20$ (regular icosahedron):** $\theta^*(20) = 72^\circ$ ($a = \arccos(\frac{\sqrt{5}}{5}) \approx 63.4349^\circ$).

What happens at **$N = 3$**? Naively, since 3 triangles of angle $120^\circ$ only cover $\frac{3}{4}$ of the sphere (leaving one entire tetrahedral face empty), one would expect $\theta^*(3)$ to lie strictly between $120^\circ$ and $180^\circ$ (the area bound gives $\theta \le 140^\circ$, and the 3-cap inradius bound $r \le 60^\circ$ gives $\theta \le \arccos(-5/8) \approx 128.6822^\circ$).

Instead, **$\theta^*(3) = 120^\circ = \arccos(-1/2)$ ($\cos a^*(3) = -1/3$)**! Even better: we now have both an **exact division-free polynomial proof** (formalized with 0 `sorry`s and 0 custom axioms in `lean/SphereTriangles/N3Optimal.lean`) and a **complete computer-assisted branch-and-bound + Positivstellensatz proof and landscape classification** (`python/n3_proof.py` & `results/n3_proof.json`), which revealed a remarkable surprise about the global and local maxima at $N = 3$:

### 1. Exact Division-Free Polynomial Proof of $\theta^*(3) = 120^\circ$ ("The Dual-Cone / Lune Theorem")
Let $T = (v_0, v_1, v_2)$ be an equilateral spherical triangle with unit vertices and pairwise edge cosine $c = \cos a \in (-1/2, 0]$ ($\theta \in [90^\circ, 180^\circ)$), and let $e_0 = v_1 \times v_2,\, e_1 = v_2 \times v_0,\, e_2 = v_0 \times v_1$ be its unnormalized inward edge normals.
- **Exact Dual-Cone Identity (`equilateral_dual_cone_inner_identity` in `N3Optimal.lean`):** For any two vectors $n_1, n_2 \in \mathbb{R}^3$ with $\alpha_k = \langle n_1, v_k \rangle$ and $\beta_k = \langle n_2, v_k \rangle$, expanding $\det(T) n_i = \sum_{k=0}^2 \langle n_i, v_k \rangle e_k$ via `cramer3_vec` and applying Lagrange's identity ($\langle e_k, e_k \rangle = 1 - c^2$, $\langle e_k, e_m \rangle = c^2 - c$ for $k \ne m$) gives the exact polynomial identity:
  $$\det(T)^2 \langle n_1, n_2 \rangle = (1 - c) \Big[ (1 + 2c)\sum_{k=0}^2 \alpha_k\beta_k - c \Big(\sum_{k=0}^2 \alpha_k\Big)\Big(\sum_{m=0}^2 \beta_m\Big) \Big],$$
  and setting $n_1 = n_2 = n \in S^2$ (`equilateral_dual_cone_norm_identity`) gives:
  $$(1 - c^2)(\alpha_0 + \alpha_1 + \alpha_2)^2 - \det(T)^2 = 2(1 - c)(1 + 2c)(\alpha_0\alpha_1 + \alpha_1\alpha_2 + \alpha_2\alpha_0).$$
- **Exact Dual-Cone Inequality (`equilateral_dual_cone_inequality`):** Whenever $c \in (-1/2, 0]$ (so $1 - c > 0$, $1 + 2c > 0$, $1 - c^2 > 0$, and $-c \ge 0$) and $n_1, n_2 \in S^2$ lie in the dual cone $T^* = \{n : \langle n, v_k \rangle \ge 0\}$ ($\alpha_k, \beta_k \ge 0$), we have $\det(T)^2 \le (1 - c^2)(\sum \alpha_k)(\sum \beta_k)$ and hence:
  $$(1 + c)\langle n_1, n_2 \rangle \ge -c \qquad \Big(\text{i.e. } \langle n_1, n_2 \rangle \ge -\frac{c}{1+c} = -\cos\theta\Big),$$
  with equality (for $c < 0$) if and only if $n_1$ and $n_2$ are two distinct inward unit edge normals of $T$.
- **Three-Triangle Lune Bound (`n3_lune_edge_cos_ge_neg_one_third`):** For any 3 pairwise interior-disjoint triangles $(T_0, T_1, T_2)$ with edge cosine $c \in (-1/2, 0]$, let $u_{01}, u_{12}, u_{20} \in S^2$ be separating unit normals oriented cyclically ($u_{01}, -u_{20} \in T_0^*$, $-u_{01}, u_{12} \in T_1^*$, $-u_{12}, u_{20} \in T_2^*$). Applying the Dual-Cone Inequality to each triangle gives $(1 + c)\langle u_{ij}, u_{jk} \rangle \le c$, and summing over all 3 triangles gives:
  $$0 \le (1 + c)\|u_{01} + u_{12} + u_{20}\|^2 = 3(1 + c) + 2(1 + c)\big(\langle u_{01}, u_{12} \rangle + \langle u_{12}, u_{20} \rangle + \langle u_{20}, u_{01} \rangle\big) \le 3(1 + 3c),$$
  which immediately proves **$c = \cos a \ge -1/3 \iff \cos\theta \ge -1/2 \iff \theta \le 120^\circ$**!

### 2. Discovery of TWO Non-Isometric Global Maxima at $\theta^*(3) = 120^\circ$: Class I $(+,+,+)$ and Class II $(+,+,-)$
When does equality $c = -1/3$ ($\theta = 120^\circ$) hold in the Lune Theorem? Exactly when $u_{01} + u_{12} + u_{20} = 0$ and $\langle u_{ij}, u_{jk} \rangle = -1/2$, meaning the three separating great circles are **three meridians meeting at antipodal poles $\pm V_0 \in S^2$ at $120^\circ$ dihedral angles**, partitioning $S^2$ into three $120^\circ$ spherical lunes $(W_0, W_1, W_2)$! Inside each $120^\circ$ lune $W_k$, the two lune boundaries must be two edges of $T_k$, so their shared vertex (orthogonal to both lune normals) must be either **$+V_0$ (the North Pole of the lune, giving the northern face $F_k^+$)** or **$-V_0$ (the South Pole of the lune, giving the antipodal southern face $F_k^-$)**.

Because the 3 triangles are decoupled across the 3 lunes once the meridian walls are fixed, there are **$2^3 = 8$ discrete optimal states $(\epsilon_0, \epsilon_1, \epsilon_2) \in \{+, -\}^3$**, which partition into **two distinct non-isometric global maximum classes modulo $\mathrm{O}(3) \times S_3$**:

| Global Maximum Class | Lune States ($2^3=8$) | Point Group | Center Cosines $\langle c_i, c_j \rangle$ | Center Distances $d(c_i, c_j)$ | Boundary Contacts at $\theta^* = 120^\circ$ | Multi-Start Convergence ($995$ runs) |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: |
| **Class I: 3-Face Regular Tetrahedron $(F_0^+, F_1^+, F_2^+)$** (`n3TetrahedralPacking`) | $2/8$ ($25\%$) $(+,+,+), (-,-,-)$ | $C_{3v}$ (order 6) | $(-\frac{1}{3}, -\frac{1}{3}, -\frac{1}{3})$ | $(109.47^\circ, 109.47^\circ, 109.47^\circ)$ | 3 full shared edges meeting at $+V_0$ | $254 / 995$ ($25.53\%$) |
| **Class II: Antipodal-Lune Packing $(F_0^+, F_1^+, F_2^-)$** (`n3FlippedLunePacking`) | $6/8$ ($75\%$) $(+,+,-)$, etc. | $C_s$ (order 2) | $(-\frac{1}{3}, -\frac{5}{9}, -\frac{5}{9})$ | $(109.47^\circ, 123.75^\circ, 123.75^\circ)$ | 1 full edge $(F_0^+, F_1^+)$ + 2 partial meridian edges of length $2a^* - \pi = \arccos(7/9) \approx 38.94^\circ$ (4 interior vertex-on-edge contacts $W_2 = \frac{2}{3}V_0 + V_3$, etc.) | $741 / 995$ ($74.47\%$) |

In $\mathbb{Q}(\sqrt{3})$, with $V_0 = \frac{\sqrt{3}}{3}(1,1,1),\, V_1 = \frac{\sqrt{3}}{3}(1,-1,-1),\, V_2 = \frac{\sqrt{3}}{3}(-1,1,-1),\, V_3 = \frac{\sqrt{3}}{3}(-1,-1,1)$, the flipped face $F_2^-$ has exact unit vertices $W_0 = -V_0 = \frac{\sqrt{3}}{3}(-1,-1,-1)$, $W_1 = V_1 + \frac{2}{3}V_0 = \frac{\sqrt{3}}{9}(5,-1,-1)$, and $W_2 = V_3 + \frac{2}{3}V_0 = \frac{\sqrt{3}}{9}(-1,-1,5)$. Both `n3TetrahedralPacking` and `n3FlippedLunePacking` are formally verified in `lean/SphereTriangles/N3Optimal.lean`.

### 3. Local Certificates (Second-Order Positivstellensatz) & Global 3-D Branch-and-Bound (`python/n3_proof.py`)
- **Why both Class I and Class II require a 2nd-order Positivstellensatz certificate (not 1st-order Farkas):** Because the three meridian normals satisfy $n_{01} + n_{12} + n_{20} = 0$, the 6-D relative rotation space $\mathrm{SO}(3)^2$ (parameterized by $R_1 = R_z(x_0)R_y(x_1)R_x(x_2)$, $R_2 = R_z(x_3)R_y(x_4)R_x(x_5)$) has a **rank-5 Jacobian** at both Class I and Class II, with the exact same 1-D first-order tangential edge-sliding flex $d = (-1, 0, 1, -1, 1, 0)^T \in \ker J_{\text{I}} = \ker J_{\text{II}}$ (where $\omega_1 - \omega_0 = \frac{3}{2}n_{01}$, $\omega_2 - \omega_1 = \frac{3}{2}n_{12}$, $\omega_0 - \omega_2 = \frac{3}{2}n_{20}$). At second order, rotating a vertex $P$ around its own edge normal curves it into the forbidden hemisphere:
  * **Class I Certificate:** Evaluating each shared edge at $t_1 = 5/8, t_2 = 7/8$ gives $\lambda_{\text{I}} = (1,1,1,1,1,1)^T > 0$, $\lambda_{\text{I}}^T J_{\text{I}} = 0$, shape slope $-\lambda_{\text{I}} \cdot \partial g/\partial\tau = 16\sqrt{3} > 0$, and strict negative second-order flex curvature **$d^T L_{xx}^{\text{I}} d = -\frac{4\sqrt{3}}{3} \approx -2.309401 < 0$**.
  * **Class II Certificate:** Using $t_1 = 5/8, t_2 = 7/8$ on edge $(F_0^+, F_1^+)$ and the 4 interior vertex-on-edge contacts $(V_3, W_2, V_1, W_1)$ gives $\lambda_{\text{II}} = (4,4,3,3,3,3)^T > 0$, $\lambda_{\text{II}}^T J_{\text{II}} = 0$, and **$d^T L_{xx}^{\text{II}} d = -\frac{16\sqrt{3}}{3} \approx -9.237604 < 0$**.
- **Global 3-D Branch-and-Bound Exclusion (`python/n3_proof.py`):** Outside collars of radius $R_{\text{collar}} = 0.08\text{ rad}$ around $\text{PT}_{\text{I}} = (109.47^\circ, 109.47^\circ, 120^\circ)$ and $\text{PT}_{\text{II}} = (109.47^\circ, 123.75^\circ, 160.89^\circ)$ in the reduced 3-D center space $(\beta_1, \beta_2, \gamma_2)$, our vectorized branch-and-bound with precomputed vertex-normal separation table $S_{\text{tab}}$ ($128 \times 144 \times 144$, built in $1.46\text{ s}$), 3-cycle AC-3, and $6\times$ sub-bin spin refinement ($M_{\text{eff}} = 864$) **prunes 100% of boxes at Depth 21 after visiting just 5,453 boxes in 34.78 seconds**!

### 4. Are There Any Strict Local Maxima Below $120^\circ$ for $N = 3$? (No—Only Exact Algebraic Saddle Points!)
Unlike $N = 5$ (which has two strict local maxima below $\theta^*(5)$ because 5-triangle contact graphs with 12 incidences can jam asymmetrically), **$N = 3$ has NO strict local maxima with $\theta < 120^\circ$**: across 1,000 random multi-start SLSQP optimizations (995 feasible starts), **100% converged to $\theta = 120^\circ$** ($25.53\%$ to Class I and $74.47\%$ to Class II, matching the exact $1:3$ ratio of lune sign states). Because any 3 triangles are separated by 3 great circles forming 3 spherical lunes, any configuration with $\theta < 120^\circ$ can continuously widen its lunes to $120^\circ$ while each triangle slides freely along its lune meridian to either $+V_0$ or $-V_0$. However, when $T_2$ crosses the equator ($\beta_2 = 90^\circ$) along a transition path between Class I $(+,+,+)$ and Class II $(+,+,-)$, or under symmetry constraints ($C_s, C_{3h}, C_{2v}, D_{3h}$), there are **four exact algebraic saddle / mountain-pass configurations**:

| Stationary / Saddle Point | Symmetry | Exact Algebraic Equation | Exact $\cos\theta$ | Angle $\theta$ |
| :--- | :---: | :--- | :---: | :---: |
| **1. Tilted Mountain-Pass Saddle (Class I $\leftrightarrow$ Class II)** | $C_s$ | $R + \arctan(\frac{1}{2}\tan R) = 2\pi - 2\theta \iff 4\cos^4\theta - 8\cos^3\theta + 4\cos^2\theta + 2\cos\theta - 1 = 0$ | $-0.4734826641$ | **$118.26060233^\circ$** |
| **2. $C_{3h}$ Equatorial Turbine Saddle (Fixed-$120^\circ$-Lune Pass)** | $C_{3h}$ | $R + \arctan(\frac{1}{2}\tan R) = \frac{2\pi}{3} \iff \tan^2 R - \sqrt{3}\tan R - 2 = 0$ | $-\frac{1+\sqrt{33}}{16} \approx -0.42153517$ | **$114.93154690^\circ$** |
| **3. $C_{2v}$ Untwisted Mountain-Pass Saddle** | $C_{2v}$ | $2\arctan(\frac{\sqrt{3}}{2}\tan R) = 2\pi - 2\theta \iff 9\cos^6 R + \cos^4 R + 7\cos^2 R - 1 = 0$ | $-0.4177874778$ | **$114.69498031^\circ$** |
| **4. $D_{3h}$ Equatorial Hourglass Belt Saddle** | $D_{3h}$ | $2\arctan(\frac{\sqrt{3}}{2}\tan R) = \frac{2\pi}{3} \iff \tan R = 2,\; \cos a = -\frac{1}{5}$ | $-\frac{1}{4} = -0.25000000$ | **$104.47751219^\circ$** |


### 5. What Does "Saddle Point" or "Anti-Optimal (Jamming Minimum)" Mean When Triangles Can Always Shrink?
**The puzzle.** Optimality of a configuration means any perturbation would overlap or force $\theta$ to decrease. But no configuration can be *minimal* in $\theta$: one can always shrink the triangles into empty slack space and reduce $\theta$ (down to $60^\circ$). So what can "anti-optimal" or "saddle" mean?

**The resolution: eliminate the shrinking freedom.** On the raw feasible set $\{(q,\theta)\}$, $\theta$ has no non-trivial minimum. Instead, fix the arrangement $q \in \mathrm{SO}(3)^N$ (triangle centers and spins) and inflate all $N$ triangles simultaneously until the first pair collides. This defines the *contact (first-collision) angle*
$$\theta_{\max}(q) := \sup\bigl\{\theta \in (\pi/3,\pi) : T_1(q_1,\theta),\dots,T_N(q_N,\theta)\ \text{have pairwise disjoint interiors}\bigr\}.$$
The packing problem is $\theta^*(N) = \max_q \theta_{\max}(q)$, and $\theta_{\max}$ is a genuine function with maxima, saddles, and minima:
- **Local maximum (optimal contact configuration):** every small perturbation of positions/spins makes the triangles collide *earlier*, $\theta_{\max}(q) \le \theta_{\max}(q^*)$. (Class I and Class II at $120^\circ$.)
- **Saddle point of $\theta_{\max}$:** some perturbations cause earlier collision, others open clearance so the triangles can expand further before colliding. (Tilted Equatorial: best spin on the equatorial slice, but can escape upward off the equator toward $120^\circ$.)
- **Anti-optimal (jamming minimum / worst-spin contact):** on a slice of arrangements (e.g. circumcenters on the equator, $\delta = 0$), *every* perturbation of the orientation on that slice opens clearance and lets the triangles expand to a *strictly larger* contact angle. It is the worst spin there, the one that jams earliest.

**Concrete example: the 1-D equatorial contact curve $\theta_{\max}(\psi)$.** Put three triangles with circumcenters $120^\circ$ apart on the equator with common spin $\psi$, and inflate until neighbors touch across the $120^\circ$ lune boundaries:
- $\psi = 0^\circ$ (Tilted): narrowest in longitude, jams last at $\theta_{\max} = \arccos\!\bigl(-\tfrac{1+\sqrt{33}}{16}\bigr) \approx 114.93^\circ$ — **best equatorial spin** (a maximum along the curve, but a saddle of the full landscape).
- $\psi = \pm 90^\circ$ (Upright): the two wide vertices stick out sideways, the width $W = 2\arctan(\frac{\sqrt3}{2}\tan R)$ is largest, and the triangles jam earliest at $\theta_{\max} = \arccos(-1/4) \approx 104.48^\circ$ — **worst equatorial spin**, the jamming minimum.

Rotating the spin away from $\pm 90^\circ$ either way tucks the wide vertices in, opens clearance, and strictly raises $\theta_{\max}$; that is what "anti-optimal" means. (In the manuscript: $(\delta^*,0)$ is a strict local maximum of the width $W_{\mathrm{up}}$ in $\Delta\psi$ — larger width means earlier collision.)
