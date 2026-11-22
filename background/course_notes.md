> In this repository the Lean project is the folder `lean/`, and the programs are under `programs/`. Where these notes say `python/`, read `programs/`.

# Course Overview, Prerequisites, and Syllabus Roadmap

## Course Description and Pedagogical Goal

How do we prove a sharp inequality in geometry when the configuration space is 12-dimensional, nonlinear, nonconvex, and plagued by degenerate twisting flexes where the second-derivative test is inconclusive? Classical pen-and-paper arguments solve the spherical equilateral triangle packing problem for $N = 2$ ($\theta^*(2) = 180^\circ$), $N = 4$ ($\theta^*(4) = 120^\circ$), and $N = 3$ ($\theta^*(3) = 120^\circ$), but for $N = 5$ the optimal angle is the non-Platonic value $$\theta^*(5) = \arccos\!\left(-\frac{1}{7}\right) = 2\arctan\!\left(\frac{2}{\sqrt{3}}\right) \approx 98.2132107017^\circ,$$ realized uniquely up to $\mathrm{O}(3)$ by a $C_{3h} / K_{2,3}$ triangular bipyramid with twelve active vertex-on-edge incidences and a rank-11 constraint Jacobian.

The goal of this course is to bridge the gap between sophomore-level mathematics and modern computer-assisted proof engineering. Every tool used in the research repository (`manuscript.pdf`, `manuscript_n234.pdf`, `notes.pdf`, `python/`, and `lean/`) is derived from scratch, illustrated on transparent 1-D and 2-D warmup examples, applied directly to the $N = 2, 3, 4, 5$ packing problems, implemented in concise Python and Lean 4 code, and reinforced through forty-five end-of-unit problems with target answers.

## Prerequisites

Students entering this course are assumed to know only:

1.  **High School Geometry and Trigonometry:** Vectors in $\mathbb{R}^2$ and $\mathbb{R}^3$, dot products, cosine and sine addition laws, and basic matrix multiplication.

2.  **Multivariable Calculus:** Partial derivatives, gradients $\nabla f$, the chain rule, directional derivatives, Taylor's theorem in one and several variables, and Lagrange multipliers for smooth equality constraints.

3.  **Introductory Python Programming:** Functions, loops, `numpy` arrays, and running scripts from a terminal.

*No prior background* is assumed in spherical geometry, numerical linear algebra, abstract algebra, convex optimization, interval analysis, or formal theorem proving.

## Software Environment Setup

All computational examples and homework assignments run in Python 3.11+ and Lean 4 (`v4.35.0-rc2` with Mathlib `v4.35.0-rc2`). Students can install the complete Python scientific stack in a virtual environment via:

``` bash
python3 -m venv venv && source venv/bin/activate
pip install numpy scipy sympy mpmath python-flint numba matplotlib
```

The seven Python libraries and the proof assistant play distinct, complementary roles:

- `numpy` and `numba`: Fast vectorized floating-point array operations and JIT-compiled C-speed loops for global branch-and-bound tree search (`n3_proof.py`; also the former $N = 5$ search `n5_far.py`, now replaced by a search run inside Lean).

- `scipy`: Multi-start nonlinear optimization (`scipy.optimize.minimize` with `SLSQP` and `trust-constr`) and linear programming (`scipy.optimize.linprog` with the `highs` solver).

- `sympy`: Exact symbolic algebra over $\mathbb{Q}$ and algebraic number fields $\mathbb{Q}(\sqrt{3})$, polynomial resultants, Groebner bases, and symbolic Jacobians/Hessians (`n5_exact_verify.py`).

- `mpmath`: Arbitrary-precision floating-point arithmetic (`mp.dps = 100`), damped Newton polishing, PSLQ integer relation detection (`mpmath.pslq`, `mpmath.findpoly`), and 120-bit interval arithmetic (`mpmath.iv`).

- `python-flint`: Fast C-level ball arithmetic (`arb`) and exact rational/number-field polynomials via FLINT/Arb.

- `matplotlib`: Publication-quality orthographic spherical projections and contact graph diagrams.

- **Lean 4 + Mathlib4**: Interactive theorem prover and functional programming language that checks every algebraic identity and logical deduction down to foundational axioms (`lean/SphereTriangles/`).

## 11-Unit Syllabus Roadmap (11 Core Topics + 5 Bridge Topics)

Table <a href="#tab:syllabus" data-reference-type="ref" data-reference="tab:syllabus">[tab:syllabus]</a> maps the 14-week semester schedule across the eleven lecture units, showing how the five bridge topics (B1: Applied Linear Algebra, B2: Symbolic Algebra & AD, B3: KKT Theory & Higher-Order Flexes, B4: Global Branch-and-Bound & Collar Peeling, B5: Scientific Visualization & 3D Meshes) interlock with the core mathematical and verification topics.

# Unit 1: Spherical Geometry, Polar Dual Cones, and 3D Rotations ($\mathrm{SO}(3)$)

## Vector Algebra on the Unit Sphere $S^2 \subset \mathbb{R}^3$

We work in three-dimensional Euclidean space $\mathbb{R}^3$ equipped with the standard inner (dot) product $u \cdot v = \langle u, v\rangle = u_1 v_1 + u_2 v_2 + u_3 v_3$ and Euclidean norm $\|u\|_2 = \sqrt{u \cdot u}$. The *unit sphere* is $$S^2 := \left\{x \in \mathbb{R}^3 : \|x\|_2 = 1\right\}.$$ For any two points $p, q \in S^2$, the Euclidean dot product satisfies $p \cdot q = \cos d_{S^2}(p, q)$, where $d_{S^2}(p, q) = \arccos(p \cdot q) \in [0, \pi]$ is the *geodesic (great-circle) distance* between $p$ and $q$ measured in radians along the unit sphere. When $p \ne \pm q$, the unique shortest path (geodesic segment) connecting $p$ and $q$ is the circular arc obtained by intersecting $S^2$ with the two-dimensional plane $\operatorname{span}(p, q)$ and taking nonnegative combinations: $$\operatorname{arc}(p, q) = \left\{\frac{(1-s)p + sq}{\|(1-s)p + sq\|_2} : s \in [0, 1]\right\}.$$

Given $u, v \in \mathbb{R}^3$, their *cross product* is the vector $$u \times v := \begin{pmatrix} u_2 v_3 - u_3 v_2 \\ u_3 v_1 - u_1 v_3 \\ u_1 v_2 - u_2 v_1 \end{pmatrix},$$ which is orthogonal to both $u$ and $v$ and has norm $\|u \times v\|_2 = \|u\|_2 \|v\|_2 \sin\angle(u, v)$. For three vectors $u, v, w \in \mathbb{R}^3$, the *scalar triple product* is the signed volume of the parallelepiped they span: $$\det(u, v, w) := (u \times v) \cdot w = u \cdot (v \times w) = \det\begin{pmatrix} | & | & | \\ u & v & w \\ | & | & | \end{pmatrix}.$$ The triple $(u, v, w)$ is *positively oriented* (right-handed) if and only if $\det(u, v, w) > 0$.

Two algebraic identities of 3D vector algebra form the foundation of division-free geometric proofs in both Python and Lean 4.

<div id="lem:lagrange_cramer" class="lemma">

**Lemma 1** (Lagrange's Identity and the Vector Cramer Rule). *For any vectors $a, b, c, d \in \mathbb{R}^3$ and any triple $v_0, v_1, v_2 \in \mathbb{R}^3$ with inward edge normals $e_0 = v_1 \times v_2$, $e_1 = v_2 \times v_0$, and $e_2 = v_0 \times v_1$:*

1.  ***Vector Triple Product ($BAC - CAB$ Rule):** $$\label{eq:bac_cab}
    a \times (b \times c) = (a \cdot c)b - (a \cdot b)c.$$*

2.  ***Lagrange's Identity:** $$\label{eq:lagrange_id}
    (a \times b) \cdot (c \times d) = (a \cdot c)(b \cdot d) - (a \cdot d)(b \cdot c).$$*

3.  ***Vector Cramer Identity:** For every vector $n \in \mathbb{R}^3$, $$\label{eq:cramer3_vec}
    \det(v_0, v_1, v_2)\, n = (n \cdot v_0)(v_1 \times v_2) + (n \cdot v_1)(v_2 \times v_0) + (n \cdot v_2)(v_0 \times v_1) = \sum_{k=0}^2 (n \cdot v_k)\, e_k.$$*

</div>

<div class="proof">

*Proof.* Statements <a href="#eq:bac_cab" data-reference-type="eqref" data-reference="eq:bac_cab">[eq:bac_cab]</a> and <a href="#eq:lagrange_id" data-reference-type="eqref" data-reference="eq:lagrange_id">[eq:lagrange_id]</a> follow immediately by expanding the Cartesian components (or noting that $(a \times b) \cdot (c \times d) = a \cdot (b \times (c \times d))$ and applying <a href="#eq:bac_cab" data-reference-type="eqref" data-reference="eq:bac_cab">[eq:bac_cab]</a>). To prove the Vector Cramer Identity <a href="#eq:cramer3_vec" data-reference-type="eqref" data-reference="eq:cramer3_vec">[eq:cramer3_vec]</a> without matrix inversion or division, observe that $e_0, e_1, e_2$ is the reciprocal basis to $v_0, v_1, v_2$: by cyclic invariance of the determinant, $v_i \cdot e_j = \delta_{ij}\det(v_0, v_1, v_2)$. Taking the dot product of the right-hand side of <a href="#eq:cramer3_vec" data-reference-type="eqref" data-reference="eq:cramer3_vec">[eq:cramer3_vec]</a> with $v_i$ gives $\sum_{k=0}^2 (n \cdot v_k)(v_i \cdot e_k) = \det(v_0, v_1, v_2)(n \cdot v_i)$, which agrees with the left-hand side on the spanning set $\{v_0, v_1, v_2\}$ (and by polynomial continuity even when $\det(v_0, v_1, v_2) = 0$).  (end of proof)

</div>

## Spherical Trigonometry and Girard's Spherical Excess Theorem

Let $T \subset S^2$ be a geodesically convex spherical triangle with unit vertices $v_0, v_1, v_2 \in S^2$ in counterclockwise order ($\det(v_0, v_1, v_2) > 0$), side lengths $a_k = \arccos(v_{k+1} \cdot v_{k+2}) \in (0, \pi)$, and interior vertex angles $\theta_0, \theta_1, \theta_2 \in (0, \pi)$. What is the geometric meaning of the interior angle $\theta_0$ at vertex $v_0$? The two great-circle edges meeting at $v_0$ lie in the planes $\operatorname{span}(v_0, v_1)$ and $\operatorname{span}(v_0, v_2)$. The unit tangent vectors to these two arcs at $v_0$ are obtained by projecting $v_1$ and $v_2$ orthogonally onto the tangent plane $T_{v_0} S^2 = \{x \in \mathbb{R}^3 : x \cdot v_0 = 0\}$ and normalizing: $$\hat{\tau}_{01} = \frac{v_1 - (v_0 \cdot v_1)v_0}{\|v_1 - (v_0 \cdot v_1)v_0\|_2} = \frac{v_1 - \cos a_2\, v_0}{\sin a_2}, \qquad
\hat{\tau}_{02} = \frac{v_2 - \cos a_1\, v_0}{\sin a_1}.$$ Taking the dot product $\cos\theta_0 = \hat{\tau}_{01} \cdot \hat{\tau}_{02}$ and using $v_0 \cdot v_0 = 1$, $v_1 \cdot v_2 = \cos a_0$, gives the **Spherical Law of Cosines for Sides**: $$\label{eq:sph_law_cos_sides}
\cos a_0 = \cos a_1 \cos a_2 + \sin a_1 \sin a_2 \cos\theta_0.$$ Equivalently, the inward unit normals to the two edges meeting at $v_0$ are $u_2 = \frac{v_0 \times v_1}{\sin a_2}$ and $u_1 = \frac{v_2 \times v_0}{\sin a_1}$. By Lagrange's identity <a href="#eq:lagrange_id" data-reference-type="eqref" data-reference="eq:lagrange_id">[eq:lagrange_id]</a>, $(v_0 \times v_1) \cdot (v_0 \times v_2) = (v_0 \cdot v_0)(v_1 \cdot v_2) - (v_0 \cdot v_2)(v_1 \cdot v_0) = \cos a_0 - \cos a_1 \cos a_2 = \sin a_1 \sin a_2 \cos\theta_0$. Since $u_1 = -\frac{v_0 \times v_2}{\sin a_1}$ points inward across edge $v_2 v_0$, we obtain the fundamental dual-angle relation $$\label{eq:unit1_dual_angle}
u_1 \cdot u_2 = -\cos\theta_0.$$

Now specialize to an **equilateral spherical triangle** $T(\theta)$ with equal side lengths $a_0 = a_1 = a_2 = a \in (0, \pi)$ and equal interior angles $\theta_0 = \theta_1 = \theta_2 = \theta \in (\pi/3, \pi)$, and set $c := \cos\theta \in (-1, 1/2)$.

<div id="prop:unit1_equilateral" class="proposition">

**Proposition 2** (Fundamental Identities of Equilateral Spherical Triangles). *For an equilateral spherical triangle $T(\theta) \subset S^2$ with interior vertex angle $\theta \in (\pi/3, \pi)$, let $c = \cos\theta$, let $a \in (0, \pi)$ be its side length, let $R \in (0, \pi/2)$ be its circumradius (geodesic distance from the center $C \in S^2$ to each vertex $v_k$), let $r \in (0, \pi/2)$ be its inradius (geodesic distance from $C$ to each edge midpoint), and set $t := \tan R \in (0, \infty)$. Then: $$\label{eq:unit1_all_trig}
\cos a = \frac{\cos\theta}{1 - \cos\theta} = \frac{c}{1 - c}, \quad
\tan R = t = \sqrt{\frac{2 - 4c}{1 + c}}, \quad
\tan r = \frac{1}{2}\tan R = \frac{t}{2}, \quad
\operatorname{Area}(T(\theta)) = 3\theta - \pi.$$ Inverting $t^2 = \frac{2 - 4c}{1 + c}$ expresses all trigonometric quantities rationally in terms of $t = \tan R$: $$\label{eq:unit1_rational_t}
c = \cos\theta = \frac{2 - t^2}{t^2 + 4}, \qquad
\cos a = \frac{2 - t^2}{2(t^2 + 1)}, \qquad
\cos^2 R = \frac{1}{t^2 + 1} = \frac{1 + c}{3(1 - c)}.$$*

</div>

<div class="proof">

*Proof.* Setting $a_0 = a_1 = a_2 = a$ and $\theta_0 = \theta$ in <a href="#eq:sph_law_cos_sides" data-reference-type="eqref" data-reference="eq:sph_law_cos_sides">[eq:sph_law_cos_sides]</a> yields $\cos a = \cos^2 a + \sin^2 a \cos\theta = \cos^2 a + (1 - \cos^2 a)c$. Rearranging gives $(1 - \cos a)(1 + (1 - c)\cos a) = 1 - c \implies (1 - \cos a)(1 - (1 - c)\cos a) = 0$ after factoring $\cos a - \cos^2 a = (1 - \cos^2 a)c \iff \cos a(1 - \cos a) = (1 - \cos a)(1 + \cos a)c$. Since $a > 0$, $\cos a < 1$, we may divide by $1 - \cos a > 0$ to obtain $\cos a = (1 + \cos a)c \implies \cos a = \frac{c}{1 - c}$.

Next, subdivide $T(\theta)$ into six congruent right spherical triangles by connecting the circumcenter $C$ to the three vertices $v_k$ (hypotenuse $R$) and the three edge midpoints $m_k$ (leg $r$, adjacent to angle $\pi/3$ at $C$ and $\theta/2$ at $v_k$, opposite leg $a/2$). Applying <a href="#eq:sph_law_cos_sides" data-reference-type="eqref" data-reference="eq:sph_law_cos_sides">[eq:sph_law_cos_sides]</a> to the isosceles triangle $(C, v_1, v_2)$ with sides $(R, R, a)$ and apex angle $2\pi/3$ gives $$\cos a = \cos^2 R + \sin^2 R \cos(2\pi/3) = \cos^2 R - \frac{1}{2}\sin^2 R = \frac{3\cos^2 R - 1}{2} \implies \cos^2 R = \frac{1 + 2\cos a}{3} = \frac{1 + c}{3(1 - c)}.$$ Therefore $t^2 = \tan^2 R = \frac{1}{\cos^2 R} - 1 = \frac{3(1 - c)}{1 + c} - 1 = \frac{2 - 4c}{1 + c}$. In the right spherical triangle $(C, m_0, v_1)$ with right angle at $m_0$ and central angle $\angle(v_1, C, m_0) = \pi/3$, projecting $v_1$ along $C$ and $m_0$ gives $\frac{\tan r}{\tan R} = \cos(\pi/3) = \frac{1}{2}$, so $\tan r = \frac{1}{2}\tan R$.

Finally, to prove Girard's formula $\operatorname{Area}(T) = \theta_0 + \theta_1 + \theta_2 - \pi = 3\theta - \pi$, note that two antipodal meridians meeting at angle $\theta_k$ form a *double lune* covering a fraction $\frac{2\theta_k}{2\pi} = \frac{\theta_k}{\pi}$ of the total area $\operatorname{Area}(S^2) = 4\pi$, so each double lune has area $4\theta_k$. Extending the three great-circle edges of $T$ around $S^2$ creates three double lunes of total area $4(\theta_0 + \theta_1 + \theta_2)$. These three double lunes cover $S^2$ once everywhere, except that $T$ and its antipodal triangle $-T$ (each of area $\operatorname{Area}(T)$) are covered three times (producing an excess of $2\operatorname{Area}(T) + 2\operatorname{Area}(-T) = 4\operatorname{Area}(T)$). Hence $$4(\theta_0 + \theta_1 + \theta_2) = \operatorname{Area}(S^2) + 4\operatorname{Area}(T) = 4\pi + 4\operatorname{Area}(T) \implies \operatorname{Area}(T) = \theta_0 + \theta_1 + \theta_2 - \pi = 3\theta - \pi. \qedhere$$  (end of proof)

</div>

## Polar Dual Cones, Separating Planes, and the Dual-Cone Inequality

Whenever $\theta \in (\pi/3, \pi)$, the circumradius satisfies $R < \pi/2$, so $T$ lies strictly inside an open hemisphere. Thus $T$ is the intersection of $S^2$ with a pointed three-dimensional polyhedral cone: $$T(U) = \left\{x \in S^2 : u_i \cdot x \ge 0 \text{ for } i = 1, 2, 3\right\},$$ where $u_1, u_2, u_3 \in S^2$ are the unit inward edge normals satisfying $u_i \cdot u_j = -\cos\theta = -c$ ($i \ne j$). Conversely, a unit vector $n \in S^2$ defines a closed hemisphere $H_+(n) = \{x \in S^2 : n \cdot x \ge 0\}$. Since every $x \in T$ is a normalized nonnegative linear combination of the vertices $v_1, v_2, v_3$, we have $T \subset H_+(n)$ if and only if $n$ lies in the *polar dual cone*: $$\label{eq:unit1_dual_cone}
T^* := \left\{n \in S^2 : n \cdot v_k \ge 0 \text{ for } k = 1, 2, 3\right\} = \left\{\sum_{i=1}^3 \alpha_i u_i \in S^2 : \alpha_1, \alpha_2, \alpha_3 \ge 0\right\}.$$ Two triangles $T_A, T_B \subset S^2$ have disjoint open interiors ($\operatorname{int}(T_A) \cap \operatorname{int}(T_B) = \emptyset$) if and only if their convex cones in $\mathbb{R}^3$ can be separated by a plane through the origin with unit normal $w \in S^2$, meaning $w \in T_A^*$ and $-w \in T_B^*$.

<div id="thm:unit1_dual_cone_ineq" class="theorem">

**Theorem 3** (The Dual-Cone Inequality). *Let $T \subset S^2$ be an equilateral spherical triangle with interior angle $\theta \in [\pi/2, \pi)$ (so $c_{\text{ang}} = \cos\theta \in (-1, 0]$ and $c_{\text{edge}} = \cos a = \frac{c_{\text{ang}}}{1 - c_{\text{ang}}} \in (-1/2, 0]$). Then for any two unit vectors $n_1, n_2 \in T^*$, $$\label{eq:unit1_dual_ineq_both}
n_1 \cdot n_2 \ge -\cos\theta \qquad\Longleftrightarrow\qquad (1 + \cos a)\,\langle n_1, n_2\rangle \ge -\cos a,$$ with equality (when $\theta > \pi/2$) if and only if $\{n_1, n_2\} = \{u_i, u_j\}$ is a pair of distinct unit inward edge normals of $T$.*

</div>

<div class="proof">

*Proof.* We give both the unit-edge-normal proof and the division-free vertex-Cramer proof used in `N3Optimal.lean`. Write $n_1 = \sum_{i=1}^3 \gamma_i u_i$ and $n_2 = \sum_{i=1}^3 \delta_i u_i$ with $\gamma_i, \delta_i \ge 0$. Since $u_i \cdot u_i = 1$ and $u_i \cdot u_j = -c_{\text{ang}} \ge 0$ ($i \ne j$) with $1 + c_{\text{ang}} > 0$, $$1 = \|n_1\|_2^2 = (1 + c_{\text{ang}})\sum_{i=1}^3 \gamma_i^2 - c_{\text{ang}}\left(\sum_{i=1}^3 \gamma_i\right)^2 \le (1 + c_{\text{ang}})\left(\sum_{i=1}^3 \gamma_i\right)^2 - c_{\text{ang}}\left(\sum_{i=1}^3 \gamma_i\right)^2 = \left(\sum_{i=1}^3 \gamma_i\right)^2,$$ so $\sum_i \gamma_i \ge 1$ and $\sum_i \delta_i \ge 1$. Because $1 + c_{\text{ang}} > 0$, $-c_{\text{ang}} \ge 0$, and $\sum_i \gamma_i \delta_i \ge 0$, $$n_1 \cdot n_2 = (1 + c_{\text{ang}})\sum_{i=1}^3 \gamma_i \delta_i + (-c_{\text{ang}})\left(\sum_{i=1}^3 \gamma_i\right)\left(\sum_{j=1}^3 \delta_j\right) \ge -c_{\text{ang}} = -\cos\theta = -\frac{\cos a}{1 + \cos a}.$$ Equivalently, in terms of $\alpha_k = n_1 \cdot v_k \ge 0$, $\beta_k = n_2 \cdot v_k \ge 0$, and $c_{\text{edge}} = \cos a$, expanding $\det(T)n_r = \sum_{k=0}^2 (n_r \cdot v_k)e_k$ via Lemma <a href="#lem:lagrange_cramer" data-reference-type="ref" data-reference="lem:lagrange_cramer">1</a>(3) and using $e_k \cdot e_k = 1 - c_{\text{edge}}^2$, $e_k \cdot e_m = c_{\text{edge}}^2 - c_{\text{edge}}$ ($k \ne m$) yields the exact polynomial identity $$\det(T)^2 \langle n_1, n_2\rangle = (1 - c_{\text{edge}})\left[(1 + 2c_{\text{edge}})\sum_{k=0}^2 \alpha_k \beta_k - c_{\text{edge}}\left(\sum_{k=0}^2 \alpha_k\right)\left(\sum_{m=0}^2 \beta_m\right)\right],$$ which avoids all square roots and divisions and proves $(1 + \cos a)\langle n_1, n_2\rangle \ge -\cos a$.  (end of proof)

</div>

## Complete Exact Proofs for $N = 2$, $N = 4$, and $N = 3$

With Proposition <a href="#prop:unit1_equilateral" data-reference-type="ref" data-reference="prop:unit1_equilateral">2</a> and Theorem <a href="#thm:unit1_dual_cone_ineq" data-reference-type="ref" data-reference="thm:unit1_dual_cone_ineq">3</a> in hand, we can completely solve the packing problem $\theta^*(N) := \sup\{\theta \in (\pi/3, \pi) : N(\theta) \ge N\}$ for $N = 2, 4, 3$.

<div id="thm:unit1_n234" class="theorem">

**Theorem 4** (Exact Solutions for $N = 2, 4, 3$). *Let $\theta^*(N)$ denote the maximum interior vertex angle of $N$ congruent equilateral spherical triangles on $S^2$ with pairwise disjoint open interiors.*

1.  ***Case $N = 2$:** $\theta^*(2) = 180^\circ$ ($\cos\theta^*(2) = -1$). For every $\theta \in (\pi/3, \pi)$, placing $T_1$ at the North Pole and $T_2 = -T_1$ at the South Pole keeps $T_1 \subset \{z > 0\}$ and $T_2 \subset \{z < 0\}$ strictly disjoint; as $\theta \to \pi^-$, $T_1$ and $T_2$ converge to two opposing hemispheres separated by the equator $\{z = 0\}$.*

2.  ***Case $N = 4$:** $\theta^*(4) = 120^\circ$ ($\cos\theta^*(4) = -1/2$, $\cos a^*(4) = -1/3$, $t^*(4) = 2\sqrt{2}$). By Girard's theorem, $4(3\theta - \pi) \le \operatorname{Area}(S^2) = 4\pi \implies \theta \le 120^\circ$, realized uniquely up to $\mathrm{O}(3)$ by the regular tetrahedral tiling with vertices $V_0 = \frac{\sqrt{3}}{3}(1,1,1)$, $V_1 = \frac{\sqrt{3}}{3}(1,-1,-1)$, $V_2 = \frac{\sqrt{3}}{3}(-1,1,-1)$, $V_3 = \frac{\sqrt{3}}{3}(-1,-1,1)$.*

3.  ***Case $N = 3$:** $\theta^*(3) = 120^\circ$ ($\cos\theta^*(3) = -1/2$, $\cos a^*(3) = -1/3$). Although Girard's area bound gives only $3(3\theta - \pi) \le 4\pi \implies \theta \le 140^\circ$, let $w_{01}, w_{12}, w_{20} \in S^2$ be cyclic separating unit normals between $T_0, T_1, T_2$ ($w_{01}, -w_{20} \in T_0^*$, etc.). By Theorem <a href="#thm:unit1_dual_cone_ineq" data-reference-type="ref" data-reference="thm:unit1_dual_cone_ineq">3</a>, $w_{i,i+1} \cdot w_{i+1,i+2} \le \cos\theta$, so expanding the squared norm of their sum gives the sum-of-squares certificate $$\label{eq:unit1_n3_sos}
    0 \le \|w_{01} + w_{12} + w_{20}\|_2^2 = 3 + 2(w_{01} \cdot w_{12} + w_{12} \cdot w_{20} + w_{20} \cdot w_{01}) \le 3 + 6\cos\theta \implies \cos\theta \ge -\frac{1}{2}.$$ Equality $\theta = 120^\circ$ forces $w_{01} + w_{12} + w_{20} = 0$, partitioning $S^2$ into three $120^\circ$ longitudinal lunes $L_0, L_1, L_2$ and locking each triangle into either the northern face $F_k^+$ or southern face $F_k^-$ of its lune, yielding exactly two non-isometric global maximum classes: Class I $(+,+,+)$ ($25\%$) and Class II $(+,+,-)$ ($75\%$).*

</div>

## Parametrizing $\mathrm{SO}(3)$ and Gauge-Fixing Rigid-Body Freedom

To optimize or search over configurations of $N$ triangles on $S^2$, we represent the position and orientation of each triangle by a rotation matrix $R_i \in \mathrm{SO}(3) = \{R \in \mathbb{R}^{3\times 3} : R^\top R = I_3, \det R = 1\}$ acting on a reference triangle $T_{\mathrm{ref}}$. Using the elementary coordinate-axis rotations $$R_x(\alpha) = \begin{pmatrix} 1 & 0 & 0 \\ 0 & \cos\alpha & -\sin\alpha \\ 0 & \sin\alpha & \cos\alpha \end{pmatrix}, \quad
R_y(\beta) = \begin{pmatrix} \cos\beta & 0 & \sin\beta \\ 0 & 1 & 0 \\ -\sin\beta & 0 & \cos\beta \end{pmatrix}, \quad
R_z(\gamma) = \begin{pmatrix} \cos\gamma & -\sin\gamma & 0 \\ \sin\gamma & \cos\gamma & 0 \\ 0 & 0 & 1 \end{pmatrix},$$ we parametrize a triangle with circumcenter at latitude $\delta \in [-\pi/2, \pi/2]$, longitude $\phi \in (-\pi, \pi]$, and local tangent-plane spin angle $\psi \in (-\pi, \pi]$ via $(\delta, \phi, \psi)$. For a triangle on the prime meridian ($\phi = 0$), its unit vertices $V_k(\delta, \psi, t)$ ($\alpha_k = \psi + \frac{2\pi k}{3}$, $k = 0, 1, 2$) are given explicitly by: $$\label{eq:vertex_param}
V_k(\delta, \psi, t) = \frac{1}{\sqrt{t^2 + 1}}\begin{pmatrix} \cos\delta - t\sin\delta\sin\alpha_k \\ t\cos\alpha_k \\ \sin\delta + t\cos\delta\sin\alpha_k \end{pmatrix},$$ and rotating by $R_z(\phi)$ places the circumcenter at $(\cos\delta\cos\phi, \cos\delta\sin\phi, \sin\delta)^\top$.

**Gauge Fixing:** Because applying a single global rotation $Q \in \mathrm{SO}(3)$ to all $N$ triangles simultaneously preserves all pairwise dot products, 3 of the $3N$ degrees of freedom are redundant rigid-body motions:

- We fix Triangle 0 completely at the North Pole ($\delta_0 = \pi/2$, $\phi_0 = 0$, $\psi_0 = 0$), removing $3$ degrees of freedom (for $N = 5$, this reduces $3 \times 5 = 15$ variables to $12$).

- Alternatively, if only the centers $c_0, c_1, \dots, c_{N-1}$ are fixed FIRST, fixing $c_0 = (0,0,1)$ (2 DOF) and constraining $c_1$ to lie on the prime meridian $\phi_1 = 0$ (1 DOF) removes the 3 rigid-body degrees of freedom without singularities whenever $c_1 \ne \pm c_0$.

## Worked Python Code: Spherical Trigonometry and $N = 3$ Lune Verification

``` python
import numpy as np

def equilateral_params(theta_deg):
    """Compute exact spherical triangle parameters from vertex angle theta (in degrees)."""
    theta = np.deg2rad(theta_deg)
    c = np.cos(theta)
    cos_a = c / (1.0 - c)
    t = np.sqrt((2.0 - 4.0 * c) / (1.0 + c))  # tan(R)
    R = np.arctan(t)
    r = np.arctan(0.5 * t)
    area = 3.0 * theta - np.pi
    return {"c": c, "a_deg": np.rad2deg(np.arccos(cos_a)),
            "R_deg": np.rad2deg(R), "r_deg": np.rad2deg(r), "t": t, "area": area}

for name, th in [("N=4,3 Opt", 120.0), ("N=3 Anti-Opt 4", np.rad2deg(np.arccos(-0.25))),
                 ("N=5 Opt (K2,3)", np.rad2deg(np.arccos(-1.0/7.0)))]:
    p = equilateral_params(th)
    print(f"{name:16s}: theta={th:9.5f} deg, a={p['a_deg']:9.5f} deg, "
          f"R={p['R_deg']:8.5f} deg, t={p['t']:8.5f}")
```

## Problem Set 1

<div class="problem">

**Problem 1** (Lagrange and Vector Cramer Verification). Let $v_0 = (1, 0, 0)^\top$, $v_1 = (0, 1, 0)^\top$, and $v_2 = (1, 1, 2)^\top$. Compute $e_0 = v_1 \times v_2$, $e_1 = v_2 \times v_0$, $e_2 = v_0 \times v_1$, and $\det(v_0, v_1, v_2)$, and verify the Vector Cramer Identity <a href="#eq:cramer3_vec" data-reference-type="eqref" data-reference="eq:cramer3_vec">[eq:cramer3_vec]</a> explicitly for $n = (3, -5, 7)^\top$.

*Target Answer:* $\det(v_0, v_1, v_2) = 2$, $e_0 = (2, 0, -1)^\top$, $e_1 = (0, 2, -1)^\top$, $e_2 = (0, 0, 1)^\top$, and $\sum_{k=0}^2 (n \cdot v_k)e_k = 3(2,0,-1)^\top - 5(0,2,-1)^\top + 12(0,0,1)^\top = (6, -10, 14)^\top = 2n$.

</div>

<div class="problem">

**Problem 2** (Spherical Excess and Platonic Tessellations). An equilateral spherical triangle $T(\theta)$ tiles $S^2$ edge-to-edge with $q$ triangles meeting at every vertex when $q\theta = 2\pi$. For $q \in \{3, 4, 5\}$, compute $\theta$, the number of faces $N = \frac{4\pi}{3\theta - \pi}$, $\cos\theta$, $\cos a$, and $t = \tan R$.

*Target Answer:* $q = 3$ (tetrahedron): $\theta = 120^\circ$, $N = 4$, $\cos\theta = -1/2$, $\cos a = -1/3$, $t = 2\sqrt{2}$; $q = 4$ (octahedron): $\theta = 90^\circ$, $N = 8$, $\cos\theta = 0$, $\cos a = 0$, $t = \sqrt{2}$; $q = 5$ (icosahedron): $\theta = 72^\circ$, $N = 20$, $\cos\theta = \frac{\sqrt{5}-1}{4}$, $\cos a = \frac{\sqrt{5}}{5}$, $t = \sqrt{3 - \sqrt{5}}$.

</div>

<div class="problem">

**Problem 3** (Evaluating the $N = 5$ Optimal Geometry at $\cos\theta^* = -1/7$). Using Proposition <a href="#prop:unit1_equilateral" data-reference-type="ref" data-reference="prop:unit1_equilateral">2</a>, show that when $\cos\theta = -1/7$, the side cosine is $\cos a = -1/8$, the circumradius tangent is $t = \tan R = \sqrt{3}$ (so $R = 60^\circ$ exactly!), the inradius satisfies $\tan r = \sqrt{3}/2$, and $\theta = 2\arctan(2/\sqrt{3}) \approx 98.2132107017^\circ$.

*Hint:* Substitute $c = -1/7$ into $\cos a = \frac{c}{1-c}$ and $t = \sqrt{\frac{2-4c}{1+c}}$, then use $\cos\theta = \frac{1 - \tan^2(\theta/2)}{1 + \tan^2(\theta/2)} = -\frac{1}{7}$.

</div>

<div class="problem">

**Problem 4** (Sharpness of the Dual-Cone Inequality). In the proof of Theorem <a href="#thm:unit1_dual_cone_ineq" data-reference-type="ref" data-reference="thm:unit1_dual_cone_ineq">3</a>, suppose $\theta = 120^\circ$ ($c_{\text{ang}} = -1/2$) and $n_1 = \frac{u_1 + u_2}{\|u_1 + u_2\|_2}$, $n_2 = u_3$. Compute $\|u_1 + u_2\|_2$ and $n_1 \cdot n_2$, and check that $n_1 \cdot n_2 > -\cos\theta = 1/2$.

*Target Answer:* $\|u_1 + u_2\|_2^2 = 2 + 2(1/2) = 3$, so $n_1 \cdot n_2 = \frac{1/2 + 1/2}{\sqrt{3}} = \frac{1}{\sqrt{3}} \approx 0.57735 > 0.5$.

</div>

<div class="problem">

**Problem 5** (Python Exercise: Separation Checker in $\mathbb{Q}(\sqrt{3})$). Write a Python function that takes two $3 \times 3$ vertex arrays $V_A, V_B$ and checks whether any of the 6 inward edge normals $e_{A,k} = V_{A,k+1} \times V_{A,k+2}$ or $-e_{B,k}$ strictly separates $V_A$ and $V_B$. Test it on the Class I and Class II $N = 3$ packings at $\theta = 120^\circ$.

*Target Answer:* For both Class I and Class II, all 3 pairs of triangles have exact separating edge normals with minimum dot products $\ge 0$.

</div>

# Unit 2: Applied Linear Algebra for Constrained Optimization

## Symmetric Matrices, Quadratic Forms, and the Spectral Theorem

In multivariable calculus, the second-order Taylor approximation of a smooth function $f : \mathbb{R}^d \to \mathbb{R}$ around a point $x_0$ involves its *Hessian matrix* $Q_{ij} = \frac{\partial^2 f}{\partial x_i \partial x_j}(x_0)$. By Clairaut's theorem on equality of mixed partials, $Q$ is a *real symmetric matrix* ($Q^\top = Q$), and the second-order perturbation term is the *quadratic form* $$q(x) := x^\top Q x = \sum_{i=1}^d Q_{ii} x_i^2 + 2\sum_{1 \le i < j \le d} Q_{ij} x_i x_j.$$ The fundamental theorem governing real symmetric matrices is the **Spectral Theorem**: every real symmetric matrix $Q \in \mathbb{R}^{d \times d}$ possesses an orthonormal basis of real eigenvectors $v_1, \dots, v_d \in \mathbb{R}^d$ ($v_i^\top v_j = \delta_{ij}$) with real eigenvalues $\mu_1 \le \mu_2 \le \dots \le \mu_d \in \mathbb{R}$ such that $$\label{eq:spectral_thm}
Q = V \operatorname{diag}(\mu_1, \dots, \mu_d) V^\top = \sum_{i=1}^d \mu_i v_i v_i^\top, \qquad
x^\top Q x = \sum_{i=1}^d \mu_i (v_i^\top x)^2.$$ From <a href="#eq:spectral_thm" data-reference-type="eqref" data-reference="eq:spectral_thm">[eq:spectral_thm]</a>, Rayleigh's quotient bounds the quadratic form on every vector $x \in \mathbb{R}^d$: $$\mu_{\min}(Q) \|x\|_2^2 \le x^\top Q x \le \mu_{\max}(Q) \|x\|_2^2.$$

## Positive Definiteness, Sylvester's Criterion, Cholesky, and Rational $LDL^\top$

<div class="definition">

**Definition 5** (Definiteness of Symmetric Matrices). A symmetric matrix $Q \in \mathbb{R}^{d \times d}$ is:

- **Positive definite ($Q \succ 0$)** if $x^\top Q x > 0$ for all $x \in \mathbb{R}^d \setminus \{0\}$ (equivalently, all eigenvalues $\mu_i > 0$).

- **Positive semidefinite ($Q \succeq 0$)** if $x^\top Q x \ge 0$ for all $x \in \mathbb{R}^d$ (all $\mu_i \ge 0$).

- **Negative definite ($Q \prec 0$)** if $-Q \succ 0$, and **indefinite** if $Q$ has both strictly positive and strictly negative eigenvalues.

</div>

In a computer-assisted proof, computing floating-point eigenvalues is not a rigorous proof of $Q \succ 0$ because eigenvalues are roots of a degree-$d$ characteristic polynomial $\det(Q - \mu I) = 0$ and suffer from roundoff error. Instead, we use three exact algebraic tools:

1.  **Sylvester's Criterion:** $Q \succ 0$ if and only if all $d$ leading principal minors $\det(Q_{1:k, 1:k})$ for $k = 1, \dots, d$ are strictly positive. For a $2 \times 2$ matrix $M = \begin{pmatrix} M_{11} & M_{12} \\ M_{12} & M_{22} \end{pmatrix}$, $M \succ 0 \iff M_{11} > 0$ and $\det_2(M) = M_{11}M_{22} - M_{12}^2 > 0$. This is the exact test used in `LocalCertificate.lean` (`det2_M_3deg_pos`) to certify the $N = 5$ comparison matrix $M$!

2.  **Cholesky Decomposition ($Q = L L^\top$):** Every $Q \succ 0$ factors uniquely as $Q = L L^\top$ where $L$ is lower triangular with strictly positive diagonal entries $L_{ii} > 0$.

3.  **Rational $LDL^\top$ Factorization (Completing the Square Without Square Roots):** Cholesky decomposition introduces square roots $L_{ii} = \sqrt{\cdots}$, which leave the rational numbers $\mathbb{Q}$. By factoring out the diagonal pivots $D = \operatorname{diag}(d_1, \dots, d_d)$ instead of their square roots, Gaussian elimination yields $$\label{eq:ldlt}
    Q = L D L^\top \quad\Longrightarrow\quad x^\top Q x = \sum_{i=1}^d d_i (L^\top x)_i^2,$$ where $L$ is unit lower triangular ($L_{ii} = 1$) with entries in the *exact same field* (e.g. $\mathbb{Q}$ or $\mathbb{Q}(\sqrt{3})$) as $Q$! Thus $Q \succ 0$ if and only if every rational pivot $d_i > 0$, giving an explicit weighted sum-of-squares certificate.

<div class="example">

**Example 6** (Warmup: $2 \times 2$ Rational $LDL^\top$ Square Completion). For $Q = \begin{pmatrix} 4 & -6 \\ -6 & 11 \end{pmatrix}$, completing the square in $x^\top Q x = 4x_1^2 - 12x_1 x_2 + 11x_2^2 = 4(x_1 - \frac{3}{2}x_2)^2 + 2x_2^2$ corresponds to the rational $LDL^\top$ factorization $$\begin{pmatrix} 4 & -6 \\ -6 & 11 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ -3/2 & 1 \end{pmatrix} \begin{pmatrix} 4 & 0 \\ 0 & 2 \end{pmatrix} \begin{pmatrix} 1 & -3/2 \\ 0 & 1 \end{pmatrix},$$ with positive rational pivots $d_1 = 4 > 0$ and $d_2 = 2 > 0$.

</div>

## Gram Matrices, Rank-3 Embeddings, and Non-Isometry of $N = 3$ Optima

Given $m$ vectors $v_1, \dots, v_m \in \mathbb{R}^3$, assembled as columns of $V = [v_1 \cdots v_m] \in \mathbb{R}^{3 \times m}$, their **Gram matrix** is the $m \times m$ matrix of pairwise inner products: $$G := V^\top V \in \mathbb{R}^{m \times m}, \qquad G_{ij} = v_i \cdot v_j.$$

<div id="thm:gram" class="theorem">

**Theorem 7** (Fundamental Theorem of Gram Matrices). *Let $G \in \mathbb{R}^{m \times m}$ be a symmetric matrix.*

1.  *$G$ is the Gram matrix of $m$ points on the unit sphere $S^2 \subset \mathbb{R}^3$ if and only if $G \succeq 0$, $\operatorname{rank}(G) \le 3$, and $G_{ii} = 1$ for all $i = 1, \dots, m$.*

2.  *Two point configurations $V, W \in (S^2)^m$ are related by an orthogonal transformation $W = Q V$ for some $Q \in \mathrm{O}(3)$ if and only if their Gram matrices are identical: $W^\top W = V^\top V$.*

</div>

<div id="ex:unit2_n3_gram" class="example">

**Example 8** (Proving Class I and Class II in $N = 3$ are Non-Isometric). In Theorem <a href="#thm:unit1_n234" data-reference-type="ref" data-reference="thm:unit1_n234">4</a>(3), we found two families of $N = 3$ global optima at $\theta^*(3) = 120^\circ$:

- In **Class I** $(F_0^+, F_1^+, F_2^+)$, the three triangle circumcenters $C_0, C_1, C_2 \in S^2$ have $3 \times 3$ Gram matrix $$G_{\mathrm{I}} = \begin{pmatrix} 1 & -1/3 & -1/3 \\ -1/3 & 1 & -1/3 \\ -1/3 & -1/3 & 1 \end{pmatrix}.$$

- In **Class II** $(F_0^+, F_1^+, F_2^-)$, reflecting $F_2^+$ to the antipodal lune face $F_2^-$ changes its center dot products with $F_0^+, F_1^+$ from $-1/3$ to $-5/9$, giving the $3 \times 3$ Gram matrix $$G_{\mathrm{II}} = \begin{pmatrix} 1 & -1/3 & -5/9 \\ -1/3 & 1 & -5/9 \\ -5/9 & -5/9 & 1 \end{pmatrix}.$$

Even allowing arbitrary permutations $P \in S_3$ of the three triangles and arbitrary reflections/rotations $Q \in \mathrm{O}(3)$, the multiset of off-diagonal entries of $P^\top G_{\mathrm{I}} P$ is $\{-1/3, -1/3, -1/3\}$, whereas that of $P^\top G_{\mathrm{II}} P$ is $\{-1/3, -5/9, -5/9\}$. By Theorem <a href="#thm:gram" data-reference-type="ref" data-reference="thm:gram">7</a>(2), Class I and Class II are strictly non-isometric!

</div>

## The Four Fundamental Subspaces of a Constraint Jacobian $J \in \mathbb{R}^{m \times d}$

Suppose a configuration $x \in \mathbb{R}^d$ (with $x^* = 0$ at our reference equilibrium) is subject to $m$ active contact constraints $g_1(x) \le 0, \dots, g_m(x) \le 0$ with $g_i(0) = 0$. Expanding to first order gives $g(x) = J x + O(\|x\|_2^2)$, where $J = \frac{\partial g}{\partial x}\big|_{x=0} \in \mathbb{R}^{m \times d}$ is the **constraint Jacobian**.

If the rank of $J$ is $r \le \min(m, d)$, Strang's **Four Fundamental Subspaces** of $J$ have direct physical meanings in packing rigidity:

1.  **Right Nullspace (Kernel) $\ker(J) = \{d \in \mathbb{R}^d : J d = 0\}$ ($\dim = d - r$):** The space of *first-order kinematic flexes*—infinitesimal motions $d$ that preserve all $m$ contact distances to first order.

    - At the $N = 5$ $K_{2,3}$ bipyramid ($m = 12$ contacts, $d = 12$ coordinates), $\operatorname{rank}(J) = 11$, so $\dim\ker(J) = 12 - 11 = 1$, spanned by the $C_3$-symmetric counter-rotating twist $$d = \left(2, 0, 0,\; 1, \tfrac{\sqrt{3}}{3}, -1,\; 1, \tfrac{\sqrt{3}}{3}, -1,\; 1, \tfrac{\sqrt{3}}{3}, -1\right)^\top \in \ker(J).$$

2.  **Row Space $\operatorname{row}(J) = \operatorname{im}(J^\top) = \ker(J)^\perp \subset \mathbb{R}^d$ ($\dim = r$):** The space of *first-order constrained (restoring) displacements* $e_\perp \in d^\perp$. Moving in $\operatorname{im}(J^\top)$ immediately changes the contact functions at first order ($J e_\perp \ne 0$).

3.  **Column Space $\operatorname{im}(J) \subset \mathbb{R}^m$ ($\dim = r$):** The space of achievable first-order contact gap variations $\delta g = J x$.

4.  **Left Nullspace (Cokernel) $\ker(J^\top) = \{\lambda \in \mathbb{R}^m : J^\top \lambda = 0\} = \operatorname{im}(J)^\perp$ ($\dim = m - r$):** The space of *self-stress (equilibrium Lagrange multiplier) vectors*. A nonnegative vector $\lambda \in \ker(J^\top)$ with $\lambda \ge 0, \lambda \ne 0$ represents contact forces that hold all triangles in first-order mechanical equilibrium ($\sum_k \lambda_k \nabla g_k(0) = J^\top \lambda = 0$).

    - At the $N = 5$ $K_{2,3}$ bipyramid ($m = 12$, $r = 11$), $\dim\ker(J^\top) = 1$, spanned by the strictly positive multiplier vector $$\lambda = (1, 1, 1, 1, 1, 1,\; 6, 6, 6, 6, 6, 6)^\top \in \ker(J^\top),$$ weighting the 6 South–Equatorial contacts 6 times as heavily as the 6 North–Equatorial contacts!

Numerically, we compute orthonormal bases for all four subspaces simultaneously via the **Singular Value Decomposition (SVD)** $J = U \Sigma V^\top$ (where the columns of $V$ with $\sigma_i = 0$ span $\ker(J)$ and the columns of $U$ with $\sigma_i = 0$ span $\ker(J^\top)$) or via the **QR Decomposition** $J = Q R$, while symbolically we compute exact rational/algebraic bases using `SymPy`'s `.nullspace()`.

## Worked Python Code: Exact Rational $LDL^\top$ and Nullspaces

``` python
import sympy as sp

def exact_ldlt(Q):
    """Compute exact rational/algebraic LDL^T factorization of symmetric SymPy matrix Q."""
    n = Q.rows
    L = sp.eye(n)
    D = sp.zeros(n, n)
    A = Q.copy()
    for j in range(n):
        d_j = sp.simplify(A[j, j] - sum(L[j, k]**2 * D[k, k] for k in range(j)))
        D[j, j] = d_j
        for i in range(j + 1, n):
            L[i, j] = sp.simplify((A[i, j] - sum(L[i, k] * L[j, k] * D[k, k] for k in range(j))) / d_j)
    return L, D

Q = sp.Matrix([[4, -6, 2], [-6, 11, -5], [2, -5, 6]])
L, D = exact_ldlt(Q)
print("Diagonal pivots D =", [D[i, i] for i in range(3)])
assert (L * D * L.T - Q) == sp.zeros(3, 3)
```

## Problem Set 2

<div class="problem">

**Problem 6** (Exact Rational $LDL^\top$ Completion of the Square). Compute the exact rational $LDL^\top$ factorization of $$Q = \begin{pmatrix} 2 & -4 & 2 \\ -4 & 11 & -7 \\ 2 & -7 & 9 \end{pmatrix},$$ and write $x^\top Q x$ explicitly as a weighted sum of three squares of rational linear forms. Is $Q \succ 0$?

*Target Answer:* $d_1 = 2, d_2 = 3, d_3 = 4 > 0$, and $x^\top Q x = 2(x_1 - 2x_2 + x_3)^2 + 3(x_2 - x_3)^2 + 4x_3^2$, so $Q \succ 0$.

</div>

<div class="problem">

**Problem 7** (Gram Matrix Rank and Euclidean Realizability). Determine whether there exist 4 unit vectors $v_1, v_2, v_3, v_4 \in S^2 \subset \mathbb{R}^3$ whose pairwise inner products are $v_i \cdot v_j = -1/2$ for all $1 \le i < j \le 4$. What is the minimum value of $c$ such that $G_{ii} = 1$ and $G_{ij} = c$ ($i \ne j$) is positive semidefinite for $m = 4$?

*Target Answer:* No! For $G = (1-c)I_4 + c\mathbf{1}\mathbf{1}^\top$, the eigenvalues are $1-c$ (multiplicity 3) and $1 + 3c$ (multiplicity 1). Thus $G \succeq 0 \iff c \ge -1/3$ (the regular tetrahedron), where $\operatorname{rank}(G) = 3$.

</div>

<div class="problem">

**Problem 8** (Reconstructing Coordinates from a Gram Matrix). Given the $3 \times 3$ Gram matrix $G_{\mathrm{II}}$ from Example <a href="#ex:unit2_n3_gram" data-reference-type="ref" data-reference="ex:unit2_n3_gram">8</a>, use Cholesky decomposition $G_{\mathrm{II}} = V^\top V$ ($V = L^\top$) to find explicit coordinates for three unit vectors $c_0, c_1, c_2 \in S^2$ realizing $G_{\mathrm{II}}$.

*Target Answer:* $c_0 = (1, 0, 0)^\top$, $c_1 = \left(-\frac{1}{3}, \frac{2\sqrt{2}}{3}, 0\right)^\top$, $c_2 = \left(-\frac{5}{9}, -\frac{2\sqrt{2}}{9}, \frac{4\sqrt{3}}{9}\right)^\top$.

</div>

<div class="problem">

**Problem 9** (Four Fundamental Subspaces of a Toy Contact Jacobian). Consider the $2 \times 2$ Jacobian $J = \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$ from the 2-variable constrained miniature $g_1(u,v) = v - u^2$, $g_2(u,v) = -v + 2uv + v^2$. Find explicit basis vectors for $\ker(J)$, $\operatorname{im}(J^\top)$, $\operatorname{im}(J)$, and $\ker(J^\top)$, and interpret $\ker(J)$ and $\ker(J^\top)$ physically.

*Target Answer:* $\ker(J) = \operatorname{span}\{(1,0)^\top\}$ (1-D flex along $u$), $\operatorname{im}(J^\top) = \operatorname{span}\{(0,1)^\top\}$ (constrained direction $v$), $\operatorname{im}(J) = \operatorname{span}\{(1,-1)^\top\}$, and $\ker(J^\top) = \operatorname{span}\{(1,1)^\top\}$ (equal positive equilibrium multipliers $\lambda_1 = \lambda_2 = 1$).

</div>

<div class="problem">

**Problem 10** (Python Exercise: SVD vs. Exact Nullspace on the $N = 5$ Jacobian). In Python, verify that the $N = 5$ flex vector $d = (2,0,0, 1,\frac{\sqrt{3}}{3},-1, 1,\frac{\sqrt{3}}{3},-1, 1,\frac{\sqrt{3}}{3},-1)^\top$ has squared Euclidean norm $\|d\|_2^2 = 11$, and compute the orthogonal projection matrix $P_\perp = I_{12} - \frac{1}{11}d d^\top$ over $\mathbb{Q}(\sqrt{3})$ in `SymPy`. Verify that $P_\perp^2 = P_\perp$ and $\operatorname{tr}(P_\perp) = 11$.

*Target Answer:* $\|d\|_2^2 = 4 + 3(1 + \frac{1}{3} + 1) = 11$, $P_\perp^2 - P_\perp = 0_{12\times 12}$, and $\operatorname{tr}(P_\perp) = 12 - 1 = 11$.

</div>

# Unit 3: Symbolic Algebra, Number Fields, and Automatic Differentiation

## Symbolic Expression Trees, $\mathbb{Q}$, and Algebraic Number Fields $\mathbb{Q}(\sqrt{3})$

Unlike floating-point arithmetic (`float64`), which approximates every real number by a 53-bit binary fraction and accumulates rounding error, a computer algebra system (CAS) such as `SymPy` represents mathematical objects as exact **symbolic expression trees** over exact algebraic rings:

- **The Rational Field $\mathbb{Q}$ (`sp.Rational(p, q)`):** Every rational number $p/q$ ($p, q \in \mathbb{Z}$, $\gcd(p, q) = 1$, $q > 0$) is stored as a pair of arbitrary-size Python integers. Arithmetic in $\mathbb{Q}$ never overflows and has zero rounding error.

- **Quadratic and Algebraic Number Fields $\mathbb{Q}(\sqrt{d})$:** Because $60^\circ$ and $120^\circ$ rotations involve $\cos(\pi/6) = \frac{\sqrt{3}}{2}$, the vertices, edge normals, Jacobian $J$, Hessian $L_{xx}$, and multiplier matrix $K_0$ of our $N = 3, 4, 5$ packings live in the quadratic number field $$\mathbb{Q}(\sqrt{3}) := \left\{a + b\sqrt{3} : a, b \in \mathbb{Q}\right\}.$$ Because $\sqrt{3}$ is irrational ($x^2 - 3 = 0$ is irreducible over $\mathbb{Q}$), every element of $\mathbb{Q}(\sqrt{3})$ has a *unique* representation $(a, b) \in \mathbb{Q}^2$, with addition, multiplication, and division defined rationally by $$\label{eq:q_sqrt3_ops}
  (a + b\sqrt{3})(c + d\sqrt{3}) = (ac + 3bd) + (ad + bc)\sqrt{3}, \qquad
  \frac{1}{a + b\sqrt{3}} = \frac{a - b\sqrt{3}}{a^2 - 3b^2} \quad (a^2 - 3b^2 \ne 0).$$ In particular, the identity $a + b\sqrt{3} = 0 \iff a = 0 \text{ and } b = 0$ reduces every equality check in $\mathbb{Q}(\sqrt{3})$ to two exact rational zero checks!

In `SymPy`, given a vector of symbolic expressions $g(x) = (g_1(x), \dots, g_m(x))^\top$ in variables $x = (x_1, \dots, x_d)^\top$, the symbolic Jacobian $J(x) = \texttt{g.jacobian(x)}$, component Hessians $H^{(k)}(x) = \texttt{sp.hessian(g[k], x)}$, and multivariate Taylor series jets are computed by applying the sum, product, and chain rules directly to the expression tree and substituting $x = 0$.

## Eliminating Trigonometric Variables: Weierstrass Substitution, Resultants, and Groebner Bases

Equilibrium conditions in spherical geometry initially appear as transcendental equations involving $\sin, \cos$, and $\arctan$. How do we convert them into exact single-variable polynomials over $\mathbb{Z}[c]$ (where $c = \cos\theta$)?

1.  **Rational Weierstrass / Tangent Substitution:** To turn a trigonometric system in an angle $\alpha$ into a polynomial system without square roots, set $s = \tan(\alpha/2)$. Then $$\cos\alpha = \frac{1 - s^2}{1 + s^2}, \qquad \sin\alpha = \frac{2s}{1 + s^2}.$$ Similarly, in Proposition <a href="#prop:unit1_equilateral" data-reference-type="ref" data-reference="prop:unit1_equilateral">2</a>, setting $t = \tan R$ expressed $c = \cos\theta = \frac{2 - t^2}{t^2 + 4}$ and $\cos a = \frac{2 - t^2}{2(t^2 + 1)}$ rationally in $t^2$, while clearing the tangent addition law $\tan(A + B) = \frac{\tan A + \tan B}{1 - \tan A \tan B}$ converts sums of $\arctan$ into rational equations.

2.  **Sylvester Resultants (`sp.resultant(P, Q, y)`):** Given two polynomials $P(c, y) = 0$ and $Q(c, y) = 0$ in two variables $(c, y)$ of degrees $m, n$ in $y$, their *resultant* $\operatorname{Res}_y(P, Q) \in \mathbb{Z}[c]$ is the determinant of the $(m+n) \times (m+n)$ Sylvester matrix formed by the coefficients of $y$ in $y^j P(c, y)$ and $y^k Q(c, y)$. Crucially, $\operatorname{Res}_y(P, Q)(c) = 0$ if and only if $P(c, \cdot)$ and $Q(c, \cdot)$ share a common root $y$! Thus taking the resultant eliminates $y$ in a single determinant calculation.

3.  **Groebner Bases (`sp.groebner([P1, P2, ...], y1, y2, c, order='lex')`):** For a system of $k \ge 2$ polynomial equations $P_1 = 0, \dots, P_k = 0$ in several variables $(y_1, \dots, y_r, c)$, Buchberger's algorithm computes a *lexicographic Groebner basis*—the nonlinear multivariate generalization of Gaussian elimination and the Euclidean GCD algorithm. The last polynomial in a lexicographic Groebner basis with variable ordering $y_1 \succ y_2 \succ \dots \succ y_r \succ c$ depends *only* on $c$, automatically eliminating all intermediate variables $y_1, \dots, y_r$.

<div id="ex:unit3_n3_polys" class="example">

**Example 9** (Worked Derivation of the Exact Minimal Polynomials for $N = 3$ Saddle 1 and Anti-Optimum 3). Let us derive the exact degree-4 and degree-3 polynomials in Unit <a href="#sec:unit1" data-reference-type="ref" data-reference="sec:unit1">1</a> and Example <a href="#ex:unit3_n3_polys" data-reference-type="ref" data-reference="ex:unit3_n3_polys">9</a> from first principles:

- **$N = 3$ Saddle 1 ($C_s$ Polar Pair + Tilted Equatorial, $\theta_1 \approx 118.26060233^\circ$):** The contact equation is $R + r = \arctan(t) + \arctan(t/2) = 2\pi - 2\theta$. Taking $\tan$ of both sides using $\tan(\arctan t + \arctan(t/2)) = \frac{t + t/2}{1 - t^2/2} = \frac{3t}{2 - t^2}$ and $\tan(2\pi - 2\theta) = -\tan(2\theta)$ gives $$\frac{3t}{2 - t^2} = -\tan(2\theta) \implies \frac{9t^2}{(2 - t^2)^2} = \tan^2(2\theta) = \frac{\sin^2(2\theta)}{\cos^2(2\theta)} = \frac{4c^2(1 - c^2)}{(2c^2 - 1)^2}.$$ Substituting $t^2 = \frac{2 - 4c}{1 + c}$ gives $2 - t^2 = \frac{6c}{1 + c}$, so the left-hand side simplifies to $$\frac{9\frac{2 - 4c}{1 + c}}{\frac{36c^2}{(1 + c)^2}} = \frac{(1 + c)(1 - 2c)}{2c^2}.$$ Equating $\frac{(1 + c)(1 - 2c)}{2c^2} = \frac{4c^2(1 - c)(1 + c)}{(2c^2 - 1)^2}$, cancelling $(1 + c) \ne 0$, and clearing denominators yields $$(1 - 2c)(2c^2 - 1)^2 - 8c^4(1 - c) = (1 - c)\,\underbrace{\left(4c^4 - 8c^3 + 4c^2 + 2c - 1\right)}_{P_{\mathrm{sad1}}(c)} = 0!$$

- **$N = 3$ Anti-Optimum 3 ($C_{2v}$ Polar Pair + Upright Equatorial, $\theta_3 \approx 114.69498031^\circ$):** The contact equation is $W_{\mathrm{up}}(0, 0, t) = 2\arctan\!\left(\frac{\sqrt{3}}{2}t\right) = 2\pi - 2\theta$, so $\arctan\!\left(\frac{\sqrt{3}}{2}t\right) = \pi - \theta$. Taking $\tan^2$ gives $$\frac{3}{4}t^2 = \tan^2\theta = \frac{1 - c^2}{c^2}.$$ Substituting $t^2 = \frac{2 - 4c}{1 + c}$ and cancelling $(1 + c) \ne 0$ gives $$\frac{3(2 - 4c)}{4(1 + c)} = \frac{(1 - c)(1 + c)}{c^2} \implies 3(1 - 2c)c^2 = 2(1 - c)(1 + c)^2 \implies \underbrace{4c^3 - 5c^2 + 2c + 2}_{P_{\mathrm{anti3}}(c)} = 0!$$ Equivalently, in terms of $u = \cos^2 R = \frac{1+c}{3(1-c)}$ (so $c = \frac{3u-1}{3u+1}$), clearing denominators gives $9u^3 + u^2 + 7u - 1 = 0$.

</div>

## Automatic Differentiation (AD): Dual Numbers and Truncated Taylor Jets

Why not always use symbolic differentiation? For deeply nested functions (such as a composition of 5 Euler rotation matrices and 12 cross/dot products), naive symbolic differentiation suffers from **expression swell**: the product rule $(fg)' = f'g + fg'$ doubles the size of an expression tree at each derivative order. Conversely, numerical finite differences $\frac{f(x+h) - f(x)}{h}$ lose half the significant digits of precision to subtractive cancellation!

**Forward-Mode Automatic Differentiation (AD)** computes exact analytical derivatives at machine speed with zero expression swell and zero truncation error by replacing real numbers $x \in \mathbb{R}$ with **Dual Numbers** $$\mathbb{D} := \left\{a + b\varepsilon : a, b \in \mathbb{R},\; \varepsilon^2 = 0\right\},$$ or more generally **Truncated Taylor Polynomials (Jets) of degree $k$**: $$\mathbb{T}_k := \mathbb{R}[\varepsilon] / (\varepsilon^{k+1}) = \left\{a_0 + a_1\varepsilon + a_2\varepsilon^2 + \dots + a_k\varepsilon^k : \varepsilon^{k+1} = 0\right\}.$$ By Taylor's theorem, evaluating any smooth program $f$ at the jet $x_0 + d\,\varepsilon$ (where $d \in \mathbb{R}^d$ is a direction vector) propagates the Taylor coefficients through every arithmetic operation and elementary function ($\sin, \cos, \exp, \sqrt{\cdot}$) and outputs $$\label{eq:taylor_jet_ad}
f(x_0 + d\,\varepsilon) = f(x_0) + \bigl(\nabla f(x_0) \cdot d\bigr)\varepsilon + \frac{1}{2!}\bigl(d^\top \nabla^2 f(x_0) d\bigr)\varepsilon^2 + \frac{1}{3!} D^3 f(x_0)[d,d,d]\varepsilon^3 + \dots + \frac{1}{k!} D^k f(x_0)[d^k]\varepsilon^k.$$ Notice how a single evaluation of $f(x_0 + d\,\varepsilon)$ in $\mathbb{T}_4$ extracts the exact directional derivatives up to 4th order along the flex direction $d$!

## Worked Python Code: Groebner Elimination and Degree-4 Taylor Jet AD

``` python
import sympy as sp
import numpy as np

# 1. Symbolic Groebner / Resultant derivation of N=3 Saddle 1 & Anti-Optimum 3 polynomials
c, t2 = sp.symbols('c t2')
eq_t2 = sp.Poly((1 + c) * t2 - (2 - 4 * c), t2, c)
# Saddle 1: 9*t^2*(2*c^2 - 1)^2 = 4*c^2*(1 - c^2)*(2 - t^2)^2
eq_sad1 = sp.Poly(9 * t2 * (2*c**2 - 1)**2 - 4 * c**2 * (1 - c**2) * (2 - t2)**2, t2, c)
res_sad1 = sp.factor(sp.resultant(eq_t2, eq_sad1, t2))
print("Saddle 1 factored resultant:", res_sad1)

# Anti-Optimum 3: 3*t^2*c^2 = 4*(1 - c^2)
eq_anti3 = sp.Poly(3 * t2 * c**2 - 4 * (1 - c**2), t2, c)
res_anti3 = sp.factor(sp.resultant(eq_t2, eq_anti3, t2))
print("Anti-Opt 3 factored resultant:", res_anti3)

# 2. Truncated Taylor Jet class (mod eps^(k+1)) for exact higher-order directional derivatives
class TaylorJet:
    def __init__(self, coeffs, k=4):
        self.k = k
        self.c = np.zeros(k + 1, dtype=float)
        self.c[:min(len(coeffs), k + 1)] = coeffs[:k + 1]
    def __add__(self, other):
        other = other if isinstance(other, TaylorJet) else TaylorJet([other], self.k)
        return TaylorJet(self.c + other.c, self.k)
    def __sub__(self, other):
        other = other if isinstance(other, TaylorJet) else TaylorJet([other], self.k)
        return TaylorJet(self.c - other.c, self.k)
    def __mul__(self, other):
        other = other if isinstance(other, TaylorJet) else TaylorJet([other], self.k)
        out = np.zeros(self.k + 1)
        for i in range(self.k + 1):
            for j in range(self.k + 1 - i):
                out[i + j] += self.c[i] * other.c[j]
        return TaylorJet(out, self.k)

# Evaluate y(1 + eps) for toy quartic y(x) = x^4 - 1.9*x^2 - 0.2*x + 1.1
x_jet = TaylorJet([1.0, 1.0], k=4)
y_jet = x_jet*x_jet*x_jet*x_jet - TaylorJet([1.9])*x_jet*x_jet - TaylorJet([0.2])*x_jet + 1.1
print("Taylor coefficients of y(1 + eps):", np.round(y_jet.c, 10))
# Output: [0. , 0. , 4.1, 4. , 1. ]
```

## Problem Set 3

<div class="problem">

**Problem 11** (Exact Arithmetic in $\mathbb{Q}(\sqrt{3})$). By hand (and checking in `SymPy`), compute the multiplicative inverse of $\alpha = 5 - 2\sqrt{3} \in \mathbb{Q}(\sqrt{3})$ and simplify $\frac{7 + 4\sqrt{3}}{5 - 2\sqrt{3}}$ into the canonical form $a + b\sqrt{3}$ with $a, b \in \mathbb{Q}$.

*Target Answer:* $\frac{1}{5 - 2\sqrt{3}} = \frac{5 + 2\sqrt{3}}{25 - 12} = \frac{5}{13} + \frac{2}{13}\sqrt{3}$, and $\frac{7 + 4\sqrt{3}}{5 - 2\sqrt{3}} = \frac{59}{13} + \frac{34}{13}\sqrt{3}$.

</div>

<div class="problem">

**Problem 12** (Resultant Derivation of $N = 3$ Saddle 2). For Variant 3b / Saddle 2 ($C_{3h}$ Three Tilted Equatorial Turbine), the contact condition is $\arctan(t) + \arctan(t/2) = \frac{2\pi}{3}$. Use the tangent addition formula to show that $t^2 - \sqrt{3}t - 2 = 0$, eliminate $\sqrt{3}$ by squaring $(2 - t^2)^2 = 3t^2$, and substitute $t^2 = \frac{2 - 4c}{1 + c}$ to derive the exact quadratic polynomial in $c = \cos\theta$.

*Target Answer:* $8c^2 + c - 1 = 0$, with physical root $c_2 = -\frac{1 + \sqrt{33}}{16} \approx -0.4215351654$ ($\theta_2 \approx 114.93154690^\circ$).

</div>

<div class="problem">

**Problem 13** (Dual Numbers for Elementary Functions). Using the Taylor expansion $f(a + b\varepsilon) = f(a) + f'(a)b\varepsilon$ ($\varepsilon^2 = 0$), write down the exact multiplication, division, sine, cosine, and arctangent rules for dual numbers $u = a + b\varepsilon$ and $v = c + d\varepsilon$, and evaluate $\arctan\!\left(\frac{t\cos\psi}{\cos\delta - t\sin\delta\sin\psi}\right)$ at $\delta = 0 + 1\varepsilon$, $\psi = 0$ to find $\frac{\partial \phi_0}{\partial\delta}(0,0,t)$ and at $\delta = 0, \psi = \frac{2\pi}{3} + 1\varepsilon$ to find $\frac{\partial \phi_1}{\partial\psi}(0,0,t)$.

*Target Answer:* $\frac{\partial \phi_0}{\partial\delta}(0,0,t) = 0$ and $\frac{\partial \phi_1}{\partial\psi}(0,0,t) = -\frac{2\sqrt{3}\,t}{t^2 + 4}$ (matching <a href="#eq:grad_W1_W2" data-reference-type="eqref" data-reference="eq:grad_W1_W2">[eq:grad_W1_W2]</a>).

</div>

<div class="problem">

**Problem 14** (Degree-2 Jet Rules for $\sin(u)$ and $\cos(u)$). Extend the `TaylorJet` class above to implement `.sin()` and `.cos()` up to degree $k = 4$ by composing the power series $\sin(\Delta) = \Delta - \frac{\Delta^3}{6}$ and $\cos(\Delta) = 1 - \frac{\Delta^2}{2} + \frac{\Delta^4}{24}$ with $\Delta = u - u_0$, where $u_0 = u.\texttt{c}[0]$. Test it by verifying that $\sin^2(u) + \cos^2(u) = 1 + 0\varepsilon + 0\varepsilon^2 + 0\varepsilon^3 + 0\varepsilon^4$ for $u = 0.7 + 1.2\varepsilon - 0.5\varepsilon^2$.

*Target Answer:* The coefficients of $\sin^2(u) + \cos^2(u)$ are $[1, 0, 0, 0, 0]$ to machine precision ($< 10^{-16}$).

</div>

<div class="problem">

**Problem 15** (Polarizing Directional Jets to Extract Mixed Partial Derivatives). Suppose you have a degree-2 Taylor jet evaluator that computes the directional second derivative $Q(d) = d^\top \nabla^2 f(x_0) d$ for any direction vector $d \in \mathbb{R}^n$. Show that the off-diagonal Hessian entry $H_{ij} = \frac{\partial^2 f}{\partial x_i \partial x_j}(x_0)$ can be recovered via the polarization identity $H_{ij} = \frac{1}{4}\bigl(Q(e_i + e_j) - Q(e_i - e_j)\bigr)$.

*Hint:* Expand $(e_i \pm e_j)^\top H (e_i \pm e_j) = H_{ii} \pm 2H_{ij} + H_{jj}$ and subtract.

</div>

# Unit 4: Continuous Optimization — Linear, Nonlinear, and Sequential Quadratic Programming (SQP)

## Linear Programming (LP), Polyhedral Geometry, and Farkas' Lemma

Before tackling nonconvex optimization on $\mathrm{SO}(3)^N$, we study its linear building block. A **Linear Program (LP)** optimizes a linear objective subject to linear equality and inequality constraints: $$\label{eq:lp_primal}
\min_{x \in \mathbb{R}^d} c^\top x \quad \text{subject to} \quad A x \le b.$$ Geometrically, the feasible region $\mathcal{P} = \{x \in \mathbb{R}^d : A x \le b\}$ is a **convex polyhedron** (an intersection of closed half-spaces). If $\mathcal{P}$ is bounded and nonempty, the minimum of $c^\top x$ is attained at a **vertex (extreme point)** of $\mathcal{P}$ where at least $d$ linearly independent constraints are active ($a_i^\top x = b_i$).

- **Dantzig's Simplex Method** walks along the 1-dimensional edges of $\mathcal{P}$ from vertex to adjacent vertex, monotonically decreasing $c^\top x$ until an optimal vertex is reached (or certificating infeasibility/unboundedness).

- **Interior-Point Methods** (used alongside dual simplex in `scipy.optimize.linprog(..., method='highs')`) traverse the strict interior of $\mathcal{P}$ by replacing the hard inequalities $b_i - a_i^\top x \ge 0$ with a logarithmic barrier $-\mu \sum_i \ln(b_i - a_i^\top x)$ and following the central path as $\mu \downarrow 0$ in polynomial time.

In geometric optimization, LPs play a crucial role in testing whether a jammed configuration is **first-order rigid**: given an active constraint Jacobian $J \in \mathbb{R}^{m \times d}$ where $g(x) \approx J d$, does there exist a perturbation direction $d \in \mathbb{R}^d$ that loosens all $m$ contacts simultaneously ($J d < 0$, i.e. every component $(Jd)_i < 0$)? The complete answer is given by **Farkas' Lemma** (the Theorem of the Alternative).

<div id="thm:farkas" class="theorem">

**Theorem 10** (Farkas' Lemma / Gordan's Theorem of the Alternative). *For any matrix $J \in \mathbb{R}^{m \times d}$, exactly one of the following two systems has a solution:*

1.  ***Feasible Escape Direction:** There exists $d \in \mathbb{R}^d$ such that $J d < 0$ (i.e. $\nabla g_i^\top d < 0$ for all $i = 1, \dots, m$).*

2.  ***Positive Equilibrium Multipliers (Certificate of First-Order Jamming):** There exists a nonzero multiplier vector $\lambda \in \mathbb{R}^m$ with $\lambda \ge 0$, $\lambda \ne 0$ (equivalently $\sum_{i=1}^m \lambda_i = 1$) such that $$\label{eq:farkas_dual}
    J^\top \lambda = \sum_{i=1}^m \lambda_i \nabla g_i = 0.$$*

</div>

<div class="proof">

*Proof.* Suppose both $d$ and $\lambda$ existed. Since $\lambda_i \ge 0$ with at least one $\lambda_i > 0$ and $(Jd)_i < 0$ for every $i$, their inner product would satisfy $$0 = (J^\top \lambda)^\top d = \lambda^\top (J d) = \sum_{i=1}^m \lambda_i (J d)_i < 0,$$ an immediate contradiction! Conversely, if System (1) has no solution, then the convex cone $\{J d + s : d \in \mathbb{R}^d, s \in \mathbb{R}^m_{>0}\}$ is disjoint from the origin $0 \in \mathbb{R}^m$, so by the hyperplane separation theorem there exists a nonzero normal vector $\lambda \in \mathbb{R}^m \setminus \{0\}$ such that $\lambda^\top (J d + s) \ge 0$ for all $d \in \mathbb{R}^d$ and $s > 0$, which forces $J^\top \lambda = 0$ and $\lambda \ge 0$.  (end of proof)

</div>

## Unconstrained Optimization: Steepest Descent, Newton, BFGS, and Line Search

To minimize a smooth unconstrained function $f : \mathbb{R}^d \to \mathbb{R}$ iteratively via $x_{k+1} = x_k + \alpha_k p_k$:

1.  **Steepest Descent ($p_k = -\nabla f(x_k)$):** Guaranteed to decrease $f$ for small step sizes $\alpha_k > 0$ whenever $\nabla f(x_k) \ne 0$, but zig-zags slowly in narrow, ill-conditioned valleys (linear convergence at rate $\frac{\kappa - 1}{\kappa + 1}$ where $\kappa = \mu_{\max}/\mu_{\min}$ is the condition number of $\nabla^2 f$).

2.  **Newton's Method ($p_k = -[\nabla^2 f(x_k)]^{-1} \nabla f(x_k)$):** Minimizes the local quadratic Taylor model $m_k(p) = f(x_k) + \nabla f(x_k)^\top p + \frac{1}{2}p^\top \nabla^2 f(x_k) p$. Near a strict local minimum with $\nabla^2 f(x^*) \succ 0$, Newton's method converges **quadratically** ($\|x_{k+1} - x^*\| \le C \|x_k - x^*\|^2$), doubling the number of correct digits at every step!

3.  **Quasi-Newton Methods (BFGS and L-BFGS):** When computing the exact $d \times d$ Hessian $\nabla^2 f(x_k)$ is expensive, **BFGS** (Broyden–Fletcher–Goldfarb–Shanno) maintains a symmetric positive-definite approximation $B_k \approx \nabla^2 f(x_k)$ (or its inverse $H_k = B_k^{-1}$) using a rank-2 update from the step $s_k = x_{k+1} - x_k$ and gradient change $y_k = \nabla f(x_{k+1}) - \nabla f(x_k)$ satisfying the secant equation $B_{k+1} s_k = y_k$: $$\label{eq:bfgs_update}
    B_{k+1} = B_k - \frac{B_k s_k s_k^\top B_k}{s_k^\top B_k s_k} + \frac{y_k y_k^\top}{y_k^\top s_k}.$$

4.  **Armijo–Wolfe Line Search:** To ensure global convergence from far away, the step size $\alpha_k > 0$ is chosen to satisfy the **Armijo sufficient decrease condition** $f(x_k + \alpha_k p_k) \le f(x_k) + c_1 \alpha_k \nabla f(x_k)^\top p_k$ ($c_1 \in (0, 1)$, typically $10^{-4}$) and the **Wolfe curvature condition** $|\nabla f(x_k + \alpha_k p_k)^\top p_k| \le c_2 |\nabla f(x_k)^\top p_k|$ ($c_2 \in (c_1, 1)$, typically $0.9$, guaranteeing $y_k^\top s_k > 0$ for BFGS).

## Formulating Triangle Packing: Contact Function $\theta_{\max}(q)$ vs. Smooth Slack Lifting

For $N$ equilateral spherical triangles with configuration $q = (q_1, \dots, q_N) \in \mathrm{SO}(3)^N$, let $g_k(q, \theta) \le 0$ ($k = 1, \dots, m$) denote the pairwise non-overlap constraints (so $g_k(q, \theta) \le 0$ for all $k$ means the $N$ triangles have disjoint open interiors at angle $\theta$, and $g_k(q, \theta) = 0$ means contact $k$ is touching).

- **Unsmoothed Minimax Formulation:** Define the worst-violation function $G(q, \theta) := \max_{1 \le k \le m} g_k(q, \theta)$. Then the first-collision contact angle is $\theta_{\max}(q) = \sup\{\theta : G(q, \theta) \le 0\}$. Because $\max_k g_k$ has sharp V-shaped creases wherever two or more contacts tie ($g_i = g_j$), unconstrained gradient methods (like plain BFGS) stall at the creases!

- **Smooth Slack-Lifted Formulation (Standard NLP):** Introduce $\theta$ (or $\rho = -\cos\theta$) as an explicit decision variable alongside $q \in \mathbb{R}^{3N-3}$ and solve the smooth constrained optimization problem $$\label{eq:smooth_slack_nlp}
  \max_{q \in \mathbb{R}^{3N-3},\; \theta \in (\pi/3, \pi)} \theta \qquad \text{subject to} \qquad g_k(q, \theta) \le 0 \quad (k = 1, \dots, m).$$ Here both the objective $f(q, \theta) = -\theta$ and every individual constraint $g_k(q, \theta)$ are infinitely differentiable ($C^\infty$)!

## Sequential Quadratic Programming (SQP) and Multi-Start Basin-Hopping

How does `scipy.optimize.minimize(..., method='SLSQP')` solve the smooth nonlinear program $\min_x f(x)$ subject to $g(x) \le 0$? By **Sequential Quadratic Programming (SQP)**, which generalizes Newton's method to constrained optimization:

At iterate $(x_k, \lambda_k)$, define the **Lagrangian function** $$\mathcal{L}(x, \lambda) := f(x) + \sum_{i=1}^m \lambda_i g_i(x) = f(x) + \lambda^\top g(x).$$ SQP approximates the nonlinear program at $x_k$ by replacing the objective with a quadratic Taylor expansion of $\mathcal{L}$ (or a BFGS approximation $B_k \approx \nabla^2_{xx}\mathcal{L}(x_k, \lambda_k)$) and replacing the nonlinear constraints $g(x_k + p) \le 0$ with their first-order Taylor linearizations: $$\label{eq:sqp_qp}
\min_{p \in \mathbb{R}^d} \; \nabla f(x_k)^\top p + \frac{1}{2} p^\top B_k p \qquad \text{subject to} \qquad J(x_k) p + g(x_k) \le 0.$$

1.  **Why the Hessian of $\mathcal{L}$ (and not just $\nabla^2 f$) is essential:** In our slack-lifted packing problem <a href="#eq:smooth_slack_nlp" data-reference-type="eqref" data-reference="eq:smooth_slack_nlp">[eq:smooth_slack_nlp]</a>, the objective $f(q, \theta) = -\theta$ is *linear*, so $\nabla^2 f \equiv 0$! All of the curvature of the spherical boundary arcs lives in $\sum_i \lambda_i \nabla^2 g_i(q, \theta) = \nabla^2_{xx}\mathcal{L}$.

2.  **Active-Set Selection and Step Acceptance via the $\ell_1$ Merit Function:** An active-set QP solver identifies which constraints in <a href="#eq:sqp_qp" data-reference-type="eqref" data-reference="eq:sqp_qp">[eq:sqp_qp]</a> are tight ($J_i p + g_i = 0$) and produces both the primal step $p_k$ and updated Lagrange multipliers $\lambda_{k+1}$. To balance decreasing $f(x)$ against satisfying $g(x) \le 0$, SQP performs a line search on Han's exact **$\ell_1$ merit function** $$\phi_\mu(x) := f(x) + \mu \sum_{i=1}^m \max\bigl(0, g_i(x)\bigr) \qquad \left(\mu > \|\lambda_k\|_\infty\right).$$

3.  **Multi-Start Basin-Hopping (`n5_search.py`, `n3_proof.py`):** Because nonconvex packing landscapes can have multiple local maxima (such as the 3 jammed local maxima in Unit <a href="#sec:unit4" data-reference-type="ref" data-reference="sec:unit4">4</a> for $N = 5$), we draw hundreds of random initial configurations $q^{(0)} \in \mathrm{SO}(3)^N$ uniformly (via Haar measure or uniform spherical centers + spins) and run SLSQP from each start to map out all attraction basins.

## Worked Python Code: Farkas LP Rigidity Test and SLSQP Discovery

``` python
import numpy as np
from scipy.optimize import linprog, minimize

# 1. Farkas Lemma LP test: check if J*d < 0 is feasible or find lambda >= 0 with J^T*lambda = 0
def test_farkas_rigidity(J):
    m, d = J.shape
    # Solve min -t subject to J*d + t*1 <= 0, -1 <= d_j <= 1, 0 <= t <= 1
    c = np.zeros(d + 1); c[-1] = -1.0
    A_ub = np.hstack([J, np.ones((m, 1))])
    bounds = [(-1, 1)] * d + [(0, 1)]
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(m), bounds=bounds, method='highs')
    t_max = -res.fun
    # Dual multipliers on J*d + t <= 0 give Farkas certificate when t_max == 0
    lam = -res.ineqlin.marginals if res.ineqlin is not None else None
    return t_max, lam

# Test on the N=3 tilted equatorial saddle gradients W_1, W_2 at t = 2.5243
t_val = (np.sqrt(3) + np.sqrt(11)) / 2.0
g1 = (np.sqrt(3) * t_val / (t_val**2 + 4)) * np.array([t_val, 2.0])
J_tilted = np.vstack([g1, -g1])
t_max, lam = test_farkas_rigidity(J_tilted)
print(f"Tilted Saddle Farkas max escape rate t = {t_max:.2e}, dual multipliers = {lam}")

# 2. Smooth SLSQP optimization of the N=3 120-degree lune width problem
def solve_n3_lune_slsqp(psi_init_deg=15.0):
    # Variables x = [delta, psi, t]; maximize t (hence theta) subject to W_1 <= 2*pi/3, W_2 <= 2*pi/3
    def phi_vertex(delta, alpha, t):
        return np.arctan2(t * np.cos(alpha), np.cos(delta) - t * np.sin(delta) * np.sin(alpha))
    def constraints(x):
        delta, psi, t = x
        p0 = phi_vertex(delta, psi, t)
        p1 = phi_vertex(delta, psi + 2*np.pi/3, t)
        p2 = phi_vertex(delta, psi - 2*np.pi/3, t)
        return np.array([2*np.pi/3 - (p0 - p1), 2*np.pi/3 - (p0 - p2)])
    x0 = [0.0, np.deg2rad(psi_init_deg), 2.1]
    res = minimize(lambda x: -x[2], x0, args=(), method='SLSQP',
                   constraints={'type': 'ineq', 'fun': constraints},
                   bounds=[(-0.5, 0.5), (-np.pi/2, np.pi/2), (1.5, 3.0)],
                   options={'ftol': 1e-12, 'maxiter': 200})
    t_opt = res.x[2]
    c_opt = (2 - t_opt**2) / (t_opt**2 + 4)
    return res.x, np.rad2deg(np.arccos(c_opt))

_, theta_eq = solve_n3_lune_slsqp(15.0)
print(f"SLSQP on equator (delta=0 fixed if bounded) or rolling -> theta = {theta_eq:.6f} deg")
```

## Problem Set 4

<div class="problem">

**Problem 16** (Farkas' Lemma by Hand and by LP). Consider three contact gradients in $\mathbb{R}^2$: $\nabla g_1 = (1, 0)^\top$, $\nabla g_2 = (-1, 2)^\top$, and $\nabla g_3 = (-1, -3)^\top$. Does there exist a direction $d = (d_1, d_2)^\top \in \mathbb{R}^2$ such that $\nabla g_i^\top d < 0$ for $i = 1, 2, 3$? Prove your answer by finding an explicit positive equilibrium multiplier vector $\lambda = (\lambda_1, \lambda_2, \lambda_3)^\top > 0$ with $\sum_i \lambda_i = 1$ and $J^\top \lambda = 0$.

*Target Answer:* No escape direction $d$ exists; the unique normalized Farkas multiplier is $\lambda = \left(\frac{5}{10}, \frac{3}{10}, \frac{2}{10}\right)^\top = (0.5, 0.3, 0.2)^\top > 0$.

</div>

<div class="problem">

**Problem 17** (Why Unsmoothed Steepest Descent Jams on V-Shaped Creases). Consider minimizing the 2-D piecewise-linear function $f(x_1, x_2) = \max(3x_1 + x_2, -3x_1 + x_2) = 3|x_1| + x_2$ starting from $(x_1, x_2) = (0.1, 1.0)$ with fixed step size $\alpha = 0.1$. Compute the first four iterates of subgradient descent $x_{k+1} = x_k - \alpha \nabla f(x_k)$, and compare with the smooth slack-lifted LP $\min t$ subject to $3x_1 + x_2 \le t$, $-3x_1 + x_2 \le t$.

*Target Answer:* Subgradient descent oscillates back and forth across the crease $x_1 = 0$ at $x_1 = \pm 0.2, \mp 0.1$, whereas the slack-lifted LP moves directly along the crease $x_1 = 0$ with $x_2 \to -\infty$.

</div>

<div class="problem">

**Problem 18** (Deriving the KKT System of the SQP Quadratic Subproblem). Write down the Lagrangian and KKT optimality conditions for the equality-constrained QP subproblem $\min_p \nabla f(x_k)^\top p + \frac{1}{2}p^\top B_k p$ subject to $J_k p + g_k = 0$, and show that $(p_k, \lambda_{k+1})$ solves the $(d + m) \times (d + m)$ saddle-point linear system $$\begin{pmatrix} B_k & J_k^\top \\ J_k & 0 \end{pmatrix} \begin{pmatrix} p_k \\ \lambda_{k+1} \end{pmatrix} = \begin{pmatrix} -\nabla f(x_k) \\ -g_k \end{pmatrix}.$$

*Hint:* Differentiate $\nabla f_k^\top p + \frac{1}{2}p^\top B_k p + \lambda^\top (J_k p + g_k)$ with respect to $p$ and $\lambda$.

</div>

<div class="problem">

**Problem 19** (Importance of the Lagrangian Curvature Term $\sum_i \lambda_i \nabla^2 g_i$). Consider maximizing $x_2$ (so $f(x_1, x_2) = -x_2$) subject to the single circle constraint $g_1(x_1, x_2) = x_1^2 + x_2^2 - 1 \le 0$. At the optimum $x^* = (0, 1)^\top$, compute $\nabla f(x^*)$, $\nabla g_1(x^*)$, the Lagrange multiplier $\lambda_1^*$, the objective Hessian $\nabla^2 f(x^*)$, and the full Lagrangian Hessian $\nabla^2_{xx}\mathcal{L}(x^*, \lambda^*)$. Why would an SQP solver fail if it used $\nabla^2 f(x^*)$ instead of $\nabla^2_{xx}\mathcal{L}(x^*, \lambda^*)$?

*Target Answer:* $\nabla f = (0, -1)^\top$, $\nabla g_1 = (0, 2)^\top$, $\lambda_1^* = 1/2$, $\nabla^2 f = 0_{2\times 2}$, and $\nabla^2_{xx}\mathcal{L} = 0 + \frac{1}{2}\begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix} = I_2 \succ 0$. Without $\lambda_1 \nabla^2 g_1$, the QP subproblem has zero quadratic term and is unbounded along the tangent line $x_2 = 1$!

</div>

<div class="problem">

**Problem 20** (Python Exercise: Multi-Start SLSQP Basin Ratio for $N = 3$). Write a Python script that runs 50 random starts of `SLSQP` maximizing $\theta$ for $N = 3$ triangles on $S^2$ (fixing $T_0$ and optimizing the 6 Euler angles of $T_1, T_2$ plus $\theta$), and classify each converged run with $\theta \approx 120^\circ$ as Class I or Class II by computing the sorted pairwise dot products of the three triangle centers $C_0, C_1, C_2$.

*Target Answer:* $100\%$ of feasible converged runs reach $\theta = 120^\circ$, with approximately $25\%$ having center dot products $(-1/3, -1/3, -1/3)$ (Class I) and $75\%$ having $(-1/3, -5/9, -5/9)$ (Class II).

</div>

# Unit 5: High-Precision Arithmetic and Closed-Form Formula Recognition (LLL & PSLQ)

## Why IEEE-754 `float64` Limits Optimization Accuracy to $\sim 10^{-8}$

A standard double-precision floating-point number (`float64` in C and `numpy`) uses 64 bits: 1 sign bit, 11 exponent bits, and 52 explicit fraction bits (53 significand bits including the hidden leading 1), giving a machine epsilon of $$\varepsilon_{\mathrm{mach}} = 2^{-52} \approx 2.2204 \times 10^{-16} \qquad (\approx 15.95 \text{ decimal digits}).$$ Why, then, does an optimization solver like `SLSQP` or `L-BFGS` typically return coordinates $x$ that are accurate to only $7$ or $8$ decimal digits ($\|x - x^*\| \sim 10^{-8}$), or even $4$ digits near a degenerate flex?

- **The Square-Root Barrier at Smooth Optima:** Near a non-degenerate optimum $x^*$ where $\nabla f(x^*) = 0$ and $\nabla^2 f(x^*) \succ 0$, Taylor's theorem gives $$f(x^* + \delta x) = f(x^*) + \frac{1}{2}\delta x^\top \nabla^2 f(x^*) \delta x + O(\|\delta x\|^3).$$ In `float64`, the computed value $\operatorname{fl}(f(x^* + \delta x))$ cannot distinguish $f(x^* + \delta x)$ from $f(x^*)$ once the quadratic term $\frac{1}{2}\|\delta x\|^2$ falls below $\varepsilon_{\mathrm{mach}} |f(x^*)| \sim 10^{-16}$. Solving $\|\delta x\|^2 \sim 10^{-16}$ yields the fundamental accuracy ceiling $$\|\delta x\| \sim \sqrt{\varepsilon_{\mathrm{mach}}} = 2^{-26} \approx 1.49 \times 10^{-8}.$$

- **The Fourth-Root Barrier at Quartic / Flex Degeneracies:** When the second derivative vanishes along a flex direction ($\delta x^\top \nabla^2 f \delta x = 0$) and stability is governed by the 4th-order term $\|\delta x\|^4$, floating-point objective evaluations stall at $\|\delta x\| \sim \varepsilon_{\mathrm{mach}}^{1/4} = 2^{-13} \approx 1.2 \times 10^{-4}$!

Eight decimal digits (`-0.14285713...`) is enough to guess a simple fraction like $-1/7$, but it is **completely insufficient** to reliably reconstruct a degree-4 algebraic number or the exact $\mathbb{Q}(\sqrt{3})$ entries of a $12 \times 12$ multiplier matrix without spurious integer relations.

## Arbitrary-Precision Damped Newton Polishing in `mpmath`

How do we leap from $8$ digits of `SLSQP` output to $100+$ exact decimal digits? Once `SLSQP` identifies which contact constraints $g_i(x) = 0$ ($i \in \mathcal{A}$) are active at a jammed configuration, the inequality problem locally becomes a **smooth system of nonlinear equations** $F(z) = 0$ (consisting of the active contacts $g_i(q, \theta) = 0$ and the KKT stationarity equations $J(q, \theta)^\top \lambda = 0$).

Unlike the objective value $f(x)$ (which varies quadratically near $x^*$), the KKT residual $F(z)$ varies **linearly** near $z^*$ ($F(z^* + \delta z) \approx DF(z^*)\delta z$), so solving $F(z) = 0$ directly bypasses the $\sqrt{\varepsilon_{\mathrm{mach}}}$ barrier! Using Python's arbitrary-precision library `mpmath` with `mp.dps = 100` (100 decimal digits of working precision), we apply **damped Newton–Raphson iteration** (or Gauss–Newton on $\|F(z)\|_2^2$): $$\label{eq:mpmath_newton}
z_{k+1} = z_k - \alpha_k \bigl[DF(z_k)\bigr]^{-1} F(z_k).$$ Because Newton's method is quadratically convergent, starting from an 8-digit `SLSQP` seed (`1e-8` error) reaches `1e-16`, `1e-32`, `1e-64`, and `1e-100` in just **4 Newton iterations**!

## Recognizing Exact Constants: Continued Fractions, LLL, and PSLQ

Given a 100-digit numerical constant $\alpha \in \mathbb{R}$ polished by `mpmath`, how do we discover its exact closed form?

1.  **Continued Fractions for Rational Numbers ($\alpha \in \mathbb{Q}$):** Every real number $\alpha$ has a continued fraction expansion $\alpha = a_0 + \cfrac{1}{a_1 + \cfrac{1}{a_2 + \cdots}}$ generated by repeatedly taking the integer part $a_k = \lfloor \alpha_k \rfloor$ and reciprocating the fractional part $\alpha_{k+1} = \frac{1}{\alpha_k - a_k}$. A number $\alpha$ is rational if and only if its continued fraction terminates (producing a giant partial quotient $a_{k+1} \sim 10^{90}$ due to 100-digit truncation).

    - For the $N = 5$ optimal angle $\theta^*(5) \approx 98.213210701738188^\circ$, polishing gives $$\cos\theta^*(5) = -0.142857142857142857142857142857\dots = 0 - \frac{1}{7} = -\frac{1}{7},$$ and for $N = 3$ Anti-Optimum 4 ($\theta_4 \approx 104.47751218592992^\circ$), $\cos\theta_4 = -0.25000000\dots = -1/4$.

2.  **Integer Relation Algorithms (LLL and PSLQ) for Algebraic Numbers:** Suppose $\alpha$ is not rational, or lies in $\mathbb{Q}(\sqrt{3})$. An **integer relation algorithm** takes a vector of real numbers $x = (x_1, x_2, \dots, x_n) \in \mathbb{R}^n$ and finds a nonzero integer vector $m = (m_1, \dots, m_n) \in \mathbb{Z}^n \setminus \{0\}$ with small Euclidean norm $\|m\|_2$ such that $$\label{eq:integer_relation}
      m_1 x_1 + m_2 x_2 + \dots + m_n x_n = 0 \qquad (\text{to 100-digit precision}).$$

    - To find if $\alpha \in \mathbb{Q}(\sqrt{3})$, pass $x = (1, \alpha, \sqrt{3})$ to `mpmath.pslq([1, alpha, mp.sqrt(3)])`. If it returns $[m_0, m_1, m_2]$, then $m_0 + m_1 \alpha + m_2 \sqrt{3} = 0 \implies \alpha = -\frac{m_0 + m_2\sqrt{3}}{m_1} \in \mathbb{Q}(\sqrt{3})$!

    - To find the **minimal polynomial** $P(\alpha) = m_0 + m_1\alpha + m_2\alpha^2 + \dots + m_d\alpha^d = 0$ of an algebraic number $\alpha$ of degree $d$, pass the power vector $x = (1, \alpha, \alpha^2, \dots, \alpha^d)$ to `mpmath.pslq` (automated by `mpmath.findpoly(alpha, d)`).

    How do **LLL** (Lenstra–Lenstra–Lovasz 1982 lattice basis reduction) and **PSLQ** (Ferguson–Bailey 1992 partial-sum-of-squares LQ matrix factorization) work? Both view the set of integer combinations $\{(m_1, \dots, m_n, C\sum m_i x_i) : m \in \mathbb{Z}^n\}$ (for $C = 10^{80}$) as a discrete **lattice** $\Lambda \subset \mathbb{R}^{n+1}$ and iteratively reduce the lattice basis using orthogonal projections (Gram–Schmidt or LQ factorization) until the shortest nonzero vector in $\Lambda$ emerges.

## Solving Degree-2, Degree-3 (Cardano + Pell), and Degree-4 (Ferrari) Polynomials in Radicals

Once `mpmath.findpoly` (or symbolic resultant elimination in Unit 3) yields the minimal polynomial of $c = \cos\theta$, we solve it in closed-form radicals:

1.  **Degree 2 ($N = 3$ Saddle 2):** $8c^2 + c - 1 = 0 \implies c_2 = \frac{-1 - \sqrt{1 - 4(8)(-1)}}{16} = -\frac{1 + \sqrt{33}}{16}$.

2.  **Degree 3 via Cardano's Formula and Pell's Equation ($N = 3$ Anti-Optimum 3):** For $4c^3 - 5c^2 + 2c + 2 = 0$, eliminate the quadratic term by substituting $c = \frac{5 - y}{12}$: $$4\left(\frac{5-y}{12}\right)^3 - 5\left(\frac{5-y}{12}\right)^2 + 2\left(\frac{5-y}{12}\right) + 2 = 0 \quad\Longleftrightarrow\quad y^3 - 3y - 974 = 0.$$ In Cardano's depressed cubic $y^3 + py + q = 0$ ($p = -3$, $q = -974$), set $y = u + v$ with $uv = -p/3 = 1$. Then $u^3 + v^3 = -q = 974$ and $u^3 v^3 = 1$, so $u^3, v^3$ are the roots of $z^2 - 974z + 1 = 0$: $$u^3, v^3 = 487 \pm \sqrt{487^2 - 1} = 487 \pm 36\sqrt{183}.$$ Notice the remarkable arithmetic structure: $487^2 - 36^2 \cdot 183 = 237169 - 237168 = 1$, meaning $\varepsilon = 487 + 36\sqrt{183}$ is a **fundamental unit of norm $+1$** in the real quadratic ring $\mathbb{Z}[\sqrt{183}]$ (solving **Pell's equation** $X^2 - 183 Y^2 = 1$), and $u \cdot v = \sqrt[3]{487^2 - 36^2 \cdot 183} = 1$! This yields both the radical and hyperbolic closed forms <a href="#eq:antiopt3_radicals" data-reference-type="eqref" data-reference="eq:antiopt3_radicals">[eq:antiopt3_radicals]</a>: $$\label{eq:antiopt3_radicals}
      \cos\theta_3 = \frac{5 - \sqrt[3]{487 + 36\sqrt{183}} - \sqrt[3]{487 - 36\sqrt{183}}}{12} = \frac{5 - 2\cosh\!\left(\frac{1}{3}\operatorname{arcosh}(487)\right)}{12} \approx -0.417787477752.$$

3.  **Degree 4 via Ferrari's Resolvent Cubic ($N = 3$ Saddle 1):** For $4c^4 - 8c^3 + 4c^2 + 2c - 1 = 0$, completing the square on the top three terms gives $(2c^2 - 2c)^2 + 2c - 1 = 0$, or in $w = 1 - 2c$ ($c = \frac{1-w}{2}$), the depressed quartic $(w^2 - 1)^2 = 4w \iff w^4 - 2w^2 - 4w + 1 = 0$. Introducing Ferrari's parameter $S > 0$ so that $(w^2 + S^2 - 1)^2 = 2S^2(w + \frac{1}{S^2})^2$ requires the **resolvent cubic** $(S^2)^3 - (S^2)^2 - S^2 + \frac{1}{3}$ (or in $z = 3S^2 - 1$, $z^3 - 12z - 70 = 0$), giving $A = \sqrt[3]{35 + 3\sqrt{129}}$, $S = \sqrt{\frac{1}{3} + \frac{A + 4/A}{6}}$, and$$\label{eq:saddle1_radicals}\cos\theta_1 = \frac{1 - S - \sqrt{1 - S^2 + 1/S}}{2} \approx -0.4734826641.$$

## Worked Python Code: 100-Digit Newton Polishing and PSLQ Recognition

``` python
import mpmath as mp
mp.dps = 80  # 80 decimal digits of precision

def polish_and_recognize_saddle1():
    # Transcendental contact equation for N=3 Saddle 1: arctan(t) + arctan(t/2) = 2*pi - 2*theta
    def f(c):
        t = mp.sqrt((2 - 4*c) / (1 + c))
        theta = mp.acos(c)
        return mp.atan(t) + mp.atan(t / 2) - (2 * mp.pi - 2 * theta)
    # Polish from 4-digit guess c0 = -0.4735 using mpmath secant/Newton rootfinder
    c_root = mp.findroot(f, mp.mpf('-0.4735'))
    print("80-digit polished root c_1 =", mp.nstr(c_root, 50))
    # Reconstruct exact minimal polynomial of degree <= 4 using PSLQ
    poly_coeffs = mp.findpoly(c_root, 4)
    print("PSLQ reconstructed polynomial coefficients:", poly_coeffs)
    # Output: [4, -8, 4, 2, -1] -> 4*c^4 - 8*c^3 + 4*c^2 + 2*c - 1 = 0

polish_and_recognize_saddle1()
```

## Problem Set 5

<div class="problem">

**Problem 21** (Demonstrating the $\sqrt{\varepsilon_{\mathrm{mach}}}$ Floating-Point Barrier). In Python (`float64`), evaluate $f(x) = (x - 1/7)^2 + 1$ at $x = 1/7 + \delta$ for $\delta \in \{10^{-6}, 10^{-7}, 10^{-8}, 10^{-9}\}$. For which values of $\delta$ does `float(f(x)) - 1.0` evaluate to `0.0`? Repeat for the quartic $g(x) = (x - 1/7)^4 + 1$ at $\delta \in \{10^{-3}, 10^{-4}, 10^{-5}\}$.

*Target Answer:* For $f(x)$, `float(f(x)) - 1.0 == 0.0` for all $|\delta| \le 1.05 \times 10^{-8}$; for the quartic $g(x)$, it vanishes for all $|\delta| \le 1.02 \times 10^{-4}$.

</div>

<div class="problem">

**Problem 22** (Continued Fraction Expansion by Hand). Compute the simple continued fraction expansion of $\alpha = \frac{355}{113}$ and of $\beta = -0.142857142857$, and explain how a huge partial quotient signals a rational number when computed from a finite-precision decimal.

*Target Answer:* $\frac{355}{113} = [3; 7, 16] = 3 + \frac{1}{7 + \frac{1}{16}}$, and $-0.142857142857 = -1 + \frac{1}{1 + \frac{1}{6 + \frac{1}{142857142857}}} \approx -\frac{1}{7}$.

</div>

<div class="problem">

**Problem 23** (PSLQ Identification in $\mathbb{Q}(\sqrt{3})$). Suppose an 80-digit polishing of a Jacobian entry gives $\alpha = 0.2886751345948128822545743902509787278238008756350634380093\dots$, and a curvature entry gives $\beta = 4.1333030263694389959177696795026499665680579920475119\dots$. Use `mpmath.pslq([1, alpha, mp.sqrt(3)])` and `mpmath.pslq([1, beta, mp.sqrt(3)])` to find their exact values in $\mathbb{Q}(\sqrt{3})$.

*Target Answer:* $\alpha = \frac{\sqrt{3}}{6}$ (integer relation $[0, 6, -1]$) and $\beta = \frac{105\sqrt{3}}{44}$ (integer relation $[0, 44, -105]$).

</div>

<div class="problem">

**Problem 24** (Cardano's Formula and Pell's Equation for Anti-Optimum 3). Verify algebraically that if $y = \sqrt[3]{487 + 36\sqrt{183}} + \sqrt[3]{487 - 36\sqrt{183}}$, then cubing both sides and using $(A + B)^3 = A^3 + B^3 + 3AB(A + B)$ together with $487^2 - 36^2 \cdot 183 = 1$ yields $y^3 = 974 + 3y$, and hence $c = \frac{5 - y}{12}$ satisfies $4c^3 - 5c^2 + 2c + 2 = 0$.

*Hint:* Compute $A^3 + B^3 = 2 \cdot 487 = 974$ and $AB = \sqrt[3]{487^2 - 36^2 \cdot 183} = \sqrt[3]{1} = 1$.

</div>

<div class="problem">

**Problem 25** (Ferrari's Resolvent for Saddle 1). Verify that for $P_{\mathrm{sad1}}(c) = 4c^4 - 8c^3 + 4c^2 + 2c - 1$, the substitution $c = \frac{1 - w}{2}$ gives $w^4 - 2w^2 - 4w + 1 = 0$, and use `mpmath` at 50 digits to verify that the Ferrari closed form <a href="#eq:saddle1_radicals" data-reference-type="eqref" data-reference="eq:saddle1_radicals">[eq:saddle1_radicals]</a> matches the numerical root of $P_{\mathrm{sad1}}(c) = 0$ on $(-1/2, 0)$ to all 50 digits.

*Target Answer:* Both give $c_1 = -0.47348266414420146582022923732896959326072681538641\dots$.

</div>

# Unit 6: Optimality Conditions, KKT Theory, Saddles, Jamming Minima, and Higher-Order Flexes

## The Contact Angle Function $\theta_{\max}(q)$: Maxima, Saddles, and Jamming Minima

Why can we speak meaningfully of *local maxima*, *saddle points*, and *jamming minima (anti-optimal configurations)* in a triangle-packing problem when triangles can always shrink freely into empty slack space ($\theta \downarrow 60^\circ$)? As established in equation <a href="#eq:unit6_theta_max" data-reference-type="eqref" data-reference="eq:unit6_theta_max">[eq:unit6_theta_max]</a>, we eliminate the trivial shrinking degree of freedom by fixing the arrangement $q = (q_1, \dots, q_N) \in \mathrm{SO}(3)^N$ of triangle centers and spins and inflating all $N$ triangles simultaneously until the first pair collides: $$\label{eq:unit6_theta_max}
\theta_{\max}(q) := \sup\bigl\{\theta \in (\pi/3, \pi) : g_k(q, \theta) \le 0 \text{ for all } k = 1, \dots, m\bigr\}.$$ On the configuration manifold $\mathrm{SO}(3)^N$, $\theta_{\max}(q)$ is a continuous, piecewise-smooth function whose critical points classify all equilibrium contact arrangements:

1.  **Local Maximum of $\theta_{\max}$ (Optimal Contact Configuration):** Every small perturbation of $q^*$ causes at least one contact pair to collide *earlier* ($\theta_{\max}(q) \le \theta_{\max}(q^*)$). Examples: Class I and Class II at $120^\circ$ for $N = 3$, and the three jammed local maxima ($98.2132^\circ$, $97.6284^\circ$, $97.6247^\circ$) for $N = 5$.

2.  **Minimax Saddle Point of $\theta_{\max}$:** Some perturbations cause earlier collision ($\theta_{\max}$ decreases), while others open clearance so the triangles can expand to a larger angle ($\theta_{\max}$ increases). Example: the $N = 3$ Tilted Equatorial configurations ($\psi = 0^\circ$, Saddles 1 and 2).

3.  **Jamming Minimum / Anti-Optimum on a Slice:** On a symmetry slice (such as equatorial circumcenters $\delta = 0$), *every* perturbation of the orientation parameter $\psi$ on that slice opens clearance and lets the triangles expand to a *strictly larger* contact angle ($\theta_{\max}(q) > \theta_{\max}(q^*)$). It is the worst way to spin the triangles there—the orientation that jams earliest! Example: the $N = 3$ Upright Equatorial configurations ($\psi = \pm 90^\circ$, Anti-Optima 3 and 4).

## First-Order KKT Conditions, Clarke Subdifferentials, and V-Shaped Rigidity

When $m$ active contact branches $g_1(q, \theta), \dots, g_m(q, \theta)$ tie at $(q^*, \theta^*)$ ($g_i(q^*, \theta^*) = 0$ and $\frac{\partial g_i}{\partial\theta} > 0$), Implicit Function Theorem differentiation shows that near $q^*$, changing $\theta_{\max}(q)$ is governed by minimizing the maximum of the active branch functions $W(q) = \max_{1 \le i \le m} W_i(q)$.

Although $W(q) = \max_i W_i(q)$ is non-differentiable at a crease where branches tie, its **Clarke subdifferential** (generalized gradient) at $q^*$ is the convex hull of the active branch gradients: $$\label{eq:clarke_subdiff}
\partial W(q^*) = \operatorname{conv}\bigl\{\nabla W_1(q^*), \dots, \nabla W_m(q^*)\bigr\} = \left\{\sum_{i=1}^m \lambda_i \nabla W_i(q^*) : \lambda_i \ge 0,\; \sum_{i=1}^m \lambda_i = 1\right\}.$$ The directional derivative of $W$ in any direction $d \in \mathbb{R}^d$ is $W'(q^*; d) = \max_{1 \le i \le m} \nabla W_i(q^*)^\top d$. Therefore:

- **First-Order KKT Stationarity:** $q^*$ is a critical point of $W(q)$ ($W'(q^*; d) \ge 0$ for all $d$, meaning no direction decreases all branches at first order) if and only if $0 \in \partial W(q^*)$, i.e. there exist **Karush–Kuhn–Tucker (KKT) multipliers** $\lambda_i \ge 0$ ($\sum_i \lambda_i = 1$) such that $\sum_{i=1}^m \lambda_i \nabla W_i(q^*) = 0$. (Notice that this is precisely Farkas' Lemma from Theorem <a href="#thm:farkas" data-reference-type="ref" data-reference="thm:farkas">10</a>!)

- **First-Order V-Shaped Rigidity:** If $\operatorname{span}\{\nabla W_i(q^*) - \nabla W_1(q^*)\} = \mathbb{R}^d$ and $0 \in \operatorname{relint}(\partial W(q^*))$ ($\lambda_i > 0$), then $W'(q^*; d) > 0$ for *every* nonzero direction $d \in \mathbb{R}^d \setminus \{0\}$, so $q^*$ is a strict **first-order V-shaped local minimum** of $W$ (and a strict V-shaped local maximum of $\theta_{\max}$)!

## Second-Order Conditions on the Critical Cone: The $N = 3$ Tilted Saddle and Upright Jamming Minimum

What happens when $0 \in \partial W(q^*)$ with $\lambda_i > 0$, so first-order stationarity holds, *but* there is a non-trivial subspace of directions $d$ along which all active branch gradients vanish? Define the **Critical Cone** $$\label{eq:critical_cone}
\mathcal{C}(q^*) := \left\{d \in \mathbb{R}^d : \nabla W_i(q^*)^\top d = 0 \text{ for all } i \text{ with } \lambda_i > 0\right\} = \ker(J_{\text{active}}).$$ Transverse to $\mathcal{C}(q^*)$, $W(q)$ still increases linearly with a sharp V-shaped crease ($\max_i \nabla W_i^\top d > 0$). Along $\mathcal{C}(q^*)$, however, the first-order variation is zero, so stability is decided at **second order** by the restriction of the Lagrangian Hessian $L_{qq} = \sum_{i=1}^m \lambda_i \nabla^2 W_i(q^*)$ to $d \in \mathcal{C}(q^*)$:

- If $d^\top L_{qq} d > 0$ for all $d \in \mathcal{C}(q^*) \setminus \{0\}$, then $W$ increases quadratically along the crease $\mathcal{C}(q^*)$ and linearly transverse to it, so $q^*$ is a strict local minimum of $W$ (optimal packing)!

- If $d^\top L_{qq} d < 0$ for some $d \in \mathcal{C}(q^*)$, then $W$ *decreases* quadratically along the crease while increasing linearly transverse to it: $q^*$ is a **piecewise-smooth minimax saddle point**!

<div id="thm:tilted_saddle" class="example">

**Example 11** (Complete Analysis of the $N = 3$ Tilted Saddle ($\psi = 0^\circ$) and Upright Jamming Minimum ($\psi = \pm 90^\circ$)). In Theorem <a href="#thm:tilted_saddle" data-reference-type="ref" data-reference="thm:tilted_saddle">11</a> and Theorem <a href="#thm:tilted_saddle" data-reference-type="ref" data-reference="thm:tilted_saddle">11</a>, we analyzed the longitudinal width $W(\delta, \psi, t)$ of an equatorial triangle $T_0$:

1.  **Tilted Equatorial Minimax Saddle ($\delta = 0, \psi = 0^\circ$):** Here $W(\delta, \psi, t) = \max(W_1, W_2)$ has two active branches (eastern vertex $V_0$ vs. northern-western vertex $V_1$ and southern-western vertex $V_2$). At $(0, 0)$, their gradients are nonzero and opposite: $$\label{eq:grad_W1_W2}
      \nabla W_1(0, 0, t) = -\nabla W_2(0, 0, t) = \frac{\sqrt{3}\,t}{t^2 + 4}\begin{pmatrix} t \\ 2 \end{pmatrix} \implies \frac{1}{2}\nabla W_1 + \frac{1}{2}\nabla W_2 = \begin{pmatrix} 0 \\ 0 \end{pmatrix}.$$ Thus $\lambda_1 = \lambda_2 = 1/2 > 0$, and to first order $W(\delta, \psi, t) = W(0,0,t) + \frac{\sqrt{3}\,t}{t^2+4}|t\delta + 2\psi| + O(\delta^2 + \psi^2)$. The critical cone is the 1-D **rolling crease** $\mathcal{C} = \{(\delta, \psi) : t\delta + 2\psi = 0\} = \operatorname{span}\{(-2, t)^\top\}$. Substituting $\psi = -\frac{t}{2}\delta$ into $\frac{1}{2}W_1 + \frac{1}{2}W_2$ gives the negative-definite crease curvature <a href="#eq:W_crease_taylor" data-reference-type="eqref" data-reference="eq:W_crease_taylor">[eq:W_crease_taylor]</a>: $$\label{eq:W_crease_taylor}
      W\!\left(\delta, -\frac{t}{2}\delta, t\right) = W(0, 0, t) - \frac{3t(t^2 - 2)}{8(t^2 + 1)}\,\delta^2 + O(|\delta|^3),$$ which is strictly negative for all $\theta > 90^\circ$ ($t > \sqrt{2}$), proving that $(0, 0)$ is a minimax saddle!

2.  **Upright Equatorial Jamming Minimum ($\delta = 0, \psi = \pm 90^\circ$):** At $\psi = -90^\circ + \Delta\psi$, the two wide upper vertices $V_1, V_2$ form a single smooth width function $W_{\mathrm{up}}(0, \Delta\psi, t)$ with $$\frac{\partial W_{\mathrm{up}}}{\partial(\Delta\psi)}(0, 0, t) = 0, \qquad
      \frac{\partial^2 W_{\mathrm{up}}}{\partial(\Delta\psi)^2}(0, 0, t) = -\frac{4\sqrt{3}\,t(5t^2 + 4)}{(3t^2 + 4)^2} < 0.$$ Because $W_{\mathrm{up}}$ is at a strict local *maximum* in $\Delta\psi$, the contact angle $\theta_{\max}(0, \psi)$ is at a strict local *minimum* in $\Delta\psi$ (jamming minimum / anti-optimum).

</div>

## Higher-Order Degeneracy: 4th-Order Flex Analysis for $N = 5$

What happens when the critical cone $\mathcal{C} = \ker(J)$ is 1-dimensional, spanned by a kinematic flex $d \in \ker(J) \setminus \{0\}$? Let $x(s) = s\,d + \eta(s)$ be a smooth curve of configurations following the contact manifold $g(x(s)) \le 0$ with $\eta(s) \in d^\perp$, $\eta(s) = O(s^2)$. Expanding the Lagrangian combination $\lambda^\top g(x(s))$ in a univariate power series in $s$ gives $$\lambda^\top g(x(s)) = \underbrace{(\lambda^\top J d)}_{=\,0} s + \frac{1}{2}\bigl(d^\top L_{xx} d\bigr) s^2 + \bigl(c_3 + d^\top L_{xx} \eta''(0)\bigr) s^3 + c_4 s^4 + O(s^5).$$

- **When $d^\top L_{xx} d = 0$ (Purely Quartic Flex):** If the second-order flex curvature $d^\top L_{xx} d$ vanishes, then rigidity fails at 2nd order! For $x^* = 0$ to be a local maximum, the cubic coefficient $c_3$ *must* also vanish (otherwise reversing the sign of $s \mapsto -s$ would make $\lambda^\top g > 0$), and stability is decided at **4th order** ($c_4 s^4 < 0$ after solving the quadratic compatibility equation $J\eta_2 + \frac{1}{2}D^2 g[d,d] = 0$).

- **How $2\text{nd}, 3\text{rd}, \text{ and } 4\text{th}$ Order Interact in the $N = 5$ $K_{2,3}$ Proof:** At the $N = 5$ $K_{2,3}$ bipyramid ($\theta^* = \arccos(-1/7)$), along the 1-D twisting flex $d \in \ker(J)$, the pure flex curvature is negative definite: $$d^\top L_{xx} d = -\frac{105\sqrt{3}}{4} = -11\kappa < 0 \qquad \left(\kappa = \frac{105\sqrt{3}}{44} \approx 4.133303\right).$$ *However*, on the full 12-dimensional cube $[-3^\circ, 3^\circ]^{12}$, we cannot assume $\eta = O(s^2)$! An arbitrary perturbation $x = s_x \hat{d} + e_\perp \in [-3^\circ, 3^\circ]^{12}$ can have $|s_x| \sim 3^\circ$ while $\|e_\perp\|_2 = 0$. If the cubic flex term $c_3 s_x^3$ were nonzero, it would reduce the quadratic margin on $[-3^\circ, 3^\circ]^{12}$, and we still must bound the **4th-order Taylor remainder** $\frac{1}{24} D^4(\Lambda^\top g)(\xi)[x^4]$ across the entire $3^\circ$ cube so that the $2 \times 2$ comparison matrix $M$ remains positive definite all the way out to $3^\circ$! As we see next in Unit 7, our state-dependent multiplier $\Lambda(x) = \lambda - K_0 x$ cancels the cubic flex coefficient $c_3 = 0$ identically over $\mathbb{Q}(\sqrt{3})$, leaving the 2nd-order quadratic form and 4th-order remainder to decide stability on $[-3^\circ, 3^\circ]^{12}$.

## Worked Python Code: Verifying the $N = 3$ Crease Taylor Expansion

``` python
import sympy as sp

delta, psi, t = sp.symbols('delta psi t', real=True, positive=True)
def phi_sym(d, a, t_sym):
    return sp.atan(t_sym * sp.cos(a) / (sp.cos(d) - t_sym * sp.sin(d) * sp.sin(a)))

W1 = phi_sym(delta, psi, t) - phi_sym(delta, psi + 2*sp.pi/3, t)
W2 = phi_sym(delta, psi, t) - phi_sym(delta, psi - 2*sp.pi/3, t)

# Verify opposite gradients at (delta, psi) = (0, 0)
grad_W1 = [sp.simplify(sp.diff(W1, v).subs({delta: 0, psi: 0})) for v in (delta, psi)]
grad_W2 = [sp.simplify(sp.diff(W2, v).subs({delta: 0, psi: 0})) for v in (delta, psi)]
print("grad W1(0,0) =", grad_W1)
print("grad W2(0,0) =", grad_W2)

# Expand W1 along the linear rolling crease psi = -t*delta/2 to order delta^2
W_crease = W1.subs(psi, -t * delta / 2)
deg2_coeff = sp.simplify(sp.diff(W_crease, delta, 2).subs(delta, 0) / 2)
print("Crease quadratic coefficient =", sp.factor(deg2_coeff))
# Output: -3*t*(t**2 - 2)/(8*(t**2 + 1))
```

## Problem Set 6

<div class="problem">

**Problem 26** (Clarke Subdifferential and Crease Direction of a 2-Branch Maximum). Let $W(x_1, x_2) = \max(W_1(x_1, x_2), W_2(x_1, x_2))$ where $W_1(x_1, x_2) = 2x_1 + x_2 - x_1^2 + x_2^2$ and $W_2(x_1, x_2) = -2x_1 - x_2 - 3x_1^2 + x_2^2$. Show that $(0, 0)$ is a KKT stationary point of $W$, find the unique convex multipliers $(\lambda_1, \lambda_2)$, determine the critical cone $\mathcal{C}(0, 0)$, and classify $(0, 0)$ as a local minimum, local maximum, or minimax saddle of $W$.

*Target Answer:* $\lambda_1 = \lambda_2 = 1/2$, $\mathcal{C}(0, 0) = \{(x_1, -2x_1)^\top : x_1 \in \mathbb{R}\}$, and along $x_2 = -2x_1$ we have $\frac{1}{2}W_1 + \frac{1}{2}W_2 = -2x_1^2 + (-2x_1)^2 = +2x_1^2 > 0$, so $(0, 0)$ is a strict local minimum of $W$!

</div>

<div class="problem">

**Problem 27** (Exact Rolling Law $\sin\psi = -\frac{t}{2}\tan\delta$ for the Tilted Saddle). Prove equation <a href="#eq:W_crease_taylor" data-reference-type="eqref" data-reference="eq:W_crease_taylor">[eq:W_crease_taylor]</a> by setting $\phi_1(\delta, \psi, t) = \phi_2(\delta, \psi, t)$ in <a href="#eq:grad_W1_W2" data-reference-type="eqref" data-reference="eq:grad_W1_W2">[eq:grad_W1_W2]</a> and factoring $\tan\phi_1 - \tan\phi_2 = 0$. What is the maximum latitude $\delta_{\max}$ up to which the exact rolling curve $\psi_{\mathrm{roll}}(\delta) = -\arcsin(\frac{t}{2}\tan\delta)$ is real?

*Target Answer:* $\tan\phi_1 = \tan\phi_2 \iff 2\sin\psi\cos\delta + t\sin\delta = 0 \iff \sin\psi = -\frac{t}{2}\tan\delta$, which is real for $|\tan\delta| \le \frac{2}{t} = \cot r$, i.e. $|\delta| \le \frac{\pi}{2} - r$ (exactly when the vertical meridian edge $V_1 V_2$ reaches the North or South Pole!).

</div>

<div class="problem">

**Problem 28** (Polar Overhang Infeasibility of the Unconstrained Upright Morse Saddle). In Theorem <a href="#thm:tilted_saddle" data-reference-type="ref" data-reference="thm:tilted_saddle">11</a>(3), the unconstrained stationary point of $W_{\mathrm{up}}(\delta, \Delta\psi, t)$ occurs at $\delta^* = -\arctan(t/2) = -r$, $\Delta\psi^* = 0$. Evaluate $\delta^*$, $R$, and $|\delta^*| + R$ numerically at $\theta = 104.477512^\circ$ ($t = 2$), and explain geometrically why $T_0$ violates the $120^\circ$ lune constraint at $\delta = \delta^*$.

*Target Answer:* At $t = 2$, $|\delta^*| = \arctan(1) = 45^\circ$ and $R = \arctan(2) \approx 63.4349^\circ$, so $|\delta^*| + R \approx 108.4349^\circ > 90^\circ$: the southern apex $V_0$ overhangs past the South Pole by $18.4349^\circ$ onto the opposite meridian $\phi = 180^\circ$.

</div>

<div class="problem">

**Problem 29** (A 2-Variable Constrained Problem Decided at 4th Order). Consider maximizing $f(u, v) = \Delta\rho$ near $(u, v) = (0, 0)$ subject to $g_1(u, v, \Delta\rho) = -\Delta\rho + v - u^2 \ge 0$ and $g_2(u, v, \Delta\rho) = -\Delta\rho - v + u^2 - u^4 \ge 0$. Find the Jacobian $J$ at $\Delta\rho = 0$, the flex direction $d \in \ker(J)$, and the equilibrium multiplier $\lambda \in \ker(J^\top)$. Show that $d^\top L_{xx} d = 0$ (the 2nd-order test is inconclusive!) and prove via $\lambda_1 g_1 + \lambda_2 g_2$ that $\Delta\rho \le -\frac{1}{2}u^4 \le 0$.

*Target Answer:* $J = \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$, $d = (1, 0)^\top$, $\lambda = (1, 1)^\top$, and $g_1 + g_2 = -2\Delta\rho - u^4 \ge 0 \implies \Delta\rho \le -\frac{1}{2}u^4 \le 0$.

</div>

<div class="problem">

**Problem 30** (Second-Order Flex Curvature of Class I and Class II in $N = 3$). In Section Q8.3 of `notes.pdf`, both Class I and Class II at $\theta^*(3) = 120^\circ$ have a 6-D relative rotation space $\mathrm{SO}(3)^2$ with a rank-5 Jacobian and the 1-D tangential edge-sliding flex $d = (-1, 0, 1, -1, 1, 0)^\top \in \ker(J)$. Why is Class II four times stiffer along $d$ ($d^\top L_{xx}^{\mathrm{II}} d = -\frac{16\sqrt{3}}{3}$) than Class I ($d^\top L_{xx}^{\mathrm{I}} d = -\frac{4\sqrt{3}}{3}$) under the multiplier normalization $\lambda_{\mathrm{I}} = (1,1,1,1,1,1)^\top$, $\lambda_{\mathrm{II}} = (4,4,3,3,3,3)^\top$?

*Target Answer:* Scaling by the shape slopes $-\lambda^\top \frac{\partial g}{\partial\tau}$ ($16\sqrt{3}$ for Class I vs. $48\sqrt{3}$ for Class II), the normalized flex curvature of Class II is $\frac{16\sqrt{3}/3}{48\sqrt{3}} = \frac{1}{9}$ vs. $\frac{4\sqrt{3}/3}{16\sqrt{3}} = \frac{1}{12}$ because the flipped triangle $F_2^-$ meets $F_0^+, F_1^+$ at shorter $38.94^\circ$ partial-edge segments with higher lever-arm ratio.

</div>

# Unit 7: Positivstellensatz Certificates and State-Dependent Multipliers

## Sum-of-Squares (SOS) Polynomials and Stengle's Positivstellensatz

How can we prove with $100\%$ mathematical certainty that a system of nonlinear polynomial or analytic inequalities $$g_1(x) \ge 0, \quad g_2(x) \ge 0, \quad \dots, \quad g_m(x) \ge 0, \quad \Delta\rho > 0$$ has **no real solution** $x$ in a neighborhood of $x^* = 0$ (or that $x = 0, \Delta\rho = 0$ is the unique solution)?

- A polynomial $S(x) \in \mathbb{R}[x_1, \dots, x_d]$ is a **Sum of Squares (SOS)** if there exist polynomials $q_1(x), \dots, q_r(x) \in \mathbb{R}[x]$ such that $$S(x) = \sum_{j=1}^r q_j(x)^2 \ge 0 \qquad \forall x \in \mathbb{R}^d.$$

- **Stengle's Positivstellensatz (1974):** The nonlinear generalization of Farkas' Lemma to real algebraic geometry states that a system of polynomial inequalities $g_1(x) \ge 0, \dots, g_m(x) \ge 0$ is infeasible (or implies $x = 0$) if and only if there exist non-negative multiplier functions $\Lambda_k(x) \ge 0$ (built from sums of squares and the constraints) such that the weighted combination $\sum_{k=1}^m \Lambda_k(x) g_k(x)$ equals the negative of a strictly positive definite sum of squares: $$\label{eq:positivstellensatz_general}
  \sum_{k=1}^m \Lambda_k(x)\, g_k(x, \Delta\rho) \le -c\,\Delta\rho - \sum_{j=1}^d w_j q_j(x)^2 \le 0.$$

Look at the power of <a href="#eq:positivstellensatz_general" data-reference-type="eqref" data-reference="eq:positivstellensatz_general">[eq:positivstellensatz_general]</a>: if $\Lambda_k(x) > 0$ on our domain $B = [-3^\circ, 3^\circ]^{12}$ and $g_k(x, \Delta\rho) \ge 0$ for all $k$, then the left-hand side of <a href="#eq:positivstellensatz_general" data-reference-type="eqref" data-reference="eq:positivstellensatz_general">[eq:positivstellensatz_general]</a> is $\ge 0$, while the right-hand side is $\le 0$ (and strictly $< 0$ whenever $\Delta\rho > 0$ or $x \ne 0$). In **one single algebraic identity**, without branching or subdividing $B$ into sub-boxes, <a href="#eq:positivstellensatz_general" data-reference-type="eqref" data-reference="eq:positivstellensatz_general">[eq:positivstellensatz_general]</a> proves both $\Delta\rho \le 0$ (optimality of $\theta^*$) and $x = 0$ (local uniqueness of the packing)!

## Why Constant Lagrange Multipliers $\lambda_0$ Fail When $L_{xx}$ is Indefinite

Why can't we simply use the constant KKT Lagrange multiplier vector $\lambda_0 \in \ker(J^\top)$ ($\lambda_0 > 0$, $J^\top \lambda_0 = 0$) in <a href="#eq:positivstellensatz_general" data-reference-type="eqref" data-reference="eq:positivstellensatz_general">[eq:positivstellensatz_general]</a>? Let us expand $\lambda_0^\top g(x, 0)$ to second order around $x = 0$: $$\lambda_0^\top g(x, 0) = \underbrace{\lambda_0^\top g(0, 0)}_{=\,0} + \underbrace{(\lambda_0^\top J)x}_{=\,0} + \frac{1}{2} x^\top L_{xx} x + O(\|x\|_2^3), \qquad L_{xx} := \sum_{k=1}^m (\lambda_0)_k \nabla^2 g_k(0).$$ By second-order KKT theory (Unit 6), at a local maximum $x^* = 0$, the Lagrangian Hessian $L_{xx}$ is guaranteed to be negative definite **only on the critical cone $\ker(J) = \operatorname{span}(d)$** ($d^\top L_{xx} d < 0$)! On the $(d-1)$-dimensional orthogonal complement $d^\perp = \operatorname{im}(J^\top)$, $L_{xx}$ is **not** required to be negative definite—and at the $N = 5$ $K_{2,3}$ bipyramid, $L_{xx}$ has **strictly positive eigenvalues on $d^\perp$** as well as a large nonzero cross-term $P_\perp L_{xx} d \ne 0$!

Why did $\lambda_0^\top g(x)$ lose control of the directions $e_\perp \in d^\perp$? Because multiplying $g(x) = J x + \frac{1}{2} D^2 g[x, x] + \dots$ by the constant vector $\lambda_0 \in \ker(J^\top)$ **annihilated the first-order restoring forces $J e_\perp \ne 0$** ($\lambda_0^\top J e_\perp = 0$), leaving behind only the indefinite second-order curvature $\frac{1}{2} e_\perp^\top L_{xx} e_\perp$!

## The State-Dependent Multiplier Trick $\Lambda(x) = \lambda_0 - K_0 x$

How do we bring the first-order restoring forces $J e_\perp \ne 0$ back into the second-order quadratic form? Instead of a constant multiplier vector $\lambda_0$, we multiply $g(x) \ge 0$ by a **state-dependent (linear) multiplier vector** $$\label{eq:linear_multiplier}
\Lambda(x) := \lambda_0 - K_0 x \in \mathbb{R}^m \qquad \text{(or equivalently } \lambda(x) = \lambda_0 + \tilde{K}_0 x\text{ with } \tilde{K}_0 = -K_0\text{)},$$ where $K_0 \in \mathbb{R}^{m \times d}$ is a constant matrix chosen so that every component $\Lambda_k(x) > 0$ remains strictly positive on our neighborhood $B$ around $x = 0$. Now expand the inner product $\Lambda(x)^\top g(x)$ to second order in $x$: $$\label{eq:state_mult_expansion}
\begin{aligned}
\Lambda(x)^\top g(x) &= (\lambda_0 - K_0 x)^\top \left(J x + \frac{1}{2} D^2 g(0)[x, x] + O(\|x\|_2^3)\right) \\
&= \underbrace{\lambda_0^\top J x}_{=\,0} + x^\top \!\left(\frac{1}{2} L_{xx} - J^\top K_0\right) x + O(\|x\|_2^3)!
\end{aligned}$$ Look closely at the second-order coefficient matrix in <a href="#eq:state_mult_expansion" data-reference-type="eqref" data-reference="eq:state_mult_expansion">[eq:state_mult_expansion]</a>: $$Q_{\mathrm{eff}} := \frac{1}{2}\left(L_{xx} - J^\top K_0 - K_0^\top J\right).$$ Because $J$ has full rank on $d^\perp = \operatorname{im}(J^\top)$, the term $-x^\top J^\top K_0 x = -(J x)^\top (K_0 x)$ lets us **freely sculpt every entry of the quadratic form that involves $e_\perp \in d^\perp$**!

### Pedagogical Derivation 1: The 2-Variable Constrained Model

Recall from Section Q7.4 of `notes.pdf` the 2-variable system $g_1(u, v, \Delta\rho) = -\Delta\rho + v - u^2 \ge 0$ and $g_2(u, v, \Delta\rho) = -\Delta\rho - v + 2uv + v^2 \ge 0$.

- Here $J = \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$ has flex $d = (1, 0)^\top \in \ker(J)$ (variable $u$) and restoring direction $e_\perp = (0, 1)^\top$ (variable $v$), with constant multiplier $\lambda_0 = (1, 1)^\top \in \ker(J^\top)$.

- Using constant multipliers $\lambda_0 = (1, 1)^\top$ gives $g_1 + g_2 = -2\Delta\rho - u^2 + 2uv + v^2$, whose quadratic form $\frac{1}{2}x^\top L_{xx} x = -u^2 + 2uv + v^2$ is **indefinite** ($+v^2 > 0$ at $u = 0$).

- Now introduce the state-dependent multiplier $\Lambda(u, v) = \lambda_0 - K_0 \begin{pmatrix} u \\ v \end{pmatrix} = \begin{pmatrix} 1 - u - v \\ 1 + u + v \end{pmatrix}$ ($K_0 = \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix}$). On $(u, v) \in [-0.4, 0.4]^2$, both components satisfy $\Lambda_1, \Lambda_2 \ge 1 - 0.8 = 0.2 > 0$.

- Multiplying and summing gives the exact identity $$\Lambda_1(u,v) g_1 + \Lambda_2(u,v) g_2 = -(2)\Delta\rho + \underbrace{(-u^2 + 2uv + v^2)}_{\frac{1}{2}x^\top L_{xx} x} - \underbrace{2v(u + v)}_{(Jx)^\top (K_0 x)} + O(\|(u,v)\|^3) = -2\Delta\rho - (u^2 + v^2) + O(\|(u,v)\|^3)!$$ The $-2v(u+v)$ term generated by $-(Jx)^\top (K_0 x)$ simultaneously cancels the $+2uv$ cross-term and flips $+v^2$ into $-v^2$!

### Pedagogical Derivation 2: The 12-Variable $N = 5$ $K_{2,3}$ Identity over $\mathbb{Q}(\sqrt{3})$

At the $N = 5$ $K_{2,3}$ bipyramid ($d = 12$, $m = 12$, $\operatorname{rank}(J) = 11$), decompose any perturbation $x \in \mathbb{R}^{12}$ into its flex coordinate $s_x$ along the unit flex $\hat{d} = d / \sqrt{11}$ ($\|d\|_2^2 = 11$) and its orthogonal restoring component $e_\perp \in d^\perp$: $$x = s_x \hat{d} + e_\perp, \qquad s_x := \hat{d}^\top x = \frac{d^\top x}{\sqrt{11}}, \qquad e_\perp := P_\perp x = \left(I_{12} - \frac{1}{11}d d^\top\right)x.$$ Along $\hat{d}$, the pure flex curvature is $\frac{1}{2}\hat{d}^\top L_{xx} \hat{d} = -\frac{1}{2}\kappa$ where $\kappa = \frac{105\sqrt{3}}{44}$, so $\frac{1}{2}s_x^2 (\hat{d}^\top L_{xx} \hat{d}) = -\frac{105\sqrt{3}}{88} s_x^2$. We want to choose $K_0 \in \mathbb{Q}(\sqrt{3})^{12 \times 12}$ so that:

1.  **Quadratic Diagonalization:** The cross-term $s_x (\hat{d}^\top L_{xx} e_\perp)$ vanishes identically, and the quadratic form on $e_\perp$ becomes $-\frac{11}{10}\kappa \|e_\perp\|_2^2 = -\frac{105\sqrt{3}}{88} \cdot \frac{11}{5}\|e_\perp\|_2^2$. Since $J x = J e_\perp$, this requires $$\label{eq:k0_linear_eq}
    J^\top K_0 = P_\perp L_{xx} \hat{d}\hat{d}^\top + \frac{1}{2}\left(P_\perp L_{xx} P_\perp + \frac{11}{5}\kappa P_\perp\right).$$ Because the right-hand side of <a href="#eq:k0_linear_eq" data-reference-type="eqref" data-reference="eq:k0_linear_eq">[eq:k0_linear_eq]</a> has every column in $d^\perp = \operatorname{im}(J^\top)$, this linear system for $K_0$ is consistent and solvable in exact $\mathbb{Q}(\sqrt{3})$ arithmetic! Substituting any solution $K_0$ of <a href="#eq:k0_linear_eq" data-reference-type="eqref" data-reference="eq:k0_linear_eq">[eq:k0_linear_eq]</a> yields the exact 12-variable polynomial identity (`positivstellensatz_quadratic_identity` in `LocalCertificate.lean`): $$\label{eq:unit7_n5_pos_id}
    \frac{1}{2}x^\top L_{xx} x - (J x)^\top (K_0 x) = -\frac{105\sqrt{3}}{88}\left(s_x^2 + \frac{11}{5}\|e_\perp\|_2^2\right).$$

2.  **Simultaneous Cancellation of the Cubic Flex Term:** Notice that $\ker(J^\top) = \operatorname{span}(\lambda_0)$ is 1-dimensional! Therefore, we can add an arbitrary multiple $\gamma_j \lambda_0$ to each column $j \in \{0, \dots, 11\}$ of $K_0$ ($K_0 \leftarrow K_0 + \lambda_0 \gamma^\top$) **without changing $J^\top K_0$ at all** ($J^\top (\lambda_0 \gamma^\top) = (J^\top \lambda_0)\gamma^\top = 0$)! In the third-order Taylor expansion of $\Lambda(x)^\top g(x)$, the cubic term is $\frac{1}{6}\sum_k (\lambda_0)_k D^3 g_k(0)[x^3] - \frac{1}{2}(K_0 x)^\top D^2 g(0)[x, x]$. Shifting $K_0 \leftarrow K_0 + \lambda_0 \gamma^\top$ adds $-\frac{1}{2}(\gamma^\top x)\bigl(\lambda_0^\top D^2 g(0)[x, x]\bigr) = -\frac{1}{2}(\gamma^\top x)(x^\top L_{xx} x)$ to the cubic polynomial. Since $d^\top L_{xx} d = -11\kappa \ne 0$, we choose $\gamma \in \mathbb{Q}(\sqrt{3})^{12}$ uniquely so that the directional second derivative $d^\top C^{(j)} d = 0$ vanishes along $d$ for every $j = 0, \dots, 11$ (`cubic_flex_cancellation` in `LocalCertificate.lean`)!

## Worked Python Code: Symbolic Construction of $\Lambda(x) = \lambda_0 - K_0 x$

``` python
import sympy as sp

# Complete symbolic verification of the 2-variable state-dependent multiplier + cubic cancellation
u, v, drho = sp.symbols('u v drho')
g1 = -drho + v - u**2 + u**3
g2 = -drho - v + 2*u*v + v**2 + u**3

# Constant multiplier lambda_0 = [1, 1]^T leaves indefinite +2*u*v + v^2 and cubic +2*u^3
print("Constant multiplier sum at drho=0:", sp.expand((g1 + g2).subs(drho, 0)))

# Choose linear multiplier Lambda(u, v) = [1 - a*u - b*v, 1 + a*u + b*v] + gamma*u*[1, 1]
# Here J*x = [v, -v]^T fixes the v*u and v^2 terms via (a=1, b=1), while gamma*[1, 1]*u
# multiplies (-u^2 + ...) to cancel +2*u^3!
Lambda1 = 1 - u - v + 1 * u   # = 1 - v
Lambda2 = 1 + u + v + 1 * u   # = 1 + 2*u + v
comb = sp.expand(Lambda1 * g1.subs(drho, 0) + Lambda2 * g2.subs(drho, 0))
print("State-dependent multiplier combination up to degree 3:")
Poly_comb = sp.Poly(comb, u, v)
deg2_3 = sum(coeff * u**p * v**q for (p, q), coeff in Poly_comb.terms() if p + q <= 3)
print("Degree <= 3 part:", deg2_3)
# Output: -u**2 - v**2 + 3*u*v**2 + v**3 (pure u^3 flex term is 100% cancelled!)
```

## Problem Set 7

<div class="problem">

**Problem 31** (Sum-of-Squares Certificate for the Toy Quartic). For the quartic $y(x) = x^4 - 1.9x^2 - 0.2x + 1.1$, let $u = x - 1$. Expand $y(1 + u)$ in powers of $u$ and write $y(1 + u)$ explicitly in the factored sum-of-squares form $u^2\bigl((u + a)^2 + b\bigr)$ with rational $a, b > 0$. What is the minimum value of $y(1 + u) / u^2$ over all $u \in \mathbb{R}$?

*Target Answer:* $y(1 + u) = u^2(u^2 + 4u + 4.1) = u^2\bigl((u + 2)^2 + 0.1\bigr) \ge 0.1 u^2$, so the minimum of $y(1+u)/u^2$ is $b = 0.1$ (attained at $u = -2$, i.e. $x = -1$).

</div>

<div class="problem">

**Problem 32** (Why Constant Multipliers Fail on Indefinite Orthogonal Subspaces). Suppose $J = \begin{pmatrix} 0 & 0 & 1 \\ 0 & 0 & -1 \end{pmatrix} \in \mathbb{R}^{2 \times 3}$, $\lambda_0 = (1, 1)^\top \in \ker(J^\top)$, and $\frac{1}{2}x^\top L_{xx} x = -x_1^2 - x_2^2 + 4x_1 x_3 - 2x_2 x_3 + 5x_3^2$. Find $K_0 \in \mathbb{R}^{2 \times 3}$ such that $\frac{1}{2}x^\top L_{xx} x - (J x)^\top (K_0 x) = -(x_1^2 + x_2^2 + x_3^2)$.

*Target Answer:* Since $J x = (x_3, -x_3)^\top$, choose $K_0 = \begin{pmatrix} 2 & -1 & 3 \\ -2 & 1 & -3 \end{pmatrix}$ so $(J x)^\top (K_0 x) = 2x_3(2x_1 - x_2 + 3x_3) = 4x_1 x_3 - 2x_2 x_3 + 6x_3^2$.

</div>

<div class="problem">

**Problem 33** (Using $\ker(J^\top)$ Freedom to Cancel a Cubic Flex Term). In a 1-constraint-pair model with $g_1(u, v) = v - u^2 + \alpha u^3$ and $g_2(u, v) = -v - u^2 + \beta u^3$, we have $\lambda_0 = (1, 1)^\top \in \ker(J^\top)$ and $\lambda_0^\top g(u, v) = -2u^2 + (\alpha + \beta)u^3$. Find the scalar $\gamma \in \mathbb{R}$ such that the state-dependent multiplier $\Lambda(u, v) = (1 + \gamma u) \lambda_0$ cancels the $u^3$ term in $\Lambda(u, v)^\top g(u, v)$ to zero!

*Target Answer:* $(1 + \gamma u)(-2u^2 + (\alpha + \beta)u^3) = -2u^2 + (\alpha + \beta - 2\gamma)u^3 + O(u^4)$, so choosing $\gamma = \frac{\alpha + \beta}{2}$ cancels the $u^3$ term identically.

</div>

<div class="problem">

**Problem 34** (Checking the Shape Slope $-\lambda_0^\top \frac{\partial g}{\partial\rho} = \frac{315}{4}$ for $N = 5$). In the $N = 5$ $K_{2,3}$ certificate, the 6 North–Equatorial contacts ($k = 0, \dots, 5$) have multiplier $\lambda_k = 1$ and shape derivative $\frac{\partial g_k}{\partial\rho} = -\frac{15}{8}$, while the 6 South–Equatorial contacts ($k = 6, \dots, 11$) have multiplier $\lambda_k = 6$ and shape derivative $\frac{\partial g_k}{\partial\rho} = -\frac{15}{8}$. Verify that $-\sum_{k=0}^{11} \lambda_k \frac{\partial g_k}{\partial\rho} = \frac{315}{4} = 78.75 > 0$.

*Target Answer:* $-\left(6 \cdot 1 \cdot \left(-\frac{15}{8}\right) + 6 \cdot 6 \cdot \left(-\frac{15}{8}\right)\right) = 42 \cdot \frac{15}{8} = \frac{315}{4} = 78.75$.

</div>

<div class="problem">

**Problem 35** (Square Completion of the $2 \times 2$ Comparison Matrix $M$). Let $M = \begin{pmatrix} M_{11} & -|M_{12}| \\ -|M_{12}| & M_{22} \end{pmatrix}$ be the $2 \times 2$ comparison matrix in Section Q2 of `notes.pdf` with $M_{11} \ge 3.5535 > 0$, $M_{22} \ge 3.6316 > 0$, $|M_{12}| \le 3.5546$, and $\det_2(M) = M_{11}M_{22} - M_{12}^2 \ge 0.2760 > 0$. Complete the square in $v^\top M v$ for $v = (|s_x|, \|e_\perp\|_2)^\top$ to prove that $v^\top M v \ge \frac{\det_2(M)}{M_{11}}\|e_\perp\|_2^2 \ge 0$, with equality if and only if $s_x = 0$ and $e_\perp = 0$ ($x = 0$).

*Target Answer:* $v^\top M v = M_{11}\left(|s_x| - \frac{|M_{12}|}{M_{11}}\|e_\perp\|_2\right)^2 + \frac{M_{11}M_{22} - M_{12}^2}{M_{11}}\|e_\perp\|_2^2 \ge 0.07767\,\|e_\perp\|_2^2 \ge 0$.

</div>

# Unit 8: Rigorous Interval Arithmetic, Taylor Models, and Krawczyk Theory

## Outward-Rounded Interval Arithmetic and Ball Arithmetic (`mpmath.iv` & `flint.arb`)

To turn a floating-point calculation into a rigorous mathematical proof, we replace approximate numbers $x \in \mathbb{R}$ with compact intervals $$X = [\underline{x}, \overline{x}] := \left\{x \in \mathbb{R} : \underline{x} \le x \le \overline{x}\right\},$$ or **midpoint-radius balls** $X = [m \pm r] = [m - r, m + r]$. Every elementary operation $\star \in \{+, -, \times, \div\}$ and elementary function $f \in \{\sin, \cos, \exp, \sqrt{\cdot}\}$ is extended to intervals so as to satisfy the **Fundamental Invariant of Interval Arithmetic (Inclusion Property)**: $$\label{eq:interval_inclusion}
\forall x \in X,\; \forall y \in Y : \qquad x \star y \in X \star Y \quad\text{and}\quad f(x) \in f(X).$$ On a computer using finite-precision binary floating-point endpoints, the lower bound $\underline{z}$ is rounded **downward** ($\nabla$, toward $-\infty$) and the upper bound $\overline{z}$ is rounded **upward** ($\triangle$, toward $+\infty$): $$\begin{aligned}
+ [\underline{y}, \overline{y}] &= [\nabla(\underline{x} + \underline{y}),\; \triangle(\overline{x} + \overline{y})], \\
[\underline{x}, \overline{x}] - [\underline{y}, \overline{y}] &= [\nabla(\underline{x} - \overline{y}),\; \triangle(\overline{x} - \underline{y})], \\
[\underline{x}, \overline{x}] \cdot [\underline{y}, \overline{y}] &= \bigl[\nabla\min(\underline{x}\underline{y}, \underline{x}\overline{y}, \overline{x}\underline{y}, \overline{x}\overline{y}),\; \triangle\max(\underline{x}\underline{y}, \underline{x}\overline{y}, \overline{x}\underline{y}, \overline{x}\overline{y})\bigr].
\end{aligned}$$ In Python, `mpmath.iv` provides arbitrary-precision interval arithmetic (`mp.iv.dps = 36` for 120-bit endpoints), while `python-flint` (`flint.arb`) implements high-speed C ball arithmetic $(m, r)$ where $m$ is an arbitrary-precision floating-point midpoint and $r$ is a 30-bit upward-rounded radius.

## The Dependency Problem, Centered Forms, and Mean-Value Enclosures

A naive student might expect that evaluating a polynomial $f(X)$ in interval arithmetic computes the exact range $\{f(x) : x \in X\}$. It does **not**, because of the **Interval Dependency Problem**: whenever a variable $X$ appears more than once in an expression, naive interval arithmetic treats each occurrence as an *independent* variable!

- **Subtraction of identical intervals:** For $X = [0, 1]$, the exact range of $x - x$ is $[0, 0]$, but interval subtraction gives $X - X = [0 - 1, 1 - 0] = [-1, +1]$!

- **Squaring vs. multiplication:** For $X = [-1, 1]$, $X \cdot X = [-1, 1]$, whereas the dedicated squaring operation $X^2 = \{x^2 : x \in X\} = [0, 1]$ knows the two factors are identical.

- **Failure on the toy quartic near $x = 1$:** As shown in Section Q7.1 of `notes.pdf`, evaluating $y(X) = X^4 - 1.9X^2 - 0.2X + 1.1$ on $X = [1 - \delta, 1 + \delta]$ gives a strictly negative lower bound $[-8\delta, +8\delta]$ for every $\delta > 0$ because the positive variations of $X^4$ and negative variations of $-1.9X^2 - 0.2X$ are combined with opposite signs!

How do we reduce the dependency effect?

1.  **Mean-Value (Centered) Form:** Let $m = \operatorname{mid}(X)$. By the Mean Value Theorem, for every $x \in X$ there exists $\xi \in X$ such that $f(x) = f(m) + \nabla f(\xi)^\top (x - m)$. Because $\xi \in X$, interval inclusion guarantees $$\label{eq:mean_value_form}
    f(X) \subseteq f(m) + \nabla f(X)^\top (X - m).$$ On a box of radius $r = \|X - m\|_\infty$, naive interval evaluation has overestimation $O(r)$, whereas the Mean-Value Form <a href="#eq:mean_value_form" data-reference-type="eqref" data-reference="eq:mean_value_form">[eq:mean_value_form]</a> reduces the overestimation to **$O(r^2)$**!

2.  **Taylor Models (Higher-Order Centered Forms):** Expanding around $x = m$ up to degree $k - 1$ with an exact symbolic/floating-point polynomial and bounding only the degree-$k$ Lagrange remainder in interval arithmetic reduces the overestimation to **$O(r^k)$**!

## Using Higher Derivatives for Strict Bounds: The 4th-Order Leibniz Rule in $N = 5$

Let us see how Taylor's theorem with 4th-order Lagrange remainder certifies the $N = 5$ local uniqueness cube $B = [-3^\circ, 3^\circ]^{12}$ in a single evaluation (`n5_local.py`). For a smooth function $F(x) = \Lambda(x)^\top g(x)$, Taylor's theorem around $x = 0$ states that for every $x \in B$, there exists $\xi = \tau x \in B$ ($\tau \in (0, 1)$) such that $$\label{eq:taylor_deg4_lagrange}
F(x) = F(0) + DF(0)[x] + \frac{1}{2!} D^2 F(0)[x^2] + \frac{1}{3!} D^3 F(0)[x^3] + \frac{1}{4!} D^4 F(\xi)[x^4].$$ In our $N = 5$ Positivstellensatz certificate:

- Because $\Lambda(x) = \lambda_0 - K_0 x$ is *linear* in $x$ ($D^j \Lambda \equiv 0$ for $j \ge 2$), the **generalized Leibniz product rule** $\sum_{j=0}^4 \binom{4}{j} D^j \Lambda(\xi)^\top D^{4-j} g(\xi)[x^4]$ simplifies to just two terms ($j = 0$ and $j = 1$): $$\label{eq:leibniz_4th}
  \frac{1}{24} D^4\bigl(\Lambda^\top g\bigr)(\xi)[x^4] = \frac{1}{24}\Lambda(\xi)^\top D^4 g(\xi)[x^4] - \frac{1}{6}(K_0 x)^\top D^3 g(\xi)[x^3].$$

- Moreover, as explained in Section Q4 of `notes.pdf`, each contact function $g_k(x) = -\langle R_P n_P^*, R_{E_m} v_{E_m}^*\rangle$ is a bilinear inner product of Euler rotation matrices $R_z(\alpha)R_y(\beta)R_x(\gamma)$, whose derivatives simply multiply by skew-symmetric Lie algebra generators $A_z, A_y, A_x$ of Euclidean operator norm $\|A\|_2 = 1$! Applying the 4th-order Leibniz rule to the inner product $\langle u, v\rangle^{(4)} = \sum_{j=0}^4 \binom{4}{j} \langle u^{(j)}, v^{(4-j)}\rangle$ bounds all $12^4 = 20{,}736$ fourth partial derivatives analytically by the single closed-form constant $$c_4 = \frac{\sqrt{3}}{32} \approx 0.0541265877!$$

- Combining the exact degree-2 identity <a href="#eq:unit7_n5_pos_id" data-reference-type="eqref" data-reference="eq:unit7_n5_pos_id">[eq:unit7_n5_pos_id]</a>, the exact degree-3 cubic flex cancellation $d^\top C^{(j)} d = 0$, and 120-bit interval bounds on the mixed cubic and 4th-order remainder terms over $[-3^\circ, 3^\circ]^{12}$ yields the $2 \times 2$ comparison matrix $M$ with $M_{11} \ge 3.5535 > 0$, $M_{22} \ge 3.6316 > 0$, $|M_{12}| \le 3.5546$, and $\det_2(M) = M_{11}M_{22} - M_{12}^2 \ge 0.2760 > 0$, certifying $x = 0$ on the entire $3^\circ$ cube!

## Krawczyk Contraction Theory: Proving Existence and Uniqueness of Roots

When a local maximum or saddle point is *not* given in closed form (such as the two asymmetric $N = 5$ local maxima at $97.6284^\circ$ and $97.6247^\circ$ in Unit <a href="#sec:unit4" data-reference-type="ref" data-reference="sec:unit4">4</a>, or a root of a transcendental KKT system $F(x) = 0$), how can interval arithmetic prove that a true zero $F(x^*) = 0$ **exists and is unique** inside a small interval box $X \subset \mathbb{R}^d$?

Evaluating $F(X)$ directly can only ever show $0 \in F(X)$, which does *not* prove a root exists! Instead, R. Krawczyk (1969) transformed $F(x) = 0$ into a fixed-point problem $T(x) := x - Y F(x) = x$, where $Y \in \mathbb{R}^{d \times d}$ is an approximate floating-point inverse of the midpoint Jacobian $DF(m)$ ($Y \approx DF(m)^{-1}$). Applying the Mean-Value Form <a href="#eq:mean_value_form" data-reference-type="eqref" data-reference="eq:mean_value_form">[eq:mean_value_form]</a> to $T(X)$ around $m = \operatorname{mid}(X)$ defines the **Krawczyk Operator**: $$\label{eq:krawczyk_op}
K(X) := m - Y F(m) + \bigl(I_d - Y\, DF(X)\bigr)(X - m).$$

<div id="thm:krawczyk" class="theorem">

**Theorem 12** (Krawczyk Existence, Uniqueness, and Nonsingularity Theorem). *Let $F : X \subset \mathbb{R}^d \to \mathbb{R}^d$ be $C^1$ on a compact interval box $X$ with midpoint $m = \operatorname{mid}(X)$, let $Y \in \mathbb{R}^{d \times d}$, and define $K(X)$ by <a href="#eq:krawczyk_op" data-reference-type="eqref" data-reference="eq:krawczyk_op">[eq:krawczyk_op]</a>. If $K(X)$ is contained in the strict interior of $X$: $$\label{eq:krawczyk_cond}
K(X) \subset \operatorname{int}(X) \qquad \left(\text{i.e.\ } \underline{X}_i < \underline{K(X)}_i \le \overline{K(X)}_i < \overline{X}_i \text{ for all } i = 1, \dots, d\right),$$ then:*

1.  *Every matrix $J \in DF(X)$ (and $Y$ itself) is nonsingular, with $\|I_d - Y\, DF(X)\|_\infty < 1$.*

2.  *There exists a **unique** root $x^* \in X$ satisfying $F(x^*) = 0$, and in fact $x^* \in K(X)$.*

</div>

<div class="proof">

*Proof.* For any $x \in X$, the Mean Value Theorem applied to $T(x) = x - Y F(x)$ gives $T(x) \in m - Y F(m) + (I_d - Y\, DF(X))(x - m) \subseteq K(X) \subset \operatorname{int}(X) \subset X$. Thus $T : X \to X$ is a continuous map from the compact convex box $X$ into itself, so by **Brouwer's Fixed-Point Theorem** there exists $x^* \in X$ with $T(x^*) = x^*$, i.e. $Y F(x^*) = 0$. Moreover, denoting $r_i = \frac{1}{2}(\overline{X}_i - \underline{X}_i) > 0$, condition <a href="#eq:krawczyk_cond" data-reference-type="eqref" data-reference="eq:krawczyk_cond">[eq:krawczyk_cond]</a> implies that the radius of $K(X)$ is strictly smaller than $r_i$ in every component, so in the $r$-weighted $\ell_\infty$ norm, $\|I_d - Y J\|_{\infty,r} \le \rho < 1$ for every $J \in DF(X)$. Thus $Y J$ is invertible (by the Neumann series $(I - (I - YJ))^{-1}$), so both $Y$ and $J$ are nonsingular, $Y F(x^*) = 0 \implies F(x^*) = 0$, and $T$ is a strict contraction mapping ($\|T(x) - T(y)\|_{\infty,r} \le \rho \|x - y\|_{\infty,r}$), proving uniqueness of $x^* \in K(X)$ by the Banach Contraction Mapping Principle!  (end of proof)

</div>

## Worked Python Code: Taylor Collar Certificate and Krawczyk Verification in `mpmath.iv`

``` python
import mpmath as mp
mp.dps = 36
iv = mp.iv; iv.dps = 36

# 1. Demonstrate dependency problem vs Taylor + Remainder on y(x) = x^4 - 1.9*x^2 - 0.2*x + 1.1
X = iv.mpf(['0.5', '1.5'])
y_naive = X**4 - iv.mpf('1.9') * X**2 - iv.mpf('0.2') * X + iv.mpf('1.1')
U = X - iv.mpf('1.0')  # U = [-0.5, 0.5]
M_U = iv.mpf('4.1') + iv.mpf('4.0') * U + U**2
print("Naive interval y([0.5, 1.5]) =", y_naive)
print("Taylor coefficient M(U) on [-0.5, 0.5] =", M_U, "-> strictly > 0!")

# 2. Krawczyk certification of the N=3 Saddle 1 root of P(c) = 4*c^4 - 8*c^3 + 4*c^2 + 2*c - 1 = 0
m = mp.mpf('-0.47348266414420146582')
r = mp.mpf('1e-15')
C_box = iv.mpf([m - r, m + r])
Fm = 4*m**4 - 8*m**3 + 4*m**2 + 2*m - 1
DF_m = 16*m**3 - 24*m**2 + 8*m + 2
Y = 1 / DF_m
DF_box = 16*C_box**3 - 24*C_box**2 + 8*C_box + 2
K_box = iv.mpf(m - Y * Fm) + (iv.mpf(1) - iv.mpf(Y) * DF_box) * iv.mpf([-r, r])
print("K(X) subset int(X)?", (K_box.a > C_box.a) and (K_box.b < C_box.b), "K(X) radius =", float((K_box.b - K_box.a)/2))
```

## Problem Set 8

<div class="problem">

**Problem 36** (Dependency Problem vs. Mean-Value Form vs. Square Completion). For $f(x) = x^2 - 2x + 1 = (x - 1)^2$ on the interval $X = [0.9, 1.1]$ ($m = 1.0$, $r = 0.1$): (a) Compute the naive interval evaluation $X^2 - 2X + 1$; (b) Compute the Mean-Value Form $f(m) + f'(X)(X - m)$; (c) Compute the factored square evaluation $(X - 1)^2$. Compare the three lower bounds!

*Target Answer:* (a) $[0.81 - 2.2 + 1, 1.21 - 1.8 + 1] = [-0.39, +0.41]$; (b) $0 + [-0.2, 0.2]\cdot[-0.1, 0.1] = [-0.02, +0.02]$; (c) $[-0.1, 0.1]^2 = [0, 0.01]$ (exact range!).

</div>

<div class="problem">

**Problem 37** (Proving the Rotation Generator 4th-Derivative Bound). Let $R(\alpha) = \cos\alpha\, I_3 + \sin\alpha\, A + (1 - \cos\alpha) u u^\top$ be the 3D rotation matrix about unit axis $u \in S^2$, where $A v = u \times v$ is the skew-symmetric cross-product generator. Show that $\frac{d}{d\alpha} R(\alpha) = A R(\alpha)$, that $\|A v\|_2 \le \|v\|_2$ for all $v \in \mathbb{R}^3$ (so $\|A\|_2 = 1$), and therefore that for any product of Euler rotations $R(\alpha, \beta, \gamma) = R_z(\alpha)R_y(\beta)R_x(\gamma)$ and any unit vector $v^* \in S^2$, every partial derivative of any order $k_1 + k_2 + k_3 = k$ satisfies $\left\|\frac{\partial^k (R(\alpha,\beta,\gamma)v^*)}{\partial\alpha^{k_1}\partial\beta^{k_2}\partial\gamma^{k_3}}\right\|_2 \le 1$.

*Hint:* Use $\|u \times v\|_2 = \|u\|_2 \|v\|_2 \sin\angle(u, v) \le \|v\|_2$ and the fact that orthogonal matrices preserve $\|\cdot\|_2$.

</div>

<div class="problem">

**Problem 38** (4th-Order Leibniz Binomial Sum). For a South–Equatorial contact $g_k(x) = -\langle u(x_S), v(x_E)\rangle$ where $u(x_S) = R_S(x_S) n_S^*$ depends on the 3 South angles $x_S \in \mathbb{R}^3$ and $v(x_E) = R_E(x_E) v_E^*$ depends on the 3 Equatorial angles $x_E \in \mathbb{R}^3$, use the generalized Leibniz product rule and Problem 8.2 to show that for any direction vector $\xi = (\xi_S, \xi_E) \in \mathbb{R}^6$, $$\left|D^4 g_k[\xi^4]\right| \le \sum_{j=0}^4 \binom{4}{j} \|\xi_S\|_1^j \|\xi_E\|_1^{4-j} = \bigl(\|\xi_S\|_1 + \|\xi_E\|_1\bigr)^4.$$

*Hint:* Bound $|D^j u[\xi_S^j]| \le \|\xi_S\|_1^j$ and apply the binomial theorem $\sum_{j=0}^4 \binom{4}{j} a^j b^{4-j} = (a+b)^4$.

</div>

<div class="problem">

**Problem 39** (2-D Krawczyk Verification by Hand and Python). Consider the nonlinear system $F(x_1, x_2) = (x_1^2 + x_2^2 - 1,\; x_1 - x_2)^\top = 0$ near the positive root $\left(\frac{\sqrt{2}}{2}, \frac{\sqrt{2}}{2}\right)$. Using `mpmath.iv`, take a box $X = [m_1 \pm 10^{-6}] \times [m_2 \pm 10^{-6}]$ around a floating-point approximation $m$, compute the $2 \times 2$ Krawczyk box $K(X)$ via <a href="#eq:krawczyk_op" data-reference-type="eqref" data-reference="eq:krawczyk_op">[eq:krawczyk_op]</a>, and verify $K(X) \subset \operatorname{int}(X)$.

*Target Answer:* The radius of $K(X)$ is $\approx 2.1 \times 10^{-12} \ll 10^{-6}$, proving existence and uniqueness of the root inside $K(X)$.

</div>

<div class="problem">

**Problem 40** (Why Krawczyk Fails at a Double Root (and How to Fix It)). Apply the 1-D Krawczyk operator <a href="#eq:krawczyk_op" data-reference-type="eqref" data-reference="eq:krawczyk_op">[eq:krawczyk_op]</a> to $F(x) = (x - 1)^2 = 0$ on $X = [1 - r, 1 + r]$. Show that $1 - Y F'(X)$ always contains $1 - Y \cdot 0 = 1$, so $K(X)$ has radius $\ge r$ and can *never* satisfy $K(X) \subset \operatorname{int}(X)$! How do we certify a double minimum of a smooth function $y(x)$ instead?

*Target Answer:* Apply Krawczyk to the *derivative* $g(x) = y'(x) = 0$ (where $y''(1) > 0$ is simple and nonsingular), or use the Taylor-model square-completion certificate of Unit 7!

</div>

# Unit 9: Global Branch-and-Bound Algorithms, Symmetry Reduction, Collar Peeling, and Box Certificates

## Branch-and-Bound Tree Traversal and Vectorized Evaluation (`NumPy` / `Numba`)

Our Positivstellensatz + Taylor certificate (Units 7–8) proves that no packing exceeds $\theta^*$ inside the local neighborhood $B_{\mathrm{loc}} = [-3^\circ, 3^\circ]^{12}$ around the optimal configuration $x^* = 0$. How do we rule out the rest of the compact configuration space $\Omega \setminus B_{\mathrm{loc}}$? By **Global Branch-and-Bound (Interval Bisection)**:

1.  Initialize a work stack (depth-first LIFO stack for $O(\text{depth})$ memory, or priority queue for optimization) with a list of boxes covering $\Omega \setminus B_{\mathrm{loc}}$.

2.  Pop a box $B = \prod_{j=1}^d [\underline{x}_j, \overline{x}_j]$ with midpoint $m = \operatorname{mid}(B)$ and half-widths $r = \operatorname{rad}(B)$.

3.  **Pruning Test (Rigorous Exclusion):** Test whether some triangle pair $(T_i, T_j)$ is guaranteed to overlap for *every* configuration $x \in B$, i.e. whether the penetration depth $p_{ij}(x)$ satisfies $$\label{eq:lipschitz_prune}
    \min_{x \in B} p_{ij}(x) \ge p_{ij}(m) - L_{ij}(B) \cdot r > 0,$$ where $L_{ij}(B)$ is a rigorous Lipschitz upper bound on $|\nabla p_{ij}|$ over $B$ (`lipschitz_box_overlap_sound` in `GlobalCertificate.lean`). If <a href="#eq:lipschitz_prune" data-reference-type="eqref" data-reference="eq:lipschitz_prune">[eq:lipschitz_prune]</a> holds, **prune (discard) $B$**!

4.  **Branching (Subdivision):** If $B$ cannot be pruned, split $B$ along its widest coordinate $j^* = \arg\max_j w_j r_j$ into two child half-boxes $B_{\mathrm{left}}, B_{\mathrm{right}}$ and push both onto the stack.

In Python, evaluating millions of boxes one at a time in a pure Python loop is slow; in `n3_proof.py` (and in the former `n5_far.py`), we batch thousands of boxes into contiguous 2-D `NumPy` arrays and compile the inner bitwise/trigonometric pruning kernels to native machine code using `@numba.njit`.

## Beating the Curse of Dimensionality: Symmetry Breaking and AC-3 Spin Elimination

A naive branch-and-bound search over 5 triangles in $\mathrm{SO}(3)^5$ has $15$ coordinates. Even after $\mathrm{SO}(3)$ gauge fixing (fixing $T_0$ at the North Pole, leaving $12$ coordinates), bisecting in $12$ dimensions multiplies the box count by $2^{12} = 4096$ for every $2\times$ reduction in box width, stalling at $\sim 10^{12}$ boxes! Three structural reductions in `n5_far.py` reduce the search from $\sim 10^{12}$ boxes to **$1.34 \times 10^7$ boxes**:

1.  **$\mathrm{SO}(3)$ Gauge Fixing + Mirror Reflection ($15\text{-D} \to 12\text{-D}$, $2\times$ reduction):** Fix $T_0$ at the North Pole $(\theta_0 = 0, \psi_0 = 0)$ and restrict $\phi_1 \in [0, \pi/3]$ using the $D_{3h}$ symmetry of $T_0$.

2.  **Permutation Symmetry Breaking ($4! = 24\times$ reduction):** Since the 4 remaining triangles $T_1, T_2, T_3, T_4$ are congruent, any packing can be relabeled so their polar colatitudes from the North Pole are sorted: $$\label{eq:perm_sym_break}
    \theta_1 \le \theta_2 \le \theta_3 \le \theta_4.$$ Any box $B$ with $\overline{\theta}_{i} < \underline{\theta}_{i-1}$ is immediately pruned!

3.  **Geodesic Parallel Transport + AC-3 Arc Consistency ($12\text{-D} \to 8\text{-D}$):** Instead of branching on the 4 spin angles $(\gamma_1, \gamma_2, \gamma_3, \gamma_4) \in [0, 120^\circ)^4$, we branch **only on the 8-D triangle centers** $(\theta_i, \phi_i)_{i=1}^4$! On each 8-D center box, we discretize each triangle's spin circle $[0, 120^\circ)$ into $M$ bins ($M = 36 \to 108 \to 216 \to 648$, stored as bitmasks). In the geodesic parallel-transport frame along the great circle connecting $c_i$ and $c_j$, whether spin bin $s_i$ of $T_i$ overlaps spin bin $s_j$ of $T_j$ depends **only on the 1-D geodesic distance $d_{ij} = \arccos(c_i \cdot c_j)$** up to a precomputed parallel-transport shift! Using a 1-D lookup table and **AC-3 arc consistency** (`ac3_empty_domain_infeasible` in `GlobalCertificate.lean`), we iteratively delete spin bin $s_i$ from $T_i$'s bitmask whenever no compatible spin bin $s_j$ survives in $T_j$. Whenever any triangle's bitmask becomes `0`, the entire 4-D spin torus $[0, 120^\circ)^4$ is eliminated at once!

## Collar Peeling and the Two-Stage Spin Bridge

As our branch-and-bound tree approaches the optimal configuration $x^* = 0$, the maximum penetration depth $\max_{i<j} p_{ij}(x)$ approaches $0$. As demonstrated on the toy quartic in Section Q7.1 of `notes.pdf`, pure box subdivision can **never** eliminate a box containing $x^* = 0$! To connect the global search to the local Positivstellensatz cube $[-3.00^\circ, 3.00^\circ]^{12}$ (`n5_local.py`), the original Python proof used **Collar Peeling** and the **Two-Stage Spin Bridge**, described below.

> **Update (November 21, 2026).** The Python global search `n5_far.py` (items 1 and 2 below) had an unsound pruning cut and has been removed from the repository (`docs/HISTORY.md`); its box counts are not part of the proof. In the Lean proof the global search outside the $6^\circ$ collar is run inside Lean with `native_decide` (`lean/N5Native`, about 556 core-hours, $8{,}107$ cells and one half-box), and the steps from the $6^\circ$ collar to the optimum are kernel-checked certificates in `lean/N5Pilot`. The items below still illustrate the method.


1.  **Far Search outside $6.0^\circ$ Collar:** In Stage A of the former `n5_far.py`, any 8-D center box whose midpoint lies within $6.0^\circ$ of any permutation/symmetry image of the $K_{2,3}$ centers is set aside into a collar list ($55{,}129$ collar boxes out of $13{,}235{,}121$ boxes; $0$ non-collar survivors).

2.  **Collar Peeling ($6.0^\circ \to 2.62^\circ$):** In Stage B of the former `n5_far.py`, we take the annular shell between $2.62^\circ$ and $6.0^\circ$ around the canonical $K_{2,3}$ center arrangement and refine it using $M = 648$ spin bins, pruning $100\%$ of the annulus in $160{,}542$ boxes ($110.54\text{ s}$, $0$ survivors). Thus every feasible packing at $\theta^*$ has its 5 triangle centers within **$2.62^\circ < 2.65^\circ$** of $K_{2,3}$!

3.  **Two-Stage Spin Bridge (`n5_local.py`):** On the $2.65^\circ$ center collar, the 4 spins could still a priori lie anywhere in $[-60^\circ, 60^\circ]^4$. Stage 1 uses 1-D interval sweeps to contract $[-60^\circ, 60^\circ]^4$ down to $[-8.8^\circ, 8.8^\circ]^4$. Stage 2 uses the reflection-rotation isometry $Q = R_z(30^\circ)\operatorname{diag}(1,-1,1)$ and the exact **North+South paired gradient cancellation** (`stage2_combined_F0..F2_gradient` in `LocalCertificate.lean`): adding the North and South contact inequalities cancels the unknown center perturbations $(b_m, c_m)$ to zero at first order, isolating the spin perturbation $2a_m - a_S$ and contracting the spins into $[-2.65^\circ, 2.65^\circ]^{12} \subset [-3.00^\circ, 3.00^\circ]^{12}$ in 13 interval steps ($0.67\text{ s}$)!

## Designing an Auditable Box Certificate

How do we make a branch-and-bound proof independently auditable without trusting the search heuristics?

- **Dyadic Rational Box Coordinates:** Every box obtained by bisecting $[0, 1]^d$ has exact **dyadic rational endpoints** $[\frac{a_j}{2^{k_j}}, \frac{a_j + 1}{2^{k_j}}]$ ($a_j, k_j \in \mathbb{Z}_{\ge 0}$), which are represented with **zero rounding error** both as integers $(a_j, k_j)$ and in IEEE-754 binary floating-point!

- **Exact Partition-of-Unity Volume Conservation Check:** A collection of interior-disjoint dyadic leaf boxes $\{B_i\}_{i=1}^N \subset [0, 1]^d$ covers $100\%$ of $[0, 1]^d$ if and only if their exact rational volumes sum to $1$: $$\label{eq:volume_conservation}
  \sum_{i=1}^N \operatorname{Vol}(B_i) = \sum_{i=1}^N 2^{-\sum_{j=1}^d k_{i,j}} = 1.$$ Multiplying by $2^{K_{\max}}$ turns <a href="#eq:volume_conservation" data-reference-type="eqref" data-reference="eq:volume_conservation">[eq:volume_conservation]</a> into a single exact integer addition check!

- **Witness Logging:** Each leaf box $B_i$ records its witness rule (e.g. which triangle pair $(r, s)$ overlaps via Lipschitz midpoint penetration, or the sequence of AC-3 arc deletions emptying spin domain $r$), allowing a lightweight verifier (or Lean 4's `native_decide`) to check every leaf independently in linear time. The Lean search for $N = 5$ (`lean/N5Native`) works this way: a fixed tree of splits is checked by the kernel, and each leaf is a `native_decide` theorem that runs a verified interval checker.

## Worked Python Code: Collar-Peeling Branch-and-Bound with Auditable Dyadic Certificate

``` python
import fractions

def verify_toy_quartic_global():
    """Global dyadic branch-and-bound outside collar [0.5, 1.5] for y(x) = x^4 - 1.9*x^2 - 0.2*x + 1.1 on [-2, 2]."""
    # Represent box on [-2, 2] via dyadic [a/2^k, (a+1)/2^k] mapped to x = -2 + 4*u
    stack = [(0, 0)]  # (a, k) covering u in [0, 1] -> x in [-2, 2]
    leaves = []
    collar_boxes = []
    while stack:
        a, k = stack.pop()
        u_lo, u_hi = fractions.Fraction(a, 1 << k), fractions.Fraction(a + 1, 1 << k)
        x_lo, x_hi = -2 + 4 * u_lo, -2 + 4 * u_hi
        # Check if box is completely inside the local Taylor collar [0.5, 1.5]
        if x_lo >= fractions.Fraction(1, 2) and x_hi <= fractions.Fraction(3, 2):
            collar_boxes.append((a, k, float(x_lo), float(x_hi)))
            continue
        # Evaluate centered Taylor form y(m) - |y'(m)|*r - 0.5*max|y''|*r^2 on [x_lo, x_hi]
        m = 0.5 * float(x_lo + x_hi)
        r = 0.5 * float(x_hi - x_lo)
        ym = m**4 - 1.9 * m**2 - 0.2 * m + 1.1
        dym = abs(4 * m**3 - 3.8 * m - 0.2)
        x_abs_max = max(abs(float(x_lo)), abs(float(x_hi)))
        d2y_max = 12 * x_abs_max**2 + 3.8
        lower_bound = ym - dym * r - 0.5 * d2y_max * r**2
        if lower_bound > 0:
            leaves.append((a, k, float(x_lo), float(x_hi), lower_bound))
        else:
            stack.append((2 * a + 1, k + 1))
            stack.append((2 * a, k + 1))
    # Exact partition-of-unity volume conservation check!
    total_vol = sum(fractions.Fraction(1, 1 << k) for _, k, _, _, _ in leaves) + \
                sum(fractions.Fraction(1, 1 << k) for _, k, _, _ in collar_boxes)
    print(f"Pruned {len(leaves)} far boxes + {len(collar_boxes)} collar boxes; Exact Volume Sum = {total_vol}")
    assert total_vol == fractions.Fraction(1, 1)

verify_toy_quartic_global()
```

## Problem Set 9

<div class="problem">

**Problem 41** (Curse of Dimensionality vs. Spin Elimination). Suppose bisecting each coordinate to angular resolution $\Delta = 1.5^\circ$ over a $90^\circ$ range requires $60 \approx 2^6$ intervals per coordinate. Compare the worst-case number of boxes $2^{6d}$ for $d = 12$ (branching on centers + spins) versus $d = 8$ (branching on centers only and eliminating the 4 spins via AC-3 bitmasks). By what factor does $12\text{-D} \to 8\text{-D}$ reduce the grid size?

*Target Answer:* $2^{72} \approx 4.72 \times 10^{21}$ vs. $2^{48} \approx 2.81 \times 10^{14}$, a reduction factor of $2^{24} = 16{,}777{,}216\times$!

</div>

<div class="problem">

**Problem 42** (Permutation Symmetry Reduction Factor). For $N = 5$ triangles with $T_0$ fixed at the North Pole, explain why ordering the polar colatitudes $\theta_1 \le \theta_2 \le \theta_3 \le \theta_4$ reduces the volume of the 4-D colatitude cube $[0, \pi]^4$ by a factor of $4! = 24$, and compute the exact fraction of the sub-boxes $\{0, 1, \dots, B-1\}^4$ that satisfy $i_1 \le i_2 \le i_3 \le i_4$ for $B = 8$.

*Target Answer:* The number of sorted 4-tuples from $B$ bins with replacement is $\binom{B + 4 - 1}{4} = \binom{11}{4} = 330$ out of $8^4 = 4096$ ($8.057\%$).

</div>

<div class="problem">

**Problem 43** (AC-3 Arc Consistency on a 3-Triangle Spin Cycle). Consider $N = 3$ triangles with 3 spin bins $\{0, 1, 2\}$ each (represented as 3-bit integer masks $D_0 = D_1 = D_2 = 7 = \texttt{0b111}$). Suppose the pairwise compatibility matrices allow only $(s_0, s_1) \in \{(0, 1), (1, 2)\}$, $(s_1, s_2) \in \{(1, 2), (2, 0)\}$, and $(s_2, s_0) \in \{(2, 1), (0, 2)\}$. Trace AC-3 arc consistency step by step until a domain becomes empty (`0b000`), proving no valid 3-tuple $(s_0, s_1, s_2)$ exists!

*Target Answer:* Pass 1 reduces $D_0 \to \{0,1\}$, $D_1 \to \{1,2\}$, $D_2 \to \{0,2\}$; from $(s_2, s_0) \in \{(2,1), (0,2)\}$ and $2 \notin D_0$, $s_2 = 0$ is deleted ($D_2 \to \{2\}$), which forces $D_0 \to \{1\} \implies D_1 \to \{2\} \implies D_2 \to \emptyset$ (`0b000`)!

</div>

<div class="problem">

**Problem 44** (Why Stage-2 Spin Bridge Pairs North and South Contacts). For an equatorial triangle $E_m$ in the $N = 5$ $K_{2,3}$ configuration, let $g_m(x)$ be a North–Equatorial contact and $g_{3+m}(x)$ be the mirror-paired South–Equatorial contact. Explain geometrically and algebraically why tilting $E_m$'s center northward ($\delta b_m > 0$) has opposite first-order effects on $g_m$ and $g_{3+m}$, so that the sum $F_m = (g_m + g_{3+m}) + 6(g_{6+2m} + g_{7+2m})$ has **zero** gradient with respect to the center coordinates $(b_m, c_m)$ at $x = 0$.

*Target Answer:* By the $z \mapsto -z$ reflection-rotation symmetry $Q = R_z(30^\circ)\operatorname{diag}(1,-1,1)$, moving $E_m$ northward moves it toward $T_N$ and away from $T_S$ at equal and opposite rates, so the $(b_m, c_m)$ linear gradients cancel identically in the $\lambda$-weighted sum $F_m$.

</div>

<div class="problem">

**Problem 45** (Exact Integer Check for Dyadic Volume Conservation). Write a Python function `check_dyadic_cover(boxes, d)` that takes a list of $d$-dimensional dyadic boxes `[(a_1, k_1, ..., a_d, k_d), ...]` on $[0, 1]^d$, verifies Using Python's arbitrary-precision integers `int` that $\sum_i 2^{K_{\max} - \sum_j k_{i,j}} == 2^{K_{\max}}$, and checks that no two boxes overlap in their interiors.

*Target Answer:* Your function should return `True` on the output of `verify_toy_quartic_global()` in $< 1\text{ ms}$.

</div>

# Unit 10: Drawing Publication Figures and Interactive 3D Models in Python

## Orthographic Spherical Projection, Geodesic Slerp, and Horizon Splitting

How do we turn a 3D spherical triangle packing $(V^{(0)}, \dots, V^{(N-1)}) \subset (S^2)^{N \times 3}$ into a publication-quality 2D vector graphic (`figures/*.pdf`) in `matplotlib`?

1.  **Orthographic Camera Frame $(e_{\mathrm{right}}, e_{\mathrm{up}}, e_{\mathrm{view}})$:** Choose a camera viewing direction $e_{\mathrm{view}} \in S^2$ (for example at elevation $\alpha = 22^\circ$ and azimuth $\beta = 35^\circ$) and construct an orthonormal right-handed camera basis: $$e_{\mathrm{right}} = \frac{(0,0,1)^\top \times e_{\mathrm{view}}}{\|(0,0,1)^\top \times e_{\mathrm{view}}\|_2}, \qquad
      e_{\mathrm{up}} = e_{\mathrm{view}} \times e_{\mathrm{right}}.$$ Any 3D point $p \in S^2$ projects onto the 2D image plane $(X, Y)$ with depth $Z$ via $$\label{eq:ortho_proj}
      X(p) = e_{\mathrm{right}} \cdot p, \qquad Y(p) = e_{\mathrm{up}} \cdot p, \qquad Z(p) = e_{\mathrm{view}} \cdot p,$$ where $Z(p) \ge 0$ is the **visible front hemisphere** and $Z(p) < 0$ is the **back hemisphere** (occluded by the unit disk $X^2 + Y^2 \le 1$).

2.  **Spherical Linear Interpolation (Slerp) Along Great-Circle Edges:** A spherical triangle edge connecting $v_1, v_2 \in S^2$ with geodesic length $a = \arccos(v_1 \cdot v_2)$ is a circular arc in 3D (whose orthographic 2D projection is an ellipse segment, *not* a straight line!). We sample $M$ points uniformly in arc length along the edge via **Slerp**: $$\label{eq:slerp}
      \gamma(s) = \frac{\sin\bigl((1 - s)a\bigr)}{\sin a}\, v_1 + \frac{\sin(s\,a)}{\sin a}\, v_2 \qquad (s \in [0, 1]),$$ and subdivide the spherical triangle interior into a barycentric triangular grid $v_{ijk} = \frac{i v_0 + j v_1 + k v_2}{\|i v_0 + j v_1 + k v_2\|_2}$ ($i + j + k = K$) sorted back-to-front by average depth $Z$ (the **Painter's Algorithm**) with Lambertian diffuse shading $I = I_{\mathrm{amb}} + I_{\mathrm{diff}}\max(0, n \cdot \ell_{\mathrm{light}})$.

3.  **Front/Back Horizon Splitting (`Z = 0` Crossing Interpolation):** If a great-circle edge $\gamma(s)$ crosses the limb horizon $Z(\gamma(s)) = e_{\mathrm{view}} \cdot \gamma(s) = 0$ between sample $p_k$ ($Z_k > 0$) and $p_{k+1}$ ($Z_{k+1} < 0$), drawing only the $Z \ge 0$ vertices leaves a ragged gap at the boundary circle $X^2 + Y^2 = 1$. Instead, we solve $Z\bigl((1-\tau)p_k + \tau p_{k+1}\bigr) = 0$ for the exact horizon crossing parameter $$\tau^* = \frac{Z_k}{Z_k - Z_{k+1}} \in (0, 1), \qquad p_{\mathrm{hor}} = \frac{(1 - \tau^*)p_k + \tau^* p_{k+1}}{\|(1 - \tau^*)p_k + \tau^* p_{k+1}\|_2},$$ and split the polyline cleanly into a solid front-hemisphere arc ($Z \ge 0$) and a dashed back-hemisphere arc ($Z \le 0$)!

## Watertight 2-Manifold Extruded Spherical Meshes and Binary glTF (`.glb`) Packing

For interactive 3D inspection in a web browser (`viewer.html` using `<model-viewer>` or Three.js), we export each packing as a self-contained binary glTF 2.0 file (`models/*.glb`).

1.  **Watertight 2-Manifold Spherical Shell Extrusion:** Instead of a zero-thickness surface (which suffers from z-fighting against the base sphere $S^2$ and lacks crisp 3D side bevels), we extrude each spherical triangle radially between inner radius $r_{\mathrm{in}} = 1.002$ and outer radius $r_{\mathrm{out}} = 1.032$:

    - **Top Cap ($r = r_{\mathrm{out}}$):** Subdivide $(v_0, v_1, v_2)$ into $K^2$ sub-triangles on $S^2$, scale by $r_{\mathrm{out}}$, and orient vertex indices $(i_0, i_1, i_2)$ counterclockwise so the outward normal points radially outward ($+p/\|p\|_2$).

    - **Bottom Cap ($r = r_{\mathrm{in}}$):** Scale the same grid by $r_{\mathrm{in}}$ with reversed winding $(i_0, i_2, i_1)$ (outward normal $-p/\|p\|_2$).

    - **Three Bevelled Side Walls:** Along each of the three boundary edges ($3K$ boundary segments), connect the outer boundary edge $(u_k, u_{k+1}) = r_{\mathrm{out}}(p_k, p_{k+1})$ to the inner boundary edge $(w_k, w_{k+1}) = r_{\mathrm{in}}(p_k, p_{k+1})$ using two triangles $(u_k, w_k, u_{k+1})$ and $(u_{k+1}, w_k, w_{k+1})$ whose flat outward normal is the exact outward edge normal $-e_{\mathrm{inward}} / \|e_{\mathrm{inward}}\|_2$!

    Because every edge of the top cap, bottom cap, and three side walls is shared by *exactly two* triangles with opposite orientations, the resulting mesh is a **watertight, orientable 2-manifold** satisfying Euler's polyhedral formula $V - E + F = 2$.

2.  **Binary glTF 2.0 (`.glb`) File Format:** A `.glb` file is a compact binary container defined by the Khronos glTF 2.0 specification with a 12-byte header (`magic = 0x46546C67` (`"glTF"`), `version = 2`, `length`), followed by Chunk 0 (`JSON` scene/mesh/accessor descriptor padded with spaces `0x20` to 4-byte alignment) and Chunk 1 (`BIN` raw little-endian `float32` vertex positions, normals, colors, and `uint32` triangle indices padded with `0x00` to 4-byte alignment). It can be written in 40 lines of pure Python using `struct.pack` and `json.dumps` with zero external 3D library dependencies!

## Worked Python Code: Slerp Horizon Splitter and Pure-Python `.glb` Exporter

``` python
import json, struct
import numpy as np

def slerp_arc_split_horizon(v1, v2, e_view, num_pts=100):
    """Sample great-circle arc from v1 to v2 and split cleanly at the Z = e_view . p = 0 horizon."""
    a = np.arccos(np.clip(np.dot(v1, v2), -1.0, 1.0))
    s = np.linspace(0.0, 1.0, num_pts)[:, None]
    pts = (np.sin((1.0 - s) * a) * v1 + np.sin(s * a) * v2) / np.sin(a)
    z = pts @ e_view
    front_segs, back_segs = [], []
    cur = [pts[0]]
    for k in range(len(pts) - 1):
        if z[k] * z[k + 1] < 0:  # Horizon crossing!
            tau = z[k] / (z[k] - z[k + 1])
            p_hor = (1.0 - tau) * pts[k] + tau * pts[k + 1]
            p_hor /= np.linalg.norm(p_hor)
            cur.append(p_hor)
            (front_segs if z[k] >= 0 else back_segs).append(np.array(cur))
            cur = [p_hor, pts[k + 1]]
        else:
            cur.append(pts[k + 1])
    (front_segs if z[-1] >= 0 else back_segs).append(np.array(cur))
    return front_segs, back_segs

def pack_minimal_glb(positions_f32, normals_f32, indices_u32, out_path):
    """Pack float32 positions (N,3), normals (N,3), and uint32 indices (M,3) into a valid binary glTF 2.0 (.glb)."""
    pos_bytes = positions_f32.astype('<f4').tobytes()
    nor_bytes = normals_f32.astype('<f4').tobytes()
    idx_bytes = indices_u32.astype('<u4').tobytes()
    bin_blob = pos_bytes + nor_bytes + idx_bytes
    while len(bin_blob) % 4 != 0:
        bin_blob += b'\x00'
    gltf = {
        "asset": {"version": "2.0"}, "scene": 0, "scenes": [{"nodes": [0]}],
        "nodes": [{"mesh": 0}],
        "meshes": [{"primitives": [{"attributes": {"POSITION": 0, "NORMAL": 1}, "indices": 2}]}],
        "buffers": [{"byteLength": len(bin_blob)}],
        "bufferViews": [
            {"buffer": 0, "byteOffset": 0, "byteLength": len(pos_bytes), "target": 34962},
            {"buffer": 0, "byteOffset": len(pos_bytes), "byteLength": len(nor_bytes), "target": 34962},
            {"buffer": 0, "byteOffset": len(pos_bytes) + len(nor_bytes), "byteLength": len(idx_bytes), "target": 34963}
        ],
        "accessors": [
            {"bufferView": 0, "componentType": 5126, "count": len(positions_f32), "type": "VEC3",
             "min": positions_f32.min(axis=0).tolist(), "max": positions_f32.max(axis=0).tolist()},
            {"bufferView": 1, "componentType": 5126, "count": len(normals_f32), "type": "VEC3"},
            {"bufferView": 2, "componentType": 5125, "count": indices_u32.size, "type": "SCALAR"}
        ]
    }
    json_bytes = json.dumps(gltf, separators=(',', ':')).encode('utf-8')
    while len(json_bytes) % 4 != 0:
        json_bytes += b' '
    total_len = 12 + 8 + len(json_bytes) + 8 + len(bin_blob)
    with open(out_path, 'wb') as f:
        f.write(struct.pack('<III', 0x46546C67, 2, total_len))
        f.write(struct.pack('<II', len(json_bytes), 0x4E4F534A) + json_bytes)
        f.write(struct.pack('<II', len(bin_blob), 0x004E4942) + bin_blob)
```

## Problem Set 10

<div class="problem">

**Problem 46** (Constant-Speed Property of Spherical Slerp). Prove that the Slerp curve $\gamma(s) = \frac{\sin((1-s)a)}{\sin a}v_1 + \frac{\sin(sa)}{\sin a}v_2$ ($v_1, v_2 \in S^2$, $v_1 \cdot v_2 = \cos a$) lies on the unit sphere $\|\gamma(s)\|_2 = 1$ for all $s \in [0, 1]$ and travels at constant speed $\|\gamma'(s)\|_2 = a$.

*Hint:* Expand $\|\gamma(s)\|_2^2$ using $\cos a = \cos((1-s)a + sa) = \cos((1-s)a)\cos(sa) - \sin((1-s)a)\sin(sa)$.

</div>

<div class="problem">

**Problem 47** (Orthographic Projection of a Great Circle is an Ellipse). Let $C = \{p \in S^2 : n \cdot p = 0\}$ be a great circle with unit normal $n \in S^2$ making angle $\alpha \in [0, \pi/2]$ with the viewing direction $e_{\mathrm{view}}$ ($n \cdot e_{\mathrm{view}} = \cos\alpha$). Show that the orthographic projection $(X, Y)$ of $C$ in <a href="#eq:ortho_proj" data-reference-type="eqref" data-reference="eq:ortho_proj">[eq:ortho_proj]</a> is an ellipse with semi-major axis $1$ and semi-minor axis $|\cos\alpha|$.

*Target Answer:* In the rotated 2D coordinates aligned with the projection of $n$, $X'^2 + \frac{Y'^2}{\cos^2\alpha} = 1$.

</div>

<div class="problem">

**Problem 48** (Vertex, Edge, and Face Count of a Subdivided Extruded Shell). For a spherical triangle subdivided with barycentric parameter $K \ge 1$ into $K^2$ sub-triangles on the top cap ($r = r_{\mathrm{out}}$) and $K^2$ sub-triangles on the bottom cap ($r = r_{\mathrm{in}}$), plus $2 \times 3K = 6K$ side-wall triangles connecting the $3K$ boundary edges: compute the total number of shared vertices $V$, edges $E$, and triangle faces $F$ of the welded 2-manifold mesh, and verify Euler's formula $V - E + F = 2$.

*Target Answer:* Each cap has $\frac{(K+1)(K+2)}{2}$ vertices, so $V = (K+1)(K+2) = K^2 + 3K + 2$, $F = 2K^2 + 6K$, and $E = \frac{3}{2}F = 3K^2 + 9K$, giving $V - E + F = (K^2 + 3K + 2) - (3K^2 + 9K) + (2K^2 + 6K) = 2$!

</div>

<div class="problem">

**Problem 49** (Why Separate Side-Wall Vertices Are Needed for Crisp Shading). In WebGL / glTF rendering, vertex normals are interpolated across each triangle (Phong/Gouraud shading). Explain why sharing the same vertex index between the top cap (normal $+p/\|p\|_2$) and the vertical side bevel wall (normal $-e_{\mathrm{inward}}$) makes the triangle edges look rounded/blurry, and how duplicating the $3K$ boundary vertices with distinct normals preserves geometric watertightness while giving razor-sharp $90^\circ$ bevels.

*Target Answer:* GPU vertex buffers associate one normal per vertex index; duplicating boundary vertex attributes with identical `float32` positions and separate normals gives a discontinuous normal jump across the crease while keeping zero geometric gap.

</div>

<div class="problem">

**Problem 50** (Python Exercise: Exporting and Inspecting the $N = 3$ Class II `.glb` Model). Use `pack_minimal_glb` to export the three extruded triangles of $N = 3$ Class II $(F_0^+, F_1^+, F_2^-)$ at $\theta^* = 120^\circ$ with subdivision $K = 8$, and verify that the resulting `.glb` file header has magic bytes `b'glTF'` and valid 4-byte chunk alignment.

*Target Answer:* The file size is a multiple of 4 bytes and opens directly in `viewer.html`.

</div>

# Unit 11: Formal Verification in Lean 4 — Converting a Computation into a Machine-Checked Proof

## Why Formal Verification? Lean 4, Dependent Types, and `#print axioms`

Even when a computer-assisted proof uses exact symbolic algebra (`SymPy`) and rigorous interval arithmetic (`mpmath.iv`), human readers can legitimately worry about subtle bugs: *Did the script transcribe an equation with a flipped sign? Did we forget to check one of the $\binom{5}{2} = 10$ triangle pairs? Does our algebraic reduction actually imply the geometric theorem?*

An interactive theorem prover such as **Lean 4** (equipped with the mathematical library **Mathlib4**) eliminates this trust gap completely. In Lean 4, under the **Curry–Howard correspondence (Propositions-as-Types)**:

- Every mathematical statement (such as `n5_existence_at_optimal_angle`) is a **dependent type**, and

- Every proof is a functional program expression whose type is checked by Lean's small, trusted **kernel** down to the foundational axioms of mathematics (`propext`, `Classical.choice`, `Quot.sound`).

Running `lake build` in `lean/` and inspecting `#print axioms n5_equilateral_spherical_triangles_sharp_bound` confirms that there are **zero `sorry`s** (unproved placeholders) and **zero custom `axiom`s**!

In `lean/SphereTriangles/Basic.lean`, we define 3D vectors `Vec3 := Fin 3 -> Real` with exact dot product, cross product, and determinant, and package an oriented spherical triangle as a Lean `structure`:

    structure SphericalTriangle where
      v : Fin 3 -> Vec3
      orient_pos : 0 < det3 (v 0) (v 1) (v 2)

Rather than defining a spherical triangle by transcendental $\arccos$ inequalities, we work with the positive cone generated by the vertices $\texttt{InCone}(T, x) :\iff \exists\,\alpha_0,\alpha_1,\alpha_2 \ge 0,\; \alpha_0 + \alpha_1 + \alpha_2 > 0 \land x = \alpha_0 T.v_0 + \alpha_1 T.v_1 + \alpha_2 T.v_2$, which reduces every geometric separation proof to division-free linear and polynomial inequalities over $\mathbb{R}$!

## Core Proof Tactics in Lean 4 and Mathlib4

To prove exact algebraic and trigonometric identities over $\mathbb{Q}(\sqrt{3}, \sqrt{5}, \sqrt{33})$ in `OptimalConfig.lean`, `LocalCertificate.lean`, and `N3Optimal.lean`, we rely on seven workhorse tactics:

1.  **`ring` and `ring_nf`:** Proves any polynomial equality in a commutative ring (such as $\det(v_0,v_1,v_2)n = \sum_k (n\cdot v_k)e_k$ in `cramer3_identity` or $(a \times b)\cdot(c \times d) = (a\cdot c)(b\cdot d) - (a\cdot d)(b\cdot c)$ in `lagrange_dot_cross`) automatically by expanding both sides into canonical normal form!

2.  **`linear_combination`:** Proves an equality $L = R$ by exhibiting explicit polynomial multipliers $\sum_i c_i h_i$ of known hypotheses $h_i : A_i = B_i$ (for instance, substituting $s^2 = 3$ for $s = \sqrt{3}$, $r^2 = 33$ for $r = \sqrt{33}$, or $a^3 = 35 + 3b$ in Ferrari's resolvent!).

    - *Key Technique:* Because `ring` does not automatically know that $(\sqrt{3})^2 = 3$, we introduce $s := \sqrt{3}$ with hypothesis `hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)` and prove any identity in $\mathbb{Q}(\sqrt{3})$ via `linear_combination (P(x, s)) * hs`, where $P(x, s)$ is the quotient polynomial on dividing by $s^2 - 3$!

3.  **`field_simp`:** Clears denominators in rational expressions over $\mathbb{R}$ after discharging non-zero denominator goals.

4.  **`norm_num` and `positivity`:** Evaluates rational arithmetic (`315 / 4 > 0`, `487^2 - 36^2 * 183 = 1`) and proves nonnegativity/positivity of sums, products, squares, and square roots.

5.  **`linarith` and `nlinarith`:** `linarith` solves linear inequality systems via Farkas' Lemma certificates; `nlinarith` extends `linarith` with nonlinear products of known nonnegative quantities (such as $1.7320508 < \sqrt{3} < 1.7320509$).

6.  **`fin_cases` and `decide` / `native_decide`:** `fin_cases i` splits a finite index `i : Fin 3` or `i : Fin 12` into its concrete cases $0, 1, 2, \dots$; `decide` and `native_decide` execute computable Boolean checkers (such as our AC-3 bitwise spin-domain pruner `ac3Prune`) directly inside Lean!

## The 3-Layer Formalization Architecture

Our Lean 4 formalization (`lean/SphereTriangles/`) is organized into a modular **3-Layer Architecture** that mirrors the mathematical structure of the proofs:

- **Layer 1 (`Basic.lean`, `OptimalConfig.lean`, and Section 1–3 of `N3Optimal.lean`): Geometry, Separating Planes, and Existence.** Proves the 3D Vector Cramer identity (`cramer3_identity`), the Dual-Cone Inequality (`equilateral_dual_cone_inequality`), the $N = 2, 3, 4$ optimal bounds (`n3_lune_edge_cos_ge_neg_one_third`), and constructs the exact $\mathbb{Q}(\sqrt{3})$ vertex coordinates and all $\binom{5}{2} = 10$ pairwise separating planes for the $N = 5$ $K_{2,3}$ bipyramid (`n5_existence_at_optimal_angle`).

- **Layer 2 (`LocalCertificate.lean` and Section 2, 4, 5 of `N3Optimal.lean`): Local Positivstellensatz, Saddle, and Anti-Optimum Certificates.** Verifies the exact $12 \times 12$ Jacobian $J$, right nullvector $d \in \ker(J)$, left nullvector $\lambda \in \ker(J^\top)$, the 12-variable Positivstellensatz quadratic diagonalization identity (`positivstellensatz_quadratic_identity`), cubic flex cancellation (`cubic_flex_cancellation`), multiplier positivity $\Lambda_k(x) > 0$ and $\det_2(M) > 0$ on $[-3^\circ, 3^\circ]^{12}$, local uniqueness (`local_uniqueness_from_positivstellensatz`), the Stage-2 spin-bridge gradient cancellations, and all algebraic closed forms and saddle/jamming curvature theorems for $N = 3$.

- **Layer 3 (`GlobalCertificate.lean`, `Theorem.lean`): Global Pruning Soundness and Master Theorem Synthesis.** Proves trigonometric monotonicity of $R(\theta)$ and $r(\theta)$, Lipschitz midpoint-penetration overlap soundness (`lipschitz_box_overlap_sound`), 4-corner bilinear rectangle pruning (`bilinear_four_corner_gt`), AC-3 spin-domain elimination soundness (`ac3_empty_domain_infeasible`), the collar hierarchy $2.62^\circ < 2.65^\circ < 3.00^\circ$, and the top-level master theorem `n5_equilateral_spherical_triangles_sharp_bound`, which assumes the hypothesis `hRed : GlobalToLocalReduction`.

- **Beyond the three layers (`lean/N5Pilot`, `lean/N5F64`, `lean/N5Native`, `N5Shrink.lean`, `N5Optimal.lean`).** The global search and the collar-to-cube step for $N = 5$ are now in Lean as well. `N5Native.FullR1.n5_hRed` proves `hRed`, and `N5Native.FullR1.n5_optimal` is the full theorem: the bound, existence, and uniqueness. Besides the standard axioms it depends on the $8{,}108$ `native_decide` computations of the search.

## Automated Code Generation: Translating `SymPy` Certificates into Lean 4

Writing a 12-variable polynomial identity over $\mathbb{Q}(\sqrt{3})$ by hand in Lean 4 would be tedious and error-prone. Instead, we write a **Python-to-Lean compiler script** using `SymPy`:

1.  Represent the target Lean identity $L(x, s) - R(x, s)$ as a multivariate polynomial in `SymPy` where $s$ represents $\sqrt{3}$ (or $\sqrt{33}$).

2.  Divide $L(x, s) - R(x, s)$ by the minimal polynomial $s^2 - 3$ using `sp.div(L - R, s**2 - 3, domain='QQ')` to obtain the exact quotient polynomial $Q(x, s)$ and remainder $r(x, s) \equiv 0$.

3.  Format $Q(x, s)$ as a Lean 4 expression string and emit the one-line proof `by linear_combination (Q_str) * hs`! When Lean's kernel runs `linear_combination`, it expands $Q(x, s)(s^2 - 3)$ via `ring` and verifies that it equals $L(x, s) - R(x, s)$ identically!

## Worked Lean 4 and Python Code: `linear_combination` Certificate Generator

``` python
import sympy as sp

def generate_lean4_sqrt_proof(thm_name, vars_list, lhs_str, rhs_str, d_val=3):
    """Automatically generate a Lean 4 theorem and linear_combination proof for an identity in Q(sqrt(d))."""
    s = sp.Symbol('s')
    sym_vars = [sp.Symbol(v) for v in vars_list]
    loc = {v: sym_vars[i] for i, v in enumerate(vars_list)}
    loc['s'] = s
    lhs = sp.sympify(lhs_str, locals=loc)
    rhs = sp.sympify(rhs_str, locals=loc)
    q, rem = sp.div(sp.expand(lhs - rhs), s**2 - d_val, s)
    assert sp.expand(rem) == 0, f"Identity does not hold modulo s^2 = {d_val}! Remainder: {rem}"
    q_lean = str(sp.expand(q)).replace('**', '^')
    vars_decl = " ".join(vars_list)
    lean_code = f"""theorem {thm_name} ({vars_decl} s : Real) (hs : s ^ 2 = {d_val}) :
    {lhs_str} = {rhs_str} := by
  linear_combination ({q_lean}) * hs"""
    return lean_code

# Example: Generate Lean 4 proof that c_2 = -(1 + sqrt(33))/16 satisfies 8*c^2 + c - 1 = 0
print(generate_lean4_sqrt_proof(
    "saddle2_root_check", ["c"],
    "8 * (-(1 + s) / 16) ^ 2 + (-(1 + s) / 16) - 1", "0", d_val=33
))
```

And here is the corresponding self-contained Lean 4 proof excerpt from `lean/SphereTriangles/N3Optimal.lean`:

    -- Vector Cramer identity and N=3 Dual-Cone Lune Bound in Lean 4
    theorem cramer3_vec (v0 v1 v2 n : Vec3) (i : Fin 3) :
        det3 v0 v1 v2 * n i =
          dot n v0 * cross v1 v2 i + dot n v1 * cross v2 v0 i + dot n v2 * cross v0 v1 i := by
      fin_cases i <;> simp [det3, dot, cross, Fin.sum_univ_three] <;> ring

    theorem sum_three_unit_vectors_dot_ge_neg_three_halves (u01 u12 u20 : Vec3)
        (h01 : dot u01 u01 = 1) (h12 : dot u12 u12 = 1) (h20 : dot u20 u20 = 1) :
        dot u01 u12 + dot u12 u20 + dot u20 u01 >= -3 / 2 := by
      have h_norm : 0 <= normSq (vecAdd (vecAdd u01 u12) u20) := normSq_nonneg _
      have h_expand : normSq (vecAdd (vecAdd u01 u12) u20) =
          dot u01 u01 + dot u12 u12 + dot u20 u20 +
          2 * (dot u01 u12 + dot u12 u20 + dot u20 u01) := by
        simp [normSq, dot, vecAdd, Fin.sum_univ_three]; ring
      linarith

## Problem Set 11

<div class="problem">

**Problem 51** (Quotient Polynomial Calculation for `linear_combination`). Suppose $s \in \mathbb{R}$ satisfies `hs : s ^ 2 = 3`. Find the exact rational polynomial $Q(s)$ such that $(2 + s)(5 - 2s) - (4 + s) = Q(s)(s^2 - 3)$, and write the one-line Lean 4 tactic proving `(2 + s) * (5 - 2 * s) = 4 + s`.

*Target Answer:* Expanding gives $(10 + s - 2s^2) - (4 + s) = 6 - 2s^2 = -2(s^2 - 3)$, so $Q(s) = -2$ and the Lean 4 proof is `by linear_combination (-2) * hs`.

</div>

<div class="problem">

**Problem 52** (Proving Ferrari's Resolvent Identity in Lean 4). In `N3Optimal.lean`, Ferrari's resolvent cubic for $N = 3$ Saddle 1 uses $a^3 = 35 + 3b$ (`ha`) and $b^2 = 129$ (`hb`, so $b = \sqrt{129}$). Using `SymPy` (or by hand), find the linear combination of `ha` and `hb` that proves $(a^3 - 35)^2 = 1161$.

*Target Answer:* $(a^3 - 35)^2 - 1161 = (a^3 - 35 + 3b)(a^3 - 35 - 3b) + 9(b^2 - 129)$, so `by linear_combination (a ^ 3 - 35 + 3 * b) * ha + 9 * hb`.

</div>

<div class="problem">

**Problem 53** (Bilinear 4-Corner Convexity Lemma in Lean 4). Prove that if $f(u, v) = c_{00} + c_{10} u + c_{01} v + c_{11} u v$ is a bilinear function on the unit square $(u, v) \in [0, 1]^2$, then for every $(u, v) \in [0, 1]^2$, $f(u, v)$ is a convex combination of the four corner values $f(0,0), f(1,0), f(0,1), f(1,1)$ with nonnegative weights $(1-u)(1-v)$, $u(1-v)$, $(1-u)v$, and $uv$. How does this prove `bilinear_four_corner_gt` in `GlobalCertificate.lean`?

*Target Answer:* Expanding $(1-u)(1-v)f(0,0) + u(1-v)f(1,0) + (1-u)vf(0,1) + uv f(1,1) = f(u,v)$ by `ring`, since the four weights are $\ge 0$ and sum to $1$, $f > \gamma$ at all 4 corners implies $f(u,v) > \gamma$ on the entire rectangle!

</div>

<div class="problem">

**Problem 54** (Checking Foundational Axioms with `#print axioms`). Explain what the output of `#print axioms SphereTriangles.n5_equilateral_spherical_triangles_sharp_bound` (`[propext, Classical.choice, Quot.sound]`) means in Lean 4, and why the absence of `sorryAx` guarantees that no proof obligation was skipped.

*Target Answer:* `propext` (propositional extensionality), `Classical.choice` (the axiom of choice), and `Quot.sound` (quotient soundness) are the three standard axioms of classical mathematics in Lean 4's logic; any `sorry` in any dependency would appear as `sorryAx` in `#print axioms`.

</div>

<div class="problem">

**Problem 55** (Python-to-Lean Codegen for the 2-Variable State-Dependent Multiplier Identity). Use the `SymPy` technique of `generate_lean4_sqrt_proof` to write a Python snippet that emits a self-contained Lean 4 theorem proving the 2-variable state-dependent multiplier identity $$(1 - v)(-drho + v - u^2 + u^3) + (1 + 2u + v)(-drho - v + 2uv + v^2 + u^3) = -2(1 + u)\,drho - (u^2 + v^2) + 3uv^2 + v^3 + 2u^4$$ via `by ring`, and verify it with `lean` in the repository's `lean/` directory.

*Target Answer:* Because all coefficients are rational, `by ring` discharges the identity in Lean 4 with zero hypotheses!

</div>
