# Congruent Regular Spherical Squares for \(N=3\) and \(N=4\)

**R. Schlafly**

November 2026

## Abstract

Let \(R_{\mathrm{opt}}(N)\) be the largest circumradius of \(N\) congruent regular spherical squares on the unit sphere \(S^2\) with pairwise disjoint open interiors. For \(N=3\), Lean proves the sharp bound and its attainment: \(R_{\mathrm{opt}}(3)=\arccos(1/\sqrt{7})\), realized by the radial projection of the lateral faces of a right triangular prism with square faces. At equality the three centres are pairwise at \(120^\circ\) and sum to zero. Uniqueness of the spins is not a Lean theorem. For \(N=4\), an explicit \(D_2\) packing attains
\[
R^*=\arctan\sqrt{1+\sqrt{5}},\qquad \cos^2 R^*=\sqrt{5}-2.
\]
An interval branch-and-bound, checked for bookkeeping by an independent script, gives
\[
R^*\le R_{\mathrm{opt}}(4)<\mathrm{fl}(R^*)+0.01,
\]
where \(\mathrm{fl}(R^*)\) is the IEEE-754 double value of that arctangent. Exact optimality \(R_{\mathrm{opt}}(4)=R^*\) is open.

## 1. Regular spherical squares

A regular spherical square of circumradius \(R\in(0,\pi/2)\) is determined by a centre \(c\in S^2\) and an orthonormal tangent frame \((e_1,e_2)\). Write \(s=\sin r\) and \(t=\cos r\) for the inradius \(r\), so \(s^2+t^2=1\) and \(\tan r=\tan R/\sqrt{2}\). The four inward edge normals are \(s\,c\pm t\,e_i\), and the open interior is the set of points at which all four normals are positive. The vertices are the normalizations of \(t\,c+s(\pm e_1\pm e_2)\), and
\[
\cos^2 R=\frac{t^2}{1+s^2}.
\]
The open cap of radius \(r\) about \(c\) lies in the open interior. Disjoint interiors therefore force the centres to be at least \(2r\) apart.

## 2. Three squares

**Theorem (Lean).** Let three regular spherical squares have inradius cosine \(t\) and pairwise disjoint open interiors. Then \(t^2\ge 1/4\), hence \(\cos^2 R\ge 1/7\), i.e. \(R\le\arccos(1/\sqrt{7})=\arctan\sqrt{6}\). Equality of the inradius bound forces the centres to satisfy \(c_i\cdot c_j=-1/2\) and \(c_0+c_1+c_2=0\). The bound is attained by the right-prism frame with \(s=\sqrt{3}/2\) and \(t=1/2\).

The Lean declarations, all unconditional, are `SquaresN3.n3_squares_bound`, `SquaresN3.n3_squares_equality_centres`, and `SquaresN3.n3_squares_attained` in `lean/SphereTriangles/SquaresN3.lean`. The argument is the inscribed-cap comparison above together with \(|c_0+c_1+c_2|^2\ge 0\).

A hand sketch in the development note `N3_PROOF.md` goes on to say that the points of tangency of the caps are edge midpoints and therefore fix every spin, so the prism is unique up to isometry. That spin step is not formalized. The audited Lean status lists it as open, and this paper does not claim it.

The numerical checker `programs/squares/n3_proof.py` rechecks the closed forms at 50 decimal places and runs a Monte Carlo overlap test. Its printed status line says the configuration is unique. That line is the hand sketch, not an additional proof. Figure 1 shows the prism.

![The \(N=3\) prism of regular spherical squares at \(R=\arccos(1/\sqrt{7})\).](../figures/fig_n3.png)

## 3. The \(N=4\) candidate

Let \(\tau=(\sqrt{5}-1)/2\), so \(\tau^2=1-\tau\). The candidate circumradius is
\[
R^*=\arctan\sqrt{1+\sqrt{5}}.
\]
Then \(\tan^2 R^*=1+\sqrt{5}\) and
\[
\cos^2 R^*=\frac{1}{2+\sqrt{5}}=\sqrt{5}-2.
\]
Numerically \(R^*\approx 1.0634400235777521\) radians \(\approx 60.9306251163^\circ\). The side cosine equals the same value \(\sqrt{5}-2\).

The vertices lie in \(\mathbb{Q}(\sqrt{2},\sqrt{\tau})\). In the frame of `programs/squares/n4_exact.py`, square 0 has vertices \((a,b,-a)\), \((-d,-e,-c)\), \((-c,-e,-d)\), and \((-a,b,a)\), with \(a=\tau/\sqrt{2}\), \(b=\sqrt{\tau}\), and the remaining coordinates the explicit elements of that field written in the script. Squares 1, 2, and 3 are the images of square 0 under \(\mathrm{diag}(1,-1,-1)\), \(\mathrm{diag}(-1,1,-1)\), and \(\mathrm{diag}(-1,-1,1)\). The symmetry group of the resulting packing is the Klein four-group \(D_2\). Every pair meets edge to edge: 24 vertex-on-plane contacts are active. Pairs \((0,2)\) and \((1,3)\) share a full edge. The other four pairs lie on a common great circle with a sliding overlap.

**Proposition (exact lower bound).** These four squares are regular of circumradius \(R^*\) and have pairwise disjoint open interiors. Hence \(R^*\le R_{\mathrm{opt}}(4)\).

`programs/squares/n4_upper_exact.py` checks the proposition in exact arithmetic in \(\mathbb{Q}(\sqrt{2},\sqrt{\tau})\), with vertex signs that are not identically zero decided by a 200-bit interval enclosure. A rerun in this repository printed `PACKING AT R* VERIFIED (exact)`.

## 4. The \(0.01\) radian upper bound

Let \(\mathrm{fl}(R^*)\) be `float(arctan(sqrt(1+sqrt(5))))` in IEEE-754 double precision, and set
\[
R_T=\mathrm{fl}(R^*)+0.01=1.0734400235777521.
\]
Thus \(R_T<R^*+0.01+10^{-15}\).

**Theorem (interval branch-and-bound).** \(R^*\le R_{\mathrm{opt}}(4)<R_T\).

The lower bound is the proposition in Section 3. The upper bound is the statement that no packing of circumradius \(R_T\) exists, together with two analytic facts: shrinking a square about its centre preserves a packing, so a packing at any \(R\ge R_T\) yields one at \(R_T\); and the set of packings is closed, so the optimum is attained and the inequality is strict. Those two facts are paper arguments. They are not machine-checked.

### 4.1. Domain

The search variables are
\[
v=(\theta_1,\psi_0,\psi_1,\theta_2,\phi_2,\psi_2,\theta_3,\phi_3,\psi_3).
\]
Square 0 is centred at the north pole. Square 1 lies on the meridian \(\phi=0\). Squares 2 and 3 use frames \(R_z(\phi)R_y(\theta)R_z(\psi)\). The following reductions are used as paper lemmas, not as Lean theorems and not as checks inside the verifier:

1. Label so that centres 0 and 1 realize the minimum distance.
2. Rotate square 0 to the north pole and square 1 onto \(\phi=0\). The spin \(\psi_0\) stays free.
3. Reflect \(y\mapsto -y\), which forces \(\phi_2\in[0,\pi]\).
4. Spins are taken modulo \(\pi/2\).
5. Inscribed caps give every centre separation at least \(2r\), with \(\tan r=\tan R_T/\sqrt{2}\).
6. The classical Tammes theorem for four points gives minimum centre distance at most \(\arccos(-1/3)\).

The resulting domain is
\[
[2r,\arccos(-1/3)]\times[0,\pi/2]^2
\times\bigl([2r,\pi]\times[0,\pi]\times[0,\pi/2]\bigr)
\times\bigl([2r,\pi]\times[0,2\pi]\times[0,\pi/2]\bigr),
\]
widened by \(10^{-12}\) at each positive endpoint. `n4_verify_chain.py` checks at 200 bits that this float box contains the true domain.

### 4.2. What the interval search kills

Each kill in `programs/squares/n4_bb_iv.py` is accepted only after an `mpmath.iv` test at precision 60. The tests are: a centre distance below \(2r\) throughout the box; a centre distance below the lower endpoint of \(\theta_1\), contradicting the closest-pair labelling; a witness point interior to two squares by more than the motion budget on all eight edge normals; and a pair-local bisection whose leaves are of those types. A box on which every pair is free would be reported as feasible. Boxes that hit the node cap are kept as explicit survivors. Splits use the float midpoint and set the adjacent endpoints equal, so they partition the box.

Decisions that never discard a box — a pair being certainly free, and the choice of split coordinate — are not interval-hardened. Witness points are found in floating point and accepted only if the interval test succeeds. The log field `iv_reject` is 0 on the main pass: every float-proposed kill that was submitted was confirmed in interval arithmetic.

### 4.3. The three passes

| Pass | Input | Boxes | Node cap | Nodes | Survivors | Wall time | Finished |
|---|---|---:|---:|---:|---:|---:|---|
| `n4_bb_iv.py` | domain, 12 bisections | 4096 chunks | \(5\cdot 10^6\) | 44,399,176 | 98 | 152,898 s | 2026-11-02 |
| tail | 98 survivors, 3 bisections | 784 | \(10^6\) | 25,117,144 | 36 | 85,349 s | 2026-11-03 |
| tail2 | 36 survivors, 3 bisections | 288 | \(3\cdot 10^6\) | 2,793,246 | 0 | 43,045 s | 2026-11-04 |

No pass reported a feasible box. Main-pass kill counts in the result file are cap 1,010,024, pair-reference 18,934,067, overlap 1,927,829, and minimum-pair 329,618, plus a small number of contact-graph counters. The total is 72,309,566 interval nodes.

`programs/squares/n4_verify_chain.py` reimplements the split and checks the partition, the survivor nesting, the source pointers between passes, the final survivor count 0, and the absence of a feasible box. It does not replay the geometric kills. On NumPy 2.4.1 the script prints `CHAIN OK`. The SHA-256 values of the three JSON files match the development record:

```
34cb13bf4046aa01a44718b0a4375d4edb1b01b6943b35dda9430aee2dfc68ae  n4_bb_iv_ckpt_eta0.01.json
0c796ab0f5536f5ba4ba82b1208efa05c5bbaf71f4766ac1c05eda135c5b65c2  n4_bb_iv_surv_eta0.01_tail.json
a0fc1a0cd8d872e639deb529c9c8cba498cbdf1b2a10119b352e3279bb677796  n4_bb_iv_surv_eta0.01_tail2.json
```

NumPy 1.26 rebuilds one domain endpoint one unit in the last place away from the stored survivor edges, and the same script then fails the inclusion test. The published chain is tied to the NumPy 2.4 evaluation of that endpoint.

### 4.4. Caveats that remain part of the statement

These are the gaps recorded with the theorem, not later objections.

1. `ivsmax` forms `lo - R_T` and `hi + R_T` in floating point before the interval sine. A one-ulp error can shrink the colatitude range used in the azimuth motion budget. The development note estimates the budget error by about `hw` times \(10^{-16}\) and says a one-line widening would be required for a fully formal claim. That change has not been rerun.
2. The verifier checks bookkeeping only. There is no per-leaf kill certificate. The JSON files store counts and the surviving boxes, not the witness for each killed leaf. A Lean replay would need those witnesses. They are not in this repository.
3. The motion lemma, the inscribed-cap inequality, Tammes' theorem for four points, the gauge and closest-pair reductions, convexity for \(R<\pi/2\), monotonicity under shrinking, and compactness are paper lemmas.
4. The interval library is trusted: `mpmath.iv` at precision 60, together with CPython and NumPy.

## 5. A local collar, separate from the \(0.01\) bound

`results/squares/n4_local_iv.json` is the output of `programs/squares/n4_local_iv.py` with \(\beta=0.45\) and the radial weight sent to infinity. It reports a weighted radius
\[
\rho_w=0.016169038107441098
\]
radians (\(\approx 0.9264^\circ\)), with \(Z=0.07606658935546874\) and minimum multiplier \(0.019764235374542274\). The development history describes this file as an interval certificate that, at radius exactly \(R^*\), the only packing pose inside the corresponding neighbourhood is the candidate, and therefore that no packing with \(R>R^*\) lies in that neighbourhood. The \(0.01\) theorem does not use this collar: the open set is \(R^*<R<R_T\) outside the neighbourhood.

`N4_THEOREM.md` still quotes an earlier collar \(\rho_w=9.733\times 10^{-3}\). The shipped JSON and the later entry in the development history both give \(1.617\times 10^{-2}\). This paper quotes the JSON.

## 6. What is not proved

Exact optimality \(R_{\mathrm{opt}}(4)=R^*\) is open. The gap is a packing with \(R^*<R<R_T\) whose pose lies outside the local neighbourhood. A far search at radius exactly \(R^*\), outside that neighbourhood, is estimated in the development notes at a scale that was not run. Contact-graph uniqueness at \(R^*\) is not available as a substitute. Spin uniqueness for \(N=3\) is open in Lean. No square theorem in this paper is a Lean theorem except the \(N=3\) bound, attainment, and centre equality.

## 7. How to rerun the checks

From `programs/squares/`, with NumPy 2.4.1, mpmath, and the files in `results/squares/`:

```bash
python3 n4_upper_exact.py
python3 n4_verify_chain.py ../../results/squares
```

Both completed in this repository: the first printed `PACKING AT R* VERIFIED (exact)`, and the second printed `CHAIN OK`. Replaying the 72 million interval nodes is the command sequence in `programs/README.md`. It is not a quick check.

## References

The Tammes bound for four points used in Section 4 is the regular tetrahedron, as in the companion triangle paper: K. Schütte and B. L. van der Waerden, Math. Ann. 123 (1951), 96–124, and L. Fejes Tóth, *Lagerungen in der Ebene, auf der Kugel und im Raum*, Springer, 1953. No other external theorem is used.
