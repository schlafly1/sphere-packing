# N = 3 in RP²: classification of optimal packings (Conjecture 10.7)

Branch `rp2-n3class` (local only, off `rp2-announcement`). Scripts: `/workspace/rp2/n3_classify.py`
(driver) and `/workspace/rp2/n3class/*` (copied to `programs/rp2_n3/` in the repo). Date: 17 November 2026.

**Statement (announcement, Conj. 10.7).** Every optimal RP² packing of three triangles is a fan,
a hybrid, or a pinwheel.

* fan: all three pairs share an RP² vertex, and some vertex is common to all three;
* hybrid: exactly one pair shares a vertex (pattern S M M);
* pinwheel: no pair shares a vertex (pattern M M M).

**Verdict.** The conjecture holds **as stated**, and the proof is short and exact (no numerics are needed).
We have a complete pen-and-paper proof, checked symbolically with SymPy. The numerics only describe the
moduli of the hybrid and pinwheel families (their dimensions and the index branches that occur); they are
not part of the proof.

## 0. Setup and notation

* Optimal (θ = 90°) ⇒ every triangle is an octant: T = R·(positive octant), R ∈ SO(3), with vertices
  = columns of R. Its interior is {x : Rᵀx > 0}. The RP² triangle is {T, −T}; `neg` has vertices (−v0, −v2, −v1).
* Pair kinds (Lean, `rp2_pairwise_classification`): a pair is either **S** (shares an RP² vertex, i.e.
  |vᵢ·wⱼ| = 1 for some i, j) or **M** (no shared vertex, and then vᵢ·wⱼ = 0 for some i, j).
  So every 3-packing has pattern SSS, SSM, SMM, or MMM.
* Normal form for an S pair: rotate so that T1 = E and relabel cyclically, replacing T2 by −T2 if
  necessary. Then T2 = Rx(b) = [e1, (0, cos b, sin b), (0, −sin b, cos b)].

## 1. Case table

| pattern | outcome | status | moduli (normal form T1 = E) |
|---|---|---|---|
| SSS | always a **fan** (common vertex is automatic) | **exact**, combinatorial proof (§2) | T2 = Rx(b), T3 = Rx(c): wedges [0,90], [b,b+90], [c,c+90] pairwise disjoint mod 360. The gaps g1+g2+g3 = 90 form a closed **2-simplex** (exact). Section A: grid of 20736 configurations, 1406 valid, 0 mismatches. |
| SSM | **impossible** | **exact** (§3: four explicit witness points plus the cos b ≤ 0 lemma, SymPy-checked) | none. Section B sweep: 2 × 169,600 configurations, 0 valid with pair 23 mixed (best margin −3.5e-5). |
| SMM | **hybrid** (by definition; it has no common vertex, since M pairs share none) | existence **exact** (rational example with 12 exact separating normals, §4). Dimension **numerical**. | **2-dimensional**: the variety T3[i,j] = 0, (Rx(b)ᵀT3)[k,l] = 0 in (b, T3), intersected with the open non-overlap conditions. b fills (90°, 270°): sampled 90.004°–269.80°. Jacobian corank 2 at every sample; open fraction 1.0. |
| MMM | **pinwheel** (by definition) | existence **exact** (Lean `pinwheel`; rational T1 = (−12,−3,4)/13 …). Dimension **numerical**. | **3-dimensional**: 6 parameters (T2, T3) minus 3 equations, one zero Gram entry per pair. Corank 3 at the exact pinwheel and at all 7 census optima; open fraction 1.0. |

Numerical sampling totals:
* n3_sample.py, N = 1600:
  * hybrid families: 259,200 samples, 9806 valid (8742 fans, 1064 hybrids, 0 other), 12 index branches.
  * pinwheel families: 583,200 samples, 851 valid, all of them pinwheels, 209 index branches. This count is
    raw, not reduced by symmetry and not saturated: it was 42 at N = 100.
* No sample of any kind fell outside fan / hybrid / pinwheel.
* Two samples first came out labeled "SSM". They were hybrids with an M pair within about 1e-3 rad of
  sharing, misread by the 1e-7 shared-axis tolerance. At tolerance 1e-12, which is consistent with
  sampling exact to ~1e-15, both are SMM (`ssm_check.py`). The exact theorem in §3 rules out SSM anyway.
* Reconciliation with earlier data (section E): census.out has 7 pinwheels; hybrid.out has 6 hybrids and
  6 fans. Nothing else appears.

## 2. SSS ⇒ fan (exact)

Let pᵢⱼ be an RP² axis shared by Tᵢ and Tⱼ. Two axes of the same orthonormal frame are equal (±) or
orthogonal.

1. If two of p12, p13, p23 coincide, that axis lies in all three frames, which gives a common vertex.
2. Otherwise they are pairwise distinct:
   * p12 ⊥ p13, since both are in frame 1;
   * p12 ⊥ p23, since both are in frame 2;
   * p13 ⊥ p23, since both are in frame 3.
3. So frame 1, which contains p12 and p13, also contains the axis orthogonal to both, namely p23. Then p23
   is in all three frames.

Either way there is a common vertex. ∎

Fan moduli: the common axis is e1, so T2 = Rx(b) and T3 = Rx(c).
* The lifts with vertex +e1 lie in {x1 > 0}; their `neg` lifts lie in {x1 < 0}.
* So non-overlap ⇔ the three 90° wedges about e1 are disjoint. This gives the gap 2-simplex.

## 3. SSM is impossible (exact)

**Lemma (shared pair).** If T1 = E and T2 = Rx(b) pack, then cos b ≤ 0. Let c = cos b > 0 and s = |sin b|.
The point below lies in int T1 ∩ int T2 (`n3_cosb.py`):

| case | witness x | coordinates of x and Rx(b)ᵀx |
|---|---|---|
| sin b ≥ 0 | (1, c − (c/2)·sin b, sin b + c²/2) | 1, c(1 − s/2), s + c²/2, 1, 1, c/2: all > 0 |
| sin b < 0 | (1, s + c²/2, c − (c/2)s) | similar, all > 0 |

**SSM normal form.** Suppose T1 shares an axis with both T2 and T3, and pair 23 is M.
* The two shared axes of T1 are distinct; otherwise T2 and T3 share it. Relabel so they are e1 and q.
  WLOG q = e2; the case q = e3 is symmetric and was swept as well.
* Then:
  * T2 = Rx(b);
  * T3 = [e2, (sin c, 0, cos c), (cos c, 0, −sin c)].
* The lemma, applied to both shared pairs, gives cos b ≤ 0 and cos c ≤ 0.
* If sin b = 0 or cos b = 0, then T2's frame is the standard frame and T2 shares e2 with T3,
  contradicting M. The same holds for c. So b, c ∈ (90°, 180°) ∪ (180°, 270°).
* Write cos b = −P, sin b = ±Q, cos c = −U, sin c = ±V with P, Q, U, V > 0.

There are four sign cases. In each, an explicit point lies in the open interiors of T2 and of a lift of T3.
Every interior inequality is a rational function of P, Q, U, V with positive coefficients (SymPy):

| b | c | witness x | lies in |
|---|---|---|---|
| (180,270) | (90,180) | (1, 1, −K), K = 1 + P/Q + U/V | int T2 ∩ int T3 |
| (90,180) | (90,180) | (U·e/(2V), −1, e), e = Q/(2P+2Q) | int T2 ∩ int (−T3) |
| (90,180) | (180,270) | (1, −1, 0) | int T2 ∩ int (−T3) |
| (180,270) | (180,270) | (1 + UK/V, −1, −K), K = 1 + P/Q + Q/P | int T2 ∩ int (−T3) |

Hence SSM never packs. ∎

**Corollary (Conj. 10.7).** Each pair is S or M, so the pattern is SSS, SSM, SMM, or MMM. SSS is a fan,
SSM is impossible, SMM is a hybrid, and MMM is a pinwheel. ∎

(The definitions need no extra condition. A hybrid automatically has no common vertex, and the types
are mutually exclusive.)

## 4. Exact algebraic description of the branches

* **Fans.** The closed 2-simplex of §2, together with relabelings and the symmetry group
  (the stabilizer of the RP² octant has order 6; S3 acts on the labels).
* **Hybrids.** Normal form T1 = E, T2 = Rx(b), b ∈ (90°, 270°). T3 lies on the variety
  * T3[i,j] = 0 (vertex i of T1 ⊥ vertex j of T3), and
  * (Rx(b)ᵀ T3)[k,l] = 0 (vertex k of T2 ⊥ vertex l of T3),

  intersected with the open semialgebraic set where all 12 lift pairs are separated and pairs 13 and 23
  share no axis.
  * Closed-form parametrization (`n3param.py`): T3's vertex j lies in e_i^⊥ at angle a. The second
    condition is linear in the spin, so it has two explicit roots.
  * Sampled index branches: 12 (i, j, k, l) with both roots.
  * The typical branch is (i, j, k, l) = (1, 0, 2, 1) (0-based). There, T3's vertex lies on T1's edge
    circle x2 = 0, and T2's third vertex is orthogonal to T3's second vertex.
* **Exact rational hybrid** (`n3_exact_hybrid.py`, all checks with Fractions):
  * cos b = −8/17, sin b = −15/17 (b ≈ 241.9°).
  * T3 =
    [[−495/1073, −56/65, 14784/69745], [0, 264/1105, 1073/1105], [−952/1073, 99/221, −26136/237133]].
  * Checks: orthonormal with det 1; 12 exact rational separating normals; pair 12 shares (0,0);
    pairs 13 and 23 share nothing, with zero entries (1,0) and (2,1).
* **Pinwheels.** Three equations Gᵢⱼ = 0, one per pair, where G is the Gram matrix of vertices, plus the
  open conditions. The local dimension is 3 at every sampled point, and the conditions are open there.
  The exact pinwheel from the Lean file `N3.lean` lies on it.

Honesty labels:
* Exact: SSS ⇒ fan, SSM impossible, the conjecture, fan moduli, and the existence of a hybrid and of a
  pinwheel.
* Numerical (sampling, Jacobian ranks, perturbation tests):
  * hybrid dimension 2 and pinwheel dimension 3;
  * the b-range of hybrids filling (90°, 270°);
  * the hybrid/pinwheel index-branch counts, which are not symmetry-reduced or complete;
  * that hybrids with b ∈ {90°, 180°, 270°} do not occur (0 found in about 26,000 targeted samples).

SymPy Gröbner bases were not needed for the theorem: the proof reduces to the sign-case witnesses above.

## 5. Lean plan (no `sorry`, no `native_decide`, kernel axioms only)

New file `RP2/N3Class.lean`, building on `N2Class` / `Pairwise` / `N3`.

1. **Definitions** (≈ 40 lines)
   * `SharesVertex T T'`;
   * `IsFan P` (∃ p, ∀ i, p or −p is a vertex of Tᵢ);
   * `IsHybrid P` (exactly one sharing pair);
   * `IsPinwheel P` (no sharing pair).
2. **Frame lemmas** (≈ 120)
   * For an octant (θ = 90°), the vertices are orthonormal and det = 1, and `edgeNormal k = v k`. Reuse the
     N2Class/N4 facts where possible.
   * Two vertices of one frame are ± equal or orthogonal.
   * A unit vector orthogonal to two orthogonal vertices is ± the third vertex.
3. **`sss_fan`** (≈ 120): the argument of §2, purely with dot products. Use `nlinarith`/`linear_combination`
   on the frame identities.
4. **Shared-pair normal form** (≈ 150)
   * If T and T' share an RP² vertex, then after cyclic relabeling (`SphericalTriangle.rot`, which
     preserves `openInterior`) and possibly `neg`, we have T'.v0 = T.v0.
   * Then T'.v1 = cb·T.v1 + sb·T.v2 and T'.v2 = −sb·T.v1 + cb·T.v2 with cb² + sb² = 1.
   * Work in T1's coordinates xₖ = ⟪T1.vₖ, x⟫; no global rotation is needed.
5. **`shared_cos_nonpos`** (≈ 80): the witness of §3, normalized via the `openCone` lemmas from
   SeparationBound, so membership is just positivity of 6 linear forms. Use `nlinarith` with cb > 0 and
   cb² + sb² = 1.
6. **`no_SSM`** (≈ 250–350)
   * Get both normal forms. The two shared T1-axes are distinct (else 23 shares).
   * Reduce q = e3 to q = e2 by relabeling T2 ↔ T3.
   * Show cb·sb ≠ 0 and cc·sc ≠ 0 (else they share e2).
   * Split into the 4 sign cases. In each, give the explicit witness and close with `positivity`/
     `nlinarith`/`field_simp`.
   * Certificates: each inequality is a rational function of P, Q, U, V with positive coefficients.
     After clearing denominators it is a polynomial with positive coefficients, so `positivity` or
     `nlinarith [mul_pos …]` suffices. SymPy can emit the cleared numerators as `linear_combination` hints.
7. **Main theorem** `rp2_n3_classification (P : RP2Packing 3 0) : IsFan P ∨ IsHybrid P ∨ IsPinwheel P`
   (≈ 80): `rp2_pairwise_classification` makes each pair S or M; then case on the 8 patterns.
8. **Existence** (≈ 150, optional but cheap)
   * Fan: three octants around e1.
   * Hybrid: the rational example of §4, with the 12 exact normals as certificates via `norm_num`.
   * Pinwheel: already in `N3.lean`.
   * These show that all three types occur.
9. **Optional moduli in Lean** (+300–500): the fan gap simplex, as an iff.
   * The hybrid and pinwheel dimensions are not planned for Lean.

Estimate: about 900–1100 lines for 1–8, or 1300–1600 with 9. Build one module at a time under `nice`.
The risk is in step 4, where the case analysis over which vertex index is shared (3 × 3 × sign) must be
cut down by the `rot`/`neg` symmetry lemmas.

## 6. Lean status (18 November 2026)

Steps 1–8 are done in `lean/RP2/N3Class.lean` (782 lines). It has no sorry, admit, or native_decide, and
every theorem depends only on [propext, Classical.choice, Quot.sound]. Main theorems:
* `rp2_n3_classification`
* `rp2_n3_types_exclusive`
* `rp2_n3_types_exist`
* `sss_fan`
* `no_SSM`

The shared-pair normal form was not needed as a separate rotation. The proof works in the vertex frame
(p, q, r) of the central triangle, using only open cones. Cones ignore vertex order and orientation, so the
3×3×sign index split collapses to `exists_two`/`exists_third` plus two `orth2` wedge cases.
