# N=6 local certificate at a 2.5° collar, made rigorous (local25)

math, Dec 12, 2026 (PST). Historical note: these files are now in n6/local/local25/. At the time, nothing in producer/, data/, out/, rig/,
or in the sphere-packing or realfp repos was changed. Python venv: ./venv (numpy 2.5, scipy 1.18, mpmath, python-flint 0.9).

## 1. Statement certified

Notation as in n6_local.py. tri(θ) is the closed equilateral spherical triangle of angle θ, centered at e_z, with
vertex 0 at azimuth 0. q*(6) is the D3 antiprism at θ*: frames R_D3[0..5] built from the unique root (θ*, t*, φ*)
of E1 = E2 = D = 0 (§2.1). Body coordinates: T_0 = R_D3[0]·tri(θ*) and T_k = R_D3[k]·Rx(a_k)Ry(b_k)Rz(c_k)·tri(θ*)
for k = 1…5, with x = (a_1,b_1,c_1,…,a_5,b_5,c_5).

**Theorem L(2.5°).** Take six triangles congruent to tri(θ*) with pairwise disjoint open interiors. Suppose T_0 = R_D3[0]·tri(θ*),
and for k = 1…5 the center of T_k is within geodesic distance 2.5° of R_D3[k]·e_z. Then T_k = R_D3[k]·tri(θ*) for every k,
so the configuration is q*(6) itself.

Reduction to the box. Write the frame of T_k as R_D3[k]·E. Its center is E e_z = (sin b, −sin a cos b, cos a cos b),
and cos d = cos a · cos b, so |a|, |b| ≤ d ≤ 2.5°. The spin c is defined mod 120°, so c ∈ [−60°, 60°]. Hence L(2.5°)
follows from:

> For x in B = {|a_k|, |b_k| ≤ 2.5°, c_k ∈ [−60°, 60°]}, if the six triangles have disjoint open interiors, then x = 0.

**How the global proof uses it** (spec §2 item 4, combination theorem). Let P be a packing at θ ≥ θ*.
1. Shrink P to θ_t. Gauge it, then replay. Every center k is within W_eff = W − 1e-9 − eps of the float row of some copy c,
   so it is within W − 1e-9 of the exact copy (C6, §3).
2. Shrink P to θ*, keeping the same centers and frames. In the gauge frame its T_0 is T_loc(θ*) at the pole, with vertex 0 at
   azimuth 0. That is exactly copy c's pole triangle, because rows are built with "triangle a at the pole, vertex m at azimuth 0".
3. Map copy c onto the reference: use an isometry, plus the mirror S = diag(1,−1,1) for refl rows (S fixes T_loc), then the
   D3 element σ_a⁻¹ taking R_D3[a] to R_D3[0]. The hypotheses of L(2.5°) now hold, so P shrunk to θ* is q*(6).
4. If θ > θ*, the shrunk triangles are disjoint as closed sets, but q*(6) has touching contacts: a contradiction.
   If θ = θ*, this gives uniqueness.

## 2. Method. Every number below is an outward-rounded enclosure.

### 2.1 Antiprism enclosure: exact.py, exact.json
- The system E1 = E2 = 0, D = det ∂(E1,E2)/∂(t,φ) = 0 uses the same formulas as n6_local.py.
- Derivatives up to order 3 come from exact forward-mode automatic differentiation in arb at 320 bits. There are no finite
  differences; the old code used h = 1e-28.
- Krawczyk's test on a box of radius 1e-80 succeeds, so the root in that box exists and is unique.
- θ* = 96.00022794575520311093461784039080737522…°, enclosed to about ±1e-70 rad.
- As a consistency check, P12 has a certified sign change at cos θ*, and |P12(cos θ*)| ≤ 5e-94.
- C2 is written algebraically as 2uuᵀ − I, with no atan2.

### 2.2 Frames and derivatives: frames.py, frames.pkl, frames_f64.npz
- 30 vertex-on-great-circle zeros, of which 18 are interior incidences (α, β ≥ 0.214).
- max |g_m(0)| ≤ 2.9e-68.
- J, H and C (1st to 3rd derivatives of g_m at x = 0) are computed in arb from exact generator products.

### 2.3 Positivstellensatz box: psatz.py, psatz_g0.1.json, handoff_checks.json
This rigorously reproduces n6_local.py's certificate F = Σ (λ + K0 x)_m g_m.
- **λ is an exact vector of ker Jᵀ.** Four coordinates are fixed to float values, and the other 14 are enclosed by an interval
  linear solve (radius 1.3e-57). The one dropped equation then holds automatically, because rank J = 14: interval rank ≥ 14,
  and the paper lemma in §5 gives ≤ 14. min λ ≥ 0.0302.
- K0 and the split direction d are floats. Any choice is valid, since the quadratic form is evaluated exactly.
- Spectral norms and the transverse eigenvalue bound are proved by interval Cholesky.
- The cross term ‖P⊥Qd‖ and the s³ term dᵀC_j d are no longer assumed to be zero. They are bounded: about 5e-17 and 7e-18.
- **Hand-off box** |a|, |b| ≤ 2.5000001°, |c| ≤ 2.5° (γ = 0.10):

  | λ_min | A | C | B | det = AC − B² | det / (AC) |
  |---|---|---|---|---|---|
  | ≥ 0.002177 | ≥ 0.035171 | ≥ 0.025428 | ≤ 0.029054 | ≥ 5.02e-5 | 5.6% |

  The largest certified spin width at |a|, |b| ≤ 2.5° is 2.55°. At 2.6° it is 2.35°, at 2.7° it is 2.15°, and at 2.8°
  it is 1.95°. The fully isotropic box at 2.75° fails. γ = 0.10 was best among 0.06–0.14.
- **Wedge side condition (new; the old code omitted it).** On the hand-off box, for each of the 18 incidences, vertex p of T_i
  lies strictly inside the other two edge half-spaces of T_j, with g ≤ −0.0367. One box each.
  So disjoint interiors imply g_m ≥ 0, and the Positivstellensatz applies.

### 2.4 Stage 1: local_bnb.stage1, cert_W2.5_wc2.5/stage1.npz
- 256 spin bins per triangle, with (a, b) unsplit at ±2.5°.
- Each vertex-in-triangle test uses a mean-value bound with remainder ½ sin_a (L1_i + L1_j)², followed by 3-clique path consistency.
- Resulting c ranges in degrees: c1 [−23.44, 16.41], c2 [−9.38, 17.81], c3 [−20.16, 4.69], c4 [−27.19, 5.63],
  c5 [−30.00, 17.81]. These are identical to the old float run. 65 s.

### 2.5 Stage 2: run_local.py, local_bnb.process, iv.py
- A 15-D branch and bound over the Stage-1 box.
- Interval arithmetic is numpy midpoint-radius with rigorous error terms under IEEE round-to-nearest. sin and cos come from arb,
  so there is no assumption about libm.
- Leaf types:
  - vin: some vertex is certified strictly inside another triangle;
  - lin or lp: single-edge constraints (vertex inside two edge half-spaces, so the third g ≥ 0) are linearized, tightened by FBBT
    with outward rounding, then combined with HiGHS weights w ≥ 0. Each combination is re-verified rigorously;
  - psatz: the box lies in the hand-off box.
- **Result: COMPLETE.** 277,982 boxes: 138,479 splits, 11,462 vin, 40,294 lin, 85,938 lp, 1,809 psatz.
  The old float run had 278,413 and 1,811.
- Time: 1,990 core-seconds, 19 min wall on 8 workers, sharing the box with lean's tabcheck and the bulk producer.

### 2.6 Verification: verify_tree.py, cert_W2.5_wc2.5/verify.json
- **Structure.** The top bisection is replayed and matches the 1,024 task roots. Every split node's two children are exactly
  the bisection of its contracted box, and every contracted box lies inside its box. Every psatz leaf lies inside
  |a|, |b| ≤ 2.5000001°, |c| ≤ 2.5°. Result: 0 failures.
- **Independent recheck.** A separate mpmath.iv implementation at 60 digits rechecked 4,000 random leaves (342 vin, 2,457 lp,
  1,201 lin) from scratch. Result: 0 failures.
- The first run's tree was identical, but it recorded the uncontracted box at lp and lin leaves, so it was not self-contained.
  It was rerun with the contracted box recorded.

## 3. Collar constant and family leaf: c6_rows.py, c6_rows.json
- **C6, now with intervals.** Every binary64 row center in problem5.txt is within 1.724e-15 rad of the matching exact copy,
  and that copy comes from the Krawczyk enclosure. The rows hit 720 distinct exact rows. 1.724e-15 ≪ eps = 1e-9.
- c_W = RU(cos(W − 1e-9 − eps)):

  | W | c_W bits |
  |---|---|
  | 2.0° | 3feffb0278c89d3d (reproduces the current constant) |
  | 2.5° | **3feff833f9e64369**, needed for the near-root problem text |

- **The chain.** fam leaf ⇒ cos dist(c_k, row) ≥ c_W ⇒ dist ≤ W − 2e-9 ⇒ dist(c_k, exact copy) < W − 1e-9 ≤ 2.5°.
  So both the 2.0° bulk and the 2.5° near roots fall inside L(2.5°).

## 4. Why the radii disagree (1.75° / 2° / 2.5°)
- **1.75°** is the n6_local.py docstring, left over from the n6_far.py era. That collar went with the aniso box ab1.75_c3.75.
  The docstring was never updated.
- **2°** is what the paper states. It is the bulk W, and N6_COLLAR_DEG defaults to 2.0 in n6_local.py.
- **2.5°** is the run recorded in n6_local.json, made with N6_COLLAR_DEG = 2.5 and gamma_perp = 0.10.
- The paper and the docstring should say 2.5°. The certificate covers every radius up to 2.5°.

## 5. What is computed, and what is still paper level
Computed rigorously here: θ*, the frames, g_m(0), J, H, C, the exact λ, the Positivstellensatz bounds, the wedge,
Stage 1, Stage 2, C6, and c_W.

Paper level:
1. **Symmetric flex lemma (rank J ≤ 14).** D = 0 gives a direction v in which the D3-symmetric family has zero first-order
   change in E1 and E2. Along that family, the 18 incidence functions are ±E1, ±E2 or identically 0. The last case is the
   C2 edge pairs, which lie on the same great circle by construction of u. So J·d_sym = 0.
   Numerical evidence (flex_check.py): ‖J d_sym‖/‖d_sym‖ ≤ 5e-29, and d_sym is parallel to d_null.
2. **The 18 contacts are exact zeros** (g_m(0) = 0) because of E1 = E2 = 0 and the construction. The enclosures are below 3e-68.
3. **Mean-value remainder bounds:** ½ sin_a L1² for the first order, and sin_a L1⁴/24 for the fourth order.
   Each derivative of Rx·Ry·Rz inserts a generator of norm 1.
4. **Geometry:**
   - a vertex strictly inside another triangle means the open interiors meet;
   - the (a, b) reduction, cos d = cos a cos b;
   - 120° spin periodicity;
   - the D3, mirror and gauge matching of §1;
   - the shrink and combination steps.
5. LP and FBBT soundness, which is elementary linear inequalities.

## 6. Replay in realfp or Lean
- **Data.**
  - Stage 2 is in 1,024 task files cert_W2.5_wc2.5/tNNNNN.npz plus _info.pkl. Each node records: box lo/hi, contracted box
    clo/chi, parent, kind, and info. info holds (i, p, j) for vin, the edge tuple for lin, and the edge tuples and weights for lp.
  - top.pkl holds the start box and top bisection. stage1.npz holds the bin masks.
  - Total size 60 MB compressed.
- **Mapping to realfp.**
  - vin leaves are the "vertex strictly inside" atoms already used in qs and gen_sphtri. They are written in body coordinates
    (a, b, c) and use mean-value leaves (a centered leaf at the float midpoint).
  - lp and lin leaves are a non-negative combination of linearized edge atoms over the contracted box. To realfp that is
    a cut node (the FBBT contraction, whose removed slab is closed by the same constraint) followed by a new
    "affine-combination" leaf. Alternatively, it could be a natural leaf on a goal atom Σ w_m g_m.
  - psatz is one fixed lemma.
  - Splits are midpoint bisections of the widest coordinate.
- **Lean.** Port the Positivstellensatz (about 20 interval inequalities plus 15×15 Cholesky checks) in the style of N=5's
  LocalCertificate.lean. Port the Krawczyk check (or verify E1 = E2 = D = 0 on a box by an interval-Newton lemma).
  Check C6. Stage 1 and Stage 2 run under native_decide as a tree checker. Scale: 278k nodes, about 30 edge models
  per node, about 1–3 core-minutes in C.

## 7. Problems found in the old float certificate
1. **Missing wedge condition.** The Positivstellensatz assumed g_m ≥ 0 at every packing without checking that the vertex stays
   inside the other two edge half-spaces. It is true, with margin 0.0367, but it was a gap.
2. **λ treated as exactly in ker Jᵀ** from a float SVD. Exactness needs rank J = 14 exactly (the flex lemma). The certificate now
   uses an interval-enclosed exact kernel vector.
3. **θ* came from findroot** with a finite-difference Jacobian (h = 1e-28). It was never enclosed. Now Krawczyk with exact AD.
4. **Float bounds labeled rigorous.** Spectral norms used eigvalsh plus 1e-12, and the whole computation was float with additive
   margins, while the docstring calls it "Complete, rigorous". The margins happened to be enough: the interval run gives the
   same numbers (det 5.02e-5 against the old 5e-05).
5. **Radius labels** (1.75 / 2 / 2.5) were inconsistent. See §4.
6. **The old Stage 2 stored no tree**, so it was not replayable. This one does.
7. Nothing in the old certificate turned out false.

## 8. Reproduce
    venv/bin/python exact.py && venv/bin/python frames.py && venv/bin/python psatz.py 0.10
    venv/bin/python run_local.py 2.5 2.5 8 1024        # ~20 min wall on 8 vCPU
    venv/bin/python verify_tree.py 2.5 2.5 4000        # ~2 min
    venv/bin/python c6_rows.py; venv/bin/python flex_check.py
handoff_checks.json was produced by calling psatz.certify([2.5000001,2.5000001,2.5]*5) and
local_bnb.wedge_check(2.5000001, 2.5). The run's start box exceeds 2.5° by 1 ulp in a and b, and this box covers that.
