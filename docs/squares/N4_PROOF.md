# N=4 congruent spherical squares: status (R* ≤ R_opt < R*+0.01 rad proved, see docs/squares/N4_THEOREM.md; exact optimality open)

> **Status in this repository.** This is a development log, not a current
> theorem statement. Some early exploration scripts named here were not imported
> into this repository; scripts and results that are in-tree live under
> `programs/squares/` and `results/squares/`. Machine names, PIDs, and mid-run
> comments are historical. See `docs/squares/N4_THEOREM.md` for the near-optimality
> claim, and `manuscripts/squares.md` for the manuscript status (interval search
> finished; exact $N=4$ optimality open). The current certified collar in
> `results/squares/n4_local_iv.json` is `rho_w = 0.016169038107441098`.

**Candidate (locked):** R* = arctan(√(1+√5)), i.e. cos²R* = √5−2 (≈ 60.9306251163°). The numerical optimum matches this to 1e-13°.
The side satisfies cos(side) = √5−2 (≈ 76.3454152540°). Density ≈ 0.8482823917.
Symmetry group is D2 (Klein four-group, rotations only). The centers form a disphenoid with pair distances 103.6546° (×2) and 112.4555° (×4), so the configuration is not tetrahedral.
Contacts: every pair touches edge to edge, giving 24 active vertex-on-separating-plane constraints in total.
- Pairs (0,2) and (1,3) share a full edge.
- The other four pairs have edges on a common great circle that only partly overlap (the vertices are offset by 24.518°).
- The 16 edges lie on 10 distinct great circles.
- The programs/squares/sq.py SAT energy is exactly 0. The earlier nonsense shrink results come from the knife-edge: SAT rounding gives energy ~1e-33 > 0.
  Use a tolerance such as 1e-20.

**Analytic shortcuts, all of which fail:**
- Inscribed caps plus Tammes N=4 give R ≤ arctan 2 ≈ 63.435°.
- The area bound gives R ≤ 65.530°.
- Both bounds sit above R*.

**Local certificate (`n4_local.py` → `n4_certificate.json`):**
- Lifted variables: z = (θ,φ,ψ for each square; R; a 2-D tangent chart of each pair's separating-plane normal), 25 variables.
- Results:
  - KKT holds with all 24 multipliers > 0 (λ_min = 0.0192, residual 3e-9).
  - Rank of the active Jacobian = 21, so the kernel is 4-dimensional: 3 SO(3) gauge directions plus one flex direction with dR = 0.
  - The Lagrangian Hessian on the kernel has eigenvalues {−0.05639, 0, 0, 0}, stable for h = 1e-3 to 1e-4.
- Conclusion: the second-order sufficient condition (SOSC) holds. The candidate is a strict local maximum modulo rotations; R decreases quadratically along the flex and linearly in every other direction.
- These are floating-point checks with finite differences. They are not yet interval-certified.
- Numerical collar evidence: from random perturbations of all 12 angles with σ = 0.001 to 0.2 rad, SLSQP returned to R* in 100/100 trials, with no gain beyond 2e-13°. At σ = 0.3 rad it returned in 18/20 trials, and the other 2 went to lower optima. A rigorous collar is TODO and needs an interval bound on the third-order remainder along the flex.

**Global evidence:** sq3 found 60.93063 once in 400 starts; the next-best value was 60.0. A further 1000-start run is in progress (`n4_multistart.py`, seed 11, niced, single thread, so the N=6 run is not slowed).
The low hit rate means a global branch-and-bound (`programs/squares/n4_far.py`) is needed for a proof. It is not started yet: it needs the interval collar first, and the box's 8 cores are currently fully used by the N=6 run.

## Update (collar + far search)
- **Flex profile** (`n4_flex.py` → `n4_flex_profile.json`): pin square 0, fix the flex coordinate t (unit vector in angle space),
  and maximise R over everything else. The result is R(t) − R* = −0.01368·t² (rad), with the ratio stable within 2% for |t| up to 0.2 rad.
  So the quadratic model holds out to 0.2 rad along the flex: a numerical collar of 0.2 rad, matching the earlier perturbation probe.
  It is NOT interval-certified. A rigorous version would need an interval bound on the third-order remainder; that is TODO.
- **Far search** (`programs/squares/n4_far.py`) is a sound branch-and-bound.
  - Squares are tested at circumradius R* + η, with square 0 pinned and its symmetries quotiented out (φ₁ ∈ [0, π/4]).
  - A box is pruned when two squares are certified to overlap. Each square contains the cap of radius ρ(p) around each of 193 sample points p.
    A box's motion moves each point by at most the sum of the box's three half-widths.
    I spot-checked soundness against the programs/squares/sq.py SAT test: 0 disagreements in 3000 random pairs.
  - Zero survivors would prove R_opt < R* + η globally (ε-optimality), with no collar needed.
  - Exact optimality then needs η driven down to the collar scale, plus the collar exclusion (hook `COLLAR`, not wired yet).
  - The run is on cyber1 with η = 0.01 rad, 30 workers, 16384 chunks, checkpoint file `n4_far_ckpt_eta0.01.json`.

## Update 2: far-search status (stalled; pruning too weak)
- **v1 (sampled caps) stalled structurally.** A fixed grid of sample points cannot certify thin overlaps between squares.
  It finished 7978 of 16384 chunks with 0 survivors (29.5M nodes). Those finished chunks are sound and are kept in the checkpoint (copy: `n4_far_ckpt_eta0.01.oldmethod.json`).
- **v2 (commit 53190a4)** replaces it with a Chebyshev-point certificate.
  - It looks for a common interior point p whose signed distance to all 8 edge circles exceeds the box motion bound.
  - Candidate points: points equidistant from 3 of the edge circles, pairwise bisectors, the edge normals, and the two centers.
  - Checked against SAT on 5000 random pairs: 0 unsound results. It detects every SAT overlap except exact touches (depth ~1e-17).
  - Cost is about 0.14 ms per pair test, about 1000 nodes/s per core.
- **v2 is still too slow.** Hard chunks need more than 1.5M nodes each: none of the first 30 finished in 25 minutes on 30 cores.
  - Projection: about 8400 remaining chunks at roughly 1 hour each on 30 cores is about 10 days, and with MAXNODES = 3e6 many chunks will end as explicit (unresolved) survivors.
  - Cause: the motion bound is the sum of the three half-widths across 9 dimensions. At survivor box centers the overlaps are 0.17–0.4 rad, about the same as that bound.
- **Next idea, not done:** stronger pruning.
  - Decompose by pair: precompute the feasible region of pair (0,k) in 3D, and use relative-pose 3D tables for pairs (k,l).
  - Branch only on the poses compatible with those pair tables, with one contact-graph case per pattern.
  - Use a tighter motion bound: rotating by φ moves a point by φ·|p_xy|, and rotating by ψ moves it by ψ·sin(dist).

## Update 3: redesign (`programs/squares/n4_bb.py`, commit a38d8d7)
- **Old 9-D probe killed on cyber1:** PID 1717928 and its 30 workers. The earlier run, PID 1698444, was already dead.
- **New gauge:** square 0's center is at the north pole, and square 1's center is on the meridian φ = 0. WLOG (0,1) is a closest pair of centers.
  The mirror symmetry gives φ₂ ∈ [0, π].
- **Center reductions** (sound):
  1. Every center distance d_ij ≥ 2r (inscribed caps).
  2. d01 ≤ arccos(−1/3) (Tammes N=4).
  3. Every d_ij ≥ d01 (closest-pair WLOG).

  Together these confine the centers to a near-tetrahedral sliver: distances between 2r = 103.65° and 109.47°.
- **Per-axis motion bounds:** a change in θ or φ moves points by at most the half-width; a change in spin moves them by at most the half-width × sin R.
  Bounds are only added within one square's own frame.
- **Pair test:** the Chebyshev common-interior-point certificate, applied only to pairs whose centers are within 2R.
- **Unit tests** (`n4_bb_test.py`, log in `n4_bb_test.log`), all pass:
  - All 8 in-domain images of the candidate are feasible (SAT depth 2e-17 at R* − 1e-4).
  - 0 of 800 boxes containing a feasible point were pruned.
  - 51 boxes were pruned at random, and 510 samples inside them were all infeasible.
- **Results:**
  - η = 0.05 (cyber1): the cap and Tammes bounds alone kill all 1024 chunks; this just reproduces the cap bound.
  - η = 0.02 (box probe, single niced process): 472 of 1024 chunks done, 0 survivors.
    It then sat on hard chunks near the candidate for more than 10 minutes and I stopped it. Its checkpoint `n4_bb_ckpt_eta0.02.json` is kept for resuming.
  - The full η = 0.02 run and the step down to 0.01 are deferred: cyber1 went offline mid-session.
- **Not yet implemented:**
  - Precomputed pair tables in 3-D relative-pose coordinates (d, α_i, α_j). The plan is to precompute Chebyshev margins on a grid and look them up with slack.
    With resolution g, the slack floor is about g + w, so η ≈ 0.01 needs g ≲ 0.1°.
  - The contact-graph case split.
- **Global optimality is still open.**

## Update 4 — pair tables + contact-graph split (programs/squares/n4_pair.py, programs/squares/n4_bb.py)
- `n4_pair.PairTable`: lazy cached grid (0.05° in center distance, 0.1° in spins mod 90°) of overlap margin (Chebyshev common-interior depth) and SAT separation gap; grid offsets are added to the motion budgets, so verdicts are sound. Degenerate poses → undecided.
- `n4_bb.dies`: table → Chebyshev → separation; undecided pairs form the contact graph; `split` only bisects variables of squares in undecided pairs. Boxes with no undecided pair are reported as FEASIBLE survivors (never dropped).
- Tests (n4_bb_test.py): 0/800 feasible-containing boxes pruned; 0 feasible samples in pruned boxes; pair table 1500 poses, 658 overlap verdicts, 0 violations on perturbed SAT checks; rel_pose/canon_frames consistent.
- Status unchanged: LOCAL (numerical); global B&B at η=0.02/0.01 pending on cyber1.

## Launch plan (cyber1, pending connectivity)
```
cd the development tree && git pull                      # need >= 82e4173
tasklist | findstr python                       # confirm no n4_far / n4_bb leftovers
cd sphere-squares
start /low python programs/squares/n4_bb.py 0.02 <ncores-1>  > n4_bb_eta0.02.log 2>&1
# after 0.02 finishes with 0 survivors:
start /low python programs/squares/n4_bb.py 0.01 <ncores-1>  > n4_bb_eta0.01.log 2>&1
```
Checkpoints: n4_bb_ckpt_eta*.json (resumable); results: n4_bb_result_eta*.json.
Status 2026-10-30 00:05 AKST: cyber1/vaio/proart offline; box saturated by N=6 θ* (load ~11/8), so no N=4 compute run.

## Launch (2026-10-30 03:03 PDT, cyber1)
cyber1 pulled to b0e8cc5; no leftover python. `python -u programs/squares/n4_bb.py 0.02 31` (BelowNormal), PID 50848, 31 workers, 4096 chunks (1024 pre-done in existing checkpoint).
03:14 PDT: 3268/4096 chunks, 43.2M nodes, 209 survivors (none FEASIBLE: all MINW/node-cap boxes, ~0.05 rad wide), contact graph mostly {01,02,03,12,13,23}. Survivors will need a refinement pass (smaller MINW / larger MAXNODES) before η=0.02 can be claimed; η=0.01 waits on that.

### Monitoring 2026-10-30 ~03:30 (cyber1)
- 3292/4096 chunks, 44.8M nodes, 209 survivors (0 FEASIBLE). Easy chunks finished in the first ~2 min; the remaining 804 are hard.
- Throughput benchmark on one hard chunk: ~330 nodes/s/worker. At MAXNODES=5e6 a capped chunk takes ~4 h, so the remaining 804 chunks on 31 workers could take ~1-4 days in the worst case.
- Hard regions are NOT the candidate: none of the 804 todo chunks contains a gauge image of the candidate (images lie just outside the eta-domain since d=2r(R*)<2r(R*+eta)); only 15 are within 0.5 rad. The 209 survivors (median width 0.32 rad) have median distance 0.55 rad from the nearest image.
  => the bottleneck is pruning power far from the optimum (5-6 undecided pairs), not the local collar.
- Added n4_bb_surv.py (survivor re-run pass, larger MAXNODES) and n4_gauge_images.json.

## Update 5 — strengthened pruning (commits 0ba9c08, bfcbbc1)
- Old eta=0.02 run killed 03:3x PDT (PID 50848 + 31 workers); checkpoint/log kept (also copied to *.v1.*).
- `motions`: tight center/vertex displacement bounds: an Rz(dphi) moves a point of colatitude a by <= |dphi| sin a, so
  phi-contributions are scaled by max sin over the center colatitude interval (centers) or [theta_lo-R, theta_hi+R] (vertices).
- `pair_refine` (pair-local refinement / sub-box "corner" certificate): an undecided pair (i,j) depends only on the variables
  of squares i,j; bisect just those (depth PDEPTH=4, <=16 leaves) and test each leaf (center cap, pair table, Chebyshev,
  separation).  All leaves overlap => box killed ('pairref'); all leaves free => pair dropped from the contact graph.
  Sound because leaves cover the box's projection onto the pair's variables.
- Tests (run on cyber1, n4_bb_test_cyber1.log): previous tests all pass; motions: 0 excess over 8000 sampled configs;
  pair_refine: 184 overlap / 79 free / 37 undecided verdicts, 0 SAT violations over 30 samples each.
- Hard chunk 3200: old code >20k nodes and still 9 capped survivors; new code resolves it fully (40,865 nodes, 0 survivors, ~8 min).
- Restart 03:46 PDT on cyber1: PID 51668, 31 workers BelowNormal, log n4_bb_eta0.02.v2.log, resuming from checkpoint.
  03:58: 3531/4096 chunks, +239 chunks in 12 min, 0 new survivors (209 legacy capped survivors from the v1 code remain), ETA ~30 min.
  Next: re-run the 209 legacy survivors with n4_bb_surv.py (new pruning), then eta=0.01.
- 04:30 PDT: main v2 run 4081/4096 chunks (15 hard tail chunks left, ~1 per 10-15 min), 45.6M nodes, still only the 209 legacy survivors.
  Survivor pass 1 started 04:20 on the idle cores: `MAXNODES=300000 python n4_bb_surv.py 0.02 15 3` (PID 77024, BelowNormal),
  209 legacy boxes pre-split x8 -> 1672 boxes; 176/1672 done, 0 survivors so far, ETA ~1 h.
- 04:45 PDT: main v2 (PID 51668) made no progress for ~30 min on its last 15 chunks (each could take ~17 h before hitting
  MAXNODES=5e6 at ~80 nodes/s/worker); stopped it (checkpoint intact: 4081 done, 45.6M nodes, 209 legacy survivors).
  The 15 undone chunks are processed by `TAIL=1 MAXNODES=300000 python n4_bb_surv.py 0.02 16 4` (PID 60924; 15 chunks
  pre-split x16 -> 240 boxes; output n4_bb_surv_eta0.02_tail.json). Survivor pass 1 (PID 77024) untouched.
- 04:58: tail 20/240 boxes, 0 unresolved, ETA ~1.8 h; pass1 322/1672, 0 unresolved, ETA ~2.6 h.
- 06:28 PDT: tail 167/240 (2.20M nodes), pass1 763/1672 (2.75M nodes); both 0 unresolved, both healthy. Note: n4_bb_surv.py writes results only at the end (no mid-run checkpoint).
- 08:03 PDT: survivor pass 1 done: 1672 boxes, 6.92M nodes, 20 unresolved (node-cap 300k).
- 08:13 PDT: pass 2 (MAXNODES=1e6, pre-split x16 -> 320 boxes, PID 160836, checkpointed code) done in 251 s: 155,816 nodes, **0 unresolved**.
  => all 209 legacy survivors of the main checkpoint are resolved.
- ~08:40 PDT: tail 239/240 boxes, 6.43M nodes, 16 unresolved so far; last box running (cap 300k, <= ~1 h). Its survivors go to
  a follow-up pass: `SRC=n4_bb_surv_eta0.02_tail.json PASSNAME=tail2 MAXNODES=1000000 python n4_bb_surv.py 0.02 31 4`.
- 08:59 PDT: tail done: 240 boxes, 6.73M nodes, 25 unresolved (n4_bb_surv_eta0.02_tail.json). Follow-up tail2 pass not yet launched: cyber1 became unreachable right after (intermittent through ~09:30).
- 09:23 PDT: tail2 launched on cyber1 (PID 209380, 31 workers, MAXNODES=1e6, 25 boxes x16 = 400; resumed 205 boxes from a checkpoint left by an earlier launch attempt). 09:25: 369/400, 0 unresolved. cyber1 unreachable again from ~09:26 (through ~10:05).

## Milestone — eta = 0.02 globally excluded (0 unresolved), 2026-10-30 09:59 PDT
- tail2 (PID 209380): 400/400 boxes, 556,436 nodes, **0 survivors**.  With pass2 (0 survivors) this means every box of the
  eta=0.02 domain is killed: no configuration of 4 congruent squares with R >= R* + 0.02 rad (61.0766 deg) exists.
- Chain: main checkpoint 4081 chunks (45.6M nodes, 209 capped) -> pass1 (6.92M, 20) -> pass2 (0.16M, 0);
  15 tail chunks -> tail (6.73M, 25) -> tail2 (0.56M, 0).  0 FEASIBLE boxes anywhere.
- Caveat: floating-point (not interval) arithmetic. Gap to R* (0.02 rad) to be closed by eta=0.01 run and the local collar.

## eta = 0.01 run (cyber1)
- Launched 10:29 PDT: PID 49744, `python -u programs/squares/n4_bb.py 0.01 31` BelowNormal, log n4_bb_eta0.01.log, ckpt n4_bb_ckpt_eta0.01.json (fresh, 4096 chunks).
- 10:45: 3236/4096 chunks, 0.37M nodes, 0 survivors. Hard chunks ~6-7/min => remaining 860 ~2+ h (tail may stall -> TAIL mode).

## Milestone - eta = 0.01 globally excluded (0 unresolved), 2026-10-31 16:28 PDT
- Result: R_opt < R* + 0.01 rad (61.5036 deg; R* = arctan sqrt(1+sqrt5) ~ 60.9306 deg). No configuration of 4 congruent spherical squares with R >= R* + 0.01 rad exists.
- Floating-point B&B, NOT interval-certified.
- Runs (cyber1, BelowNormal): programs/squares/n4_bb.py 0.01 main 4078/4096 chunks, 4,969,614 nodes, 0 survivors (n4_bb_ckpt_eta0.01.json);
  TAIL pass for the last 18 chunks (288 boxes, MAXNODES=3e5): 31.50M nodes, 683 left (n4_bb_surv_eta0.01_tail.json);
  tail2 (683 -> 5464 boxes, MAXNODES=1e6): 39.60M nodes, 15 left (n4_bb_surv_eta0.01_tail2.json);
  tail3 (15 -> 120 boxes, MAXNODES=3e6): 0.12M nodes, 0 left. 0 FEASIBLE boxes at any stage; no box dropped.
- Remaining gap to exact optimality: 0.01 rad collar around R* (local certificate to be made rigorous).

## Local interval certificate (step 1 of the rigorous proof), `programs/squares/n4_local_iv.py` → `results/squares/n4_local_iv.json`

**Statement.** Use the gauge where square 0 is in its exact candidate pose. Let ω_q (q=1,2,3) be the exp-map rotation vectors taking candidate square q to the actual square q. Choose the smallest of the 4 C4 choices, and take the minimum over the 8 gauge images. If max_q |ω_q| ≤ ρ_ω = 5.32e-4 rad (0.0305°), then no packing exists with R* < R ≤ R* + 1e-6. By the shrink argument (packability is monotone in R), any packing with R > R* that lies in U yields one with R ∈ (R*, R*+1e-6] that still lies in U, so U contains no packing with R > R*.

**Proof ingredients** (all checked by interval arithmetic at 120 bits unless noted):
1. Exact multipliers. λ ∈ K = Q(√2,√τ); free indices 19, 22, 23 are set to rational values; Jᵀλ = −e_R holds exactly; min λ = 0.019764.
2. Augmented function F(z) = r + Σ_k (λ_k − (Kz)_k) g_k(z), with K = 0.3·G. G is the linearisation of the 24 active contacts. The chart z ∈ R²² consists of ω1..3, r and the tangent normal coordinates (a_p, b_p). Λ_k > 0 on |z| ≤ Z.
3. Taylor decomposition F = Q2 + C3 + Rem4, splitting z = s·d + y with d the top eigenvector:
   - flex curvature μ0 = 0.0059694 (that is, −dᵀSd);
   - complement curvature μ1 ≥ 0.027796, verified by interval Cholesky;
   - cross term ε ≤ 8.3e-16;
   - cubic bounds |T(ddd)| ≤ 1.68e-5, |T(dd·)| ≤ 0.01317, ‖T(d··)‖_F ≤ 0.07082, ‖T‖_F ≤ 0.70008;
   - Rem4 uses the Leibniz bound along rays, using the exp-map structure: |g^(j)| ≤ |N|m^j + j|ν|m^(j−1).
4. F(z) < 0 for 0 < |z| ≤ Z = 0.017145, checked on 2000 angular intervals. Since r ≤ F(z), a feasible z with r > 0 is impossible.
5. Normal-localisation lemma. For each pair, every separating unit normal n satisfies |sin∠(n, ±n̂*)| ≤ δ/γ_p, where δ is the maximum vertex displacement (≤ |ω| + r) and γ_p ∈ {0.212, 0.618} is the pinning constant of the 4 active points on their great circle. The sign −n̂* is excluded by the inactive margin 0.7639. This gives |z| ≤ Z whenever max|ω_q| ≤ ρ_ω.

**Caveats.**
- The collar is small, 0.03°. Most of the loss is in the normal lemma, through the factor |n*|/min(|t1|,|t2|). A per-block weighted ball (instead of a Euclidean ball) should enlarge it by about 10×; this is left for later.
- γ_p is computed on a grid of 20000 points with Lipschitz slack, using floats at interval midpoints.
- **Far search not done.** It must cover the complement of U at R = R* exactly, with the same gauge and labelling convention. Do not launch it until it has been planned.

### Collar enlargement (supersedes ρ = 5.32e-4 above)
New result: **ρ_ω = 1.891e-3 rad (0.1084°)**, a gain of 3.55×. The run is `python3 programs/squares/n4_local_iv.py lam_lp.npy 0.4 100`, and its output is `results/squares/n4_local_iv.json`.

Changes:
1. **Weighted chart.** Set z̃ = Wz, where W = 1 on ω, w_r = 100 on r, and β|t_i|/|n*| on the normal coordinates (a_p, b_p), with β = 0.4. In these units |(z̃_a, z̃_b)| = β·tan∠(n, n̂*). This removes the |n*|/min|t| loss. The scan over β gave ρ = 5.2e-4, 8.4e-4 and 9.7e-4 for β = 0.1, 0.2 and 0.4 with the old remainder. With the new remainder it gave 1.89e-3 at β = 0.4 and 1.85e-3 at β = 0.6.
2. **Sharper normal lemma.** The bound is |sin φ|·γ_p ≤ the maximum vertex displacement, rather than twice it.
3. **Remainder aggregated per square.** The 4th-order bound is A_max·(Z + 4^{1/j}·r̄)^j over squares, using Σ_q|ω_q|² ≤ Z² and Minkowski's inequality in ℓ_j. Previously every one of the 24 contacts was charged the full Z.
4. **γ_p now fully interval-checked.** It uses 4000 arcs with iv cos/sin. The values are γ = 0.21233 for 4 pairs and 0.61803 (= τ) for 2 pairs. The inactive margin is 0.76393 (= 3−√5).

Chart data: Z = 0.008035, μ0 = 4.468e-4 (the flex in weighted units; Gd = 0, so it does not depend on K), μ1 ≥ 0.01592, and min λ = 0.019764.

The **binding constraint** is now the 4th-order remainder against the flex curvature, since rem(Z)/Z² = μ0. Gaining more would need a 4th-derivative bound adapted to the flex direction.

**Mapping to U.** U = {configurations : `collar_distance(V)` ≤ ρ_ω}. The function `collar_distance` in `n4_collar.py` minimises over:
- the configuration or its reflection,
- the choice of gauge square and its C4 vertex labelling,
- the assignment of the other three squares,

and takes the maximum over q of the rotation angle |ω_q|, itself minimised over C4 labellings. Self-tests: the candidate and a rotated, relabeled or mirrored copy all give 0, and square 2 rotated by 3e-4 gives 3e-4. This test is float only. A rigorous far search needs an interval version that can exclude a box only when the box is certified to lie inside U.

### Flex-aware remainder: ρ_ω = 2.951e-3 rad (0.169°), 1.56× over 1.891e-3
The script is `programs/squares/n4_local_iv.py lam_lp.npy 0.7 100`, with β = 0.7. On each angular interval the 4th-order bound is evaluated along the actual direction z = ρ(s·d + y), |y| = q:
- Each contact k is charged its own block sizes: |ω_q| ≤ ρ(|s||d_ωq| + q), and similarly for r and the normal coordinates of pair p.
- |K_k z| ≤ ρ(|s||K_k d| + q‖K_k‖). Here K_k d ≈ 0 because the flex lies in ker G.

The isotropic bound is still used wherever it already suffices. The other changes: the chart radius is Z = 0.020671 and β was re-tuned (β = 0.4 gives 2.713e-3; β = 0.7 gives 2.951e-3).

### Blocker for an η=0 collar-excised far search (not launched)
At R = R* the candidate is feasible. Just outside U the true overlap is only about F ≈ −μ|z|², with μ ∈ [4.5e-4, 1.6e-2] in chart units and |z| ≈ 1e-2. That gives an overlap of about 1e-7 rad or less.

The B&B kills a box only if the overlap exceeds the motion bound, which is about the box width. So the 8-dimensional boundary shell of U, at a radius of about 3e-3, would need boxes about 1e-7 wide. That is roughly (3e-3/1e-7)^8 ≈ 1e36 boxes, far below MINW = 1e-6. A box-only far search at R* exactly cannot close against a collar of this size.

Viable routes:
- (a) A collar of order 0.1 rad, which needs a different local method, e.g. B&B in the chart using interval Taylor bounds on F instead of a single ball.
- (b) A hybrid exclusion: near U, kill boxes with the local certificate's F-bound evaluated on the box (in chart coordinates) instead of with overlap tests. This would make the peel stage use F < 0 directly. For this, ρ has to be large enough that the η=0.01 far search plus a moderate peel covers the rest.

### Hybrid-peel feasibility check (float, Oct 31 2026): not launched
The flex was followed along the true pose flex, i.e. the kernel of the active contact Jacobian, which has no r component. Poses were fixed and the separating planes were LP-optimal. R* − R_max(t) behaves cleanly quadratically: about 0.0263·t², or about 0.17·max|ω|².

| max\|ω\| (rad) | R* − R_max |
|---|---|
| 3.9e-3 (≈ ρ) | 2.6e-6 |
| 0.039 | 2.6e-4 |
| 0.078 | 1.0e-3 |
| 0.157 | 3.9e-3 |
| 0.31 | 1.5e-2 |

Consequences:
- An overlap B&B at R = R* needs box widths of about R* − R_max. To stay within the cost of the existing η = 0.01 machinery, the region handed to the peel stage must extend to about max|ω| ≈ 0.1–0.3 rad along the flex.
- The peel certificate must therefore hold on a region about 30–100× larger than the current ball (ρ = 2.95e-3).
- At that scale the single-ball Taylor certificate does not apply. What is needed is a 9-dimensional pose B&B. In it, the normals are eliminated through a Schur complement (concavity in ν), and each box is bounded with interval second-order data and remainders.
- A naive interval evaluation over the ν-box fails. The ν-box width is about 5|ω| by the pinning lemma, so the |H|w² over-estimate is far larger than the margin μ|ω|².

Note: in the weighted chart with w_r = 100, the top eigenvector of S is essentially the r-axis (d_r ≈ −0.99992), not the pose flex. μ0 = 4.47e-4 is an artefact of the r weighting. Because r ∈ (0, 1e-6] could be treated as a separate parameter, a re-parametrisation would enlarge Z further. The far-search blocker above is unaffected.

### r removed from the chart: ρ_ω = 5.93e-3 rad (0.34°), 2.0× over 2.951e-3
**Statement used.** At R = R* exactly (r = 0), the only packing pose in U is the candidate. The candidate pose itself overlaps for every R > R*: the LP separation at R* + 1e-3 is −9.5e-4. So a packing with R > R* whose pose lies in U would shrink to a second packing pose in U at R*, which is a contradiction.

**Construction.** The r coordinate is therefore deleted from the chart: `NOR=1`, with K having no r column. In the cubic tensor, the r coordinate is decoupled with S_rr = −1. Its real value is 0, so the statement is unchanged.

**Results.**
- The softest direction is now the true pose flex, with μ0 = 0.01323 at β = 0.7.
- β scan: 0.25 → 5.52e-3, **0.4 → 5.93e-3**, 0.55 → 5.83e-3, 0.7 → 5.55e-3, 1.5 → 3.85e-3.
- At β = 0.4, Z = 0.025179.

### Towards a 9-D pose certificate (float prototypes `n4_pose_proto.py`, `n4_pose_proto2.py`)
- **Pointwise test carries no margin.** The pointwise pose LP is −∞, i.e. every pair is infeasible somewhere, at every sampled pose off the candidate. This is the overlap test and gives no margin information.
- **Per-pair multiplier construction.** For each pair, take m(x) ≥ 0 supported on the 4 active contacts, as close as possible to λ, subject to the ν-cancellation T_pᵀ Σ m_k σ_k v_k(x) = 0. Then Ψ(x) = Σ_p n*_p·Σ_k m_k σ_k v_k(x) satisfies Ψ ≥ 0 at any feasible pose. Along the flex, **Ψ = −0.0622·t²**, cleanly, up to max|ω| = 0.3, with the active multipliers staying ≥ 0.0081. So the flex tube can be certified far out by a second-order interval box test on Ψ.
- **Off-flex directions need the overlap test.** In random directions Ψ/|ω|² reaches +0.057, positive in about half of them. Linearised feasibility at r = 0 forces z ∈ ker G (the flex), because λᵀGz = −z_r = 0 and λ > 0. So off-flex poses violate a contact at first order, and the overlap test must handle them.
- **Plan for the η = 0 far search (not launched).** Run one B&B at R*. A box is killed if any of the following holds:
  - (a) the interval Ψ-test certifies Ψ < 0 on it (flex tube);
  - (b) the existing pair-overlap tests succeed;
  - (c) the box is certified inside U0 (ρ = 5.93e-3).
- **Cost estimate.**
  - The flex tube needs boxes of width about |ω|/16, which is only O(10²) boxes along the flex.
  - The generic directions need overlap margin of about c|ω|. Near the inner radius 6e-3 this is comparable to what the η = 0.01 run already resolved at radius about 0.01, which took about 76M nodes in total. The η = 0 run should therefore be within a small multiple of that.
  - This is not yet measured; the next step is a local box-count trial.

**Still to build before launch:**
- an interval Ψ-test, using second-order AD (`n4_interval.py`) and interval positivity of m;
- interval membership in U0;
- the hemisphere exclusion beyond 0.1 rad. The pinning lemma is vacuous for max|ω| > 0.1, so a direct LP or interval check is needed there.

The far search itself is float-only, like η = 0.01; this is a global caveat.

## Box-count trial (float, n4_trial.py), 2026-10-31
ROUT=0.02, H2=0.15, cap 3000 nodes: kills far=860, psi=122, overlap=0, U0=0; **500 boxes reached width <1e-5 without being killed** (41 s).
Conclusion: the hybrid Ψ+overlap+collar far search at R* does NOT close even at ROUT=0.02; there are near-feasible non-flex directions where Ψ≥0 and the overlap LP gives no margin (the r=0 degeneracy). A cyber1 launch is not justified. The interval Ψ, collar-membership and flipped-normal checks are deferred until a test with positive margin off the flex exists.

## Trial v2 (2026-10-31, ~8 PM PDT) — overlap-test bug fix + first-order Farkas kill (ov2)
- BUG found: the old `gap` LP allowed n=0, so gap>=0 always; the overlap test never fired. That alone explains the "stuck at 1e-5" survivors (they sat on the ROUT boundary, gaps exactly 0).
- Fixed gap: n = n* + T nu, |nu|_inf <= NNU=1 (normals within ~54.7 deg; larger angles need the separate flipped/large-normal check).
- New kill `ov2` (float prototype): per pair solve the Farkas LP min a.m + NNU|B^T m|_1 (m>=0, sum m=1) at the box center; then bound m.S(x).n over the box by value + sum_j(|m dS_j n*| + NNU|m dS_j T|_1) h_j + 0.5*C2*NMAX*(h_i^2+h_j^2), C2=1.5. Random check: 0 violations in 300x6x20 samples.
- Results: ROUT=0.01, 15k nodes: ov2 6995, far 480, psi 16, 0 survivors, min width 2.5e-3; ROUT=0.02, 10k nodes: min width 5e-3, 0 survivors. Count now converges (no width-floor survivors).
- [CORRECTED] Node estimate from volfrac slope (6.1e-4 -> 7.3e-4 over 10k nodes at ROUT 0.01): ~1e8 nodes for ROUT 0.01 alone; ROUT 0.1-0.3 >= 1e8-1e9. Not closable. (Earlier optimistic 1e7-1e8 line withdrawn.)

## Trial v3 (2026-10-31, ~8:20 PM PDT)
- Hung trials (ROUT 0.02 stalled at 10k nodes/412 s; ROUT 0.01 at 25k) stopped; logs kept as trial2_0.0{1,2}.log.
- Gauge quotient: already in place. The chart fixes square 0 and uses only rotations of squares 1-3 (12-3 = 9 DOF), so the continuous SO(3) gauge is already removed; only discrete symmetries remain. No further reduction available from gauge.
- Smart split (bisect the coordinate with the largest ov2 gradient contribution instead of the widest): 4000 nodes at ROUT 0.01 gives 1821 ov2 kills vs 1748 plain (~4%). Negligible.
- Full centerd affine / Taylor-model enclosure with LP-piece splitting: not implemented; the ov2 bound is already a centerd first-order form, and the smart-split result suggests per-box tightening alone will not change the (1/kappa)^9 scaling.
- Conclusion: the far search at R* is not closable with the current tests. The recommended alternative is enlarging the certified collar rho (currently 5.93e-3 rad), so the far search starts where first-order overlap margins are large. cyber1 launch not justified.

## Collar enlargement (2026-10-31, ~8:45 PM PDT)
- New: augmentation constant K = c*G is now an env parameter (CM); it had never been scanned. Any K is allowed, so the certificate stays rigorous (120-bit mpmath.iv, exact multipliers, NOR=1).
- Scan at beta=0.4 (rho_w): c=0.1: 5.68e-3; 0.15: 8.49e-3; 0.17: 8.95e-3; 0.18: 9.12e-3; 0.19: 9.26e-3; 0.2: 8.89e-3; 0.22: 8.08e-3; 0.3: 5.93e-3 (old); 0.4: 4.45e-3; 1: 1.78e-3; 3: 5.9e-4.
- Joint (c, beta): (0.18,0.3) 7.75e-3; **(0.18,0.5) 9.73e-3**; (0.19,0.5) 9.29e-3; (0.19,0.6) 9.07e-3; (0.19,0.7) 8.76e-3; (0.2,0.6) 8.62e-3.
- **New certified collar: rho_w = 9.733e-3 rad (0.558 deg), Z = 0.050136** (CM=9/50, beta=0.5). Gain 1.64x over 5.93e-3. Run: `NOR=1 CM=9/50 python3 programs/squares/n4_local_iv.py lam_lp.npy 0.5 1e30 results/squares/n4_local_iv.json`.
- Why 0.1 rad is out of reach with this method: (1) the ball certificate needs the quadratic margin (mu0, mu1) to beat the cubic Taylor term Z*Cb, which caps Z near 0.05; (2) the pose->z map loses about 5x through the normal lemma (|nu| ~ rho/gamma, gamma_min = 0.212). A sharper normal lemma could gain about 2x at most. Reaching 0.1 rad needs a different collar method: a B&B over pose boxes with per-box Taylor/interval certificates, i.e. a near-field search, which runs into the same 9D box-count problem as the far search.
- Far search: RHO0 in n4_trial.py updated to 9.73e-3. Its node count scales roughly with log(ROUT/rho) times (1/kappa)^9, so a 1.6x larger rho does not make it closable (still >=1e8 nodes at ROUT 0.01). Closability would need kappa (margin/enclosure ratio) around 0.3, i.e. ~(1/0.3)^9 = 5e4 boxes per dyadic shell; the current ov2 behaves like kappa ~ 0.1 (~1e9 per shell).

## ov2 tightening (2026-10-31, ~9:50 PM PDT)
- **Proven C2 = 1**: for |u| = 1 and skew A(s) = [W + sD], |d^2/ds^2 exp(A(s))u| <= |D|^2 (Duhamel: second derivative is a double integral of orthogonal factors times D twice, total weight 1). The quadratic term is now 0.5*NM*(h_i^2 + h_j^2), which is conservative because sum m = 1.
- **Adaptive normal range** (ADAPT=1): per box and pair, |nu| <= tan(phi) with sin(phi) = dl/gamma_p (dl = max vertex displacement bound |c_q| + h_q; gamma_p from the normal-pinning lemma in results/squares/n4_local_iv.json) instead of |nu| <= 1. This is valid when sin(phi) < 0.5; otherwise it falls back to 1.
- The linear term was already per-vertex (exact per-contact gradients of S), so no further gain there.
- **Bug note:** the earlier "hung" trials were not hung. The progress print sat after `continue`, so it was skipped whenever the 5000th node was killed. Fixed.
- kappa (largest killable cube half-width / |c|, 40 random centers): ADAPT=0 median 0.21-0.22 (p10 0.13); ADAPT=1 median 0.29-0.38 (p10 0.20-0.24) at r = 0.01, 0.02, 0.05.
- Knuth random-dive tree-size estimates (n4_knuth.py, float, heavy-tailed, so treat as lower-ish estimates):

| ROUT | ADAPT | dives | mean nodes | median |
|---|---|---|---|---|
| 0.01 | 1 | 800 | 2.7e5 | 1.0e3 |
| 0.02 | 1 | 2000 | 4.0e6 (se 2.4e6) | 5.1e2 |
| 0.02 | 0 | 1775 | 9.6e7 (se 7.8e7) | 1.6e4 |
| 0.1 | 1 | 575 | 2.8e7 (se 1.7e7) | 1.6e4 |

- About 25x fewer nodes from the adaptive normal range. ROUT 0.1 is about 3e7 nodes, which is about 13 core-days at about 25 float nodes/s. An interval version would be 10-50x more unless the per-node cost is cut (LP warm starts, analytic gradients). Not closable yet; cyber1 launch not justified.

## Per-node speedup (2026-10-31, ~10:20 PM PDT): n4_fast.py
- Analytic vertex Jacobians: d(Ru)/dw = -[Ru]_x J_l(w), computed once per box and shared by all 6 pairs (was 108 finite-difference verts calls per box). Matches FD to 8e-11.
- Closed-form per-pair Farkas LP: vertex enumeration in (nu1, nu2, t) (4 corners + edge/pair + triple intersections), multipliers from the active set. Matches scipy/HiGHS to 9e-16 on 1800 random cases. Any m >= 0 with sum m = 1 gives a valid bound, so this stays sound even when degenerate.
- The old crude 'overlap' test was dropped (ov2 dominates it). Psi gradient now uses forward differences plus a 1e-7 slack.
- Same kill decisions as n4_trial.test on 400/400 boxes. Speedup 9.0x measured side by side (uncontended about 370 nodes/s; about 185 nodes/s under the current box load, vs about 25 before).
- Knuth dives with the fast test (n4_knuth_fast.py):
  - ROUT 0.02: 10000 dives, mean 8.4e6 (se 6.9e6), median 1.0e3, i.e. about 13 core-h float.
  - ROUT 0.1: 7500 dives, mean 1.75e8 (se 1.47e8), median 1.6e4, max single dive 1.1e12 (depth about 40), i.e. about 270 core-h float.
- The estimates are dominated by rare very deep dives (thin regions where boxes reach widths around 1e-7 relative), so the means are unstable and probably still low. That deep region, not the per-node cost, is now the blocker; it has to be identified (likely near the flex tube, where the overlap margin vanishes and Psi margin is only O(t^2)) and given a dedicated kill.
- Not closable in float within a day at ROUT 0.1; the interval path (10-50x more) is not credible yet. cyber1 not justified.

## Deep-dive diagnosis (2026-10-31, ~10:25 PM PDT, n4_deepdive.py)
- Instrumented 6000 random dives at ROUT 0.1 and logged the 12 leaves reached at depth >= 30. Depths were 30-37; 11 were killed by ov2, 1 was outside ROUT ('far').
- **These leaves are NOT in the flex tube.** Their off-flex distance is 0.065-0.17 (flex component |s| <= 0.125), |c_q| ~ 0.02-0.13, and Psi(c) is of either sign and small (|Psi| <= 4e-4).
- Leaf boxes have widths 6e-3 to 2.5e-2, i.e. about 3-4 halvings per coordinate. Depth 30-40 in 9D is simply what a box of width ~0.01 costs. So the tree is not "heavy-tailed because of a thin region"; it is a uniformly large 9D tree with effective kappa ~ 0.03-0.12 at |x| ~ 0.1 (lower than the random-center median 0.3 because these are the generic box shapes the bisection produces).
- Crude size: covering [-0.1,0.1]^9 with boxes of width ~0.01 is about 20^9 ~ 5e11. The Knuth means (1.75e8) are almost certainly large underestimates (the estimator is dominated by rare deep dives, consistent with the true mean being much larger).
- Consequence: a flex-tube Psi test would not fix this; the interval flex-Psi test was therefore not built this round. The far search at R* over ROUT ~0.1 needs a fundamentally better per-box kill (overlap margin about 3-10x larger relative to box size) or a different decomposition, for example reusing the eta = 0.01 far search (R >= R*+0.01 excluded outside its collar) and proving no packing with R in [R*, R*+0.01] only near the candidate, where the collar certificate could be extended in r.
- cyber1 launch not justified.

## Combining the collar with the eta=0.01 search (2026-10-31, ~10:35 PM PDT)
**r-direction of the collar is already certified (no new computation needed).** The NOR=1 certificate (rho_w = 9.733e-3 rad) shows that at R = R* exactly, the only feasible pose in U = {collar_distance <= rho_w} is the candidate. Shrink argument: any packing with R > R* and pose in U gives, by shrinking each square about its center, a packing at R* with the same pose. That pose must be the candidate, which overlaps for every R > R* (separation -9.5e-4 at R*+1e-3, exact). So **no packing with R > R* has its pose in U, for any R > R*.**

**What the eta=0.01 search gives.** It is global (no collar excised): no packing with R >= R* + 0.01 rad anywhere (float B&B, not interval-certified).

**Gap that remains.** Packings with R* < R < R* + 0.01 and pose outside U. Shrinking such a packing to R* gives a feasible pose at R* outside U, so closing the gap is exactly the far search at R = R* outside U. That is the search shown to be hopeless in 9D (about 5e11 boxes at ROUT 0.1). Extending the certificate in r cannot help, because the r-direction inside U is already settled and the open set is in pose space outside U.

**Why lowering eta does not close it either.** Near the boundary of U the maximal radius along the flex is R* - 0.17 rho^2, about R* - 1.6e-5 at rho = 9.7e-3. An eta-search can only exclude R >= R* + eta outside U, and its box widths scale like eta, so meeting U needs eta of order 1e-5, about 1000x smaller than 0.01. In 9D that is out of reach.

**Status of the optimality claim.** Not closed. Proven: (i) R_opt < R* + 0.01 (float B&B); (ii) no packing with R > R* in the rigorous collar U (rho_w = 9.73e-3 rad, interval). Open: R* < R < R* + 0.01 outside U. Any closure needs a pose-space certificate that holds well beyond U: either a collar of about 0.1-0.3 rad (where the eta-type search margins become usable) or a new global argument.

## Toward a larger collar: cone + tube design and float probe (2026-10-31, ~10:50 PM PDT)
**Method considered (no boxes in the radial direction).** Write x = s*f + x_perp (f = unit flex direction in the 9D pose chart).
- Off the flex (cone part): linearised feasibility at R* forces x into span(f), so for x_perp != 0 some pair has a linear Farkas violation. alpha(x) = max_p (-v_p(x)) (v_p = per-pair Farkas value with normals n*+T nu) satisfies alpha(x) >= alpha0 |x_perp| - K|x|^2. On each cone of directions a single extreme Farkas ray (finitely many, at most C(8,3) per pair) certifies all radii at once, using the proven C2 = 1 remainder and the pinning-lemma bound on nu.
- Near the flex (tube |x_perp| <= (K/alpha0)|x|^2): the pose certificate Psi (multipliers lambda, nu-cancelled) has no linear term and Psi ~ -0.062 s^2 along the flex, which kills the tube.
- This removes the radial dimension (9D -> an 8D cover of directions plus an analytic radial bound), which is the structural gain over the box B&B.

**Float probe (n4_cone_probe.py, Nelder-Mead, not a global min):**
- alpha0 = min over unit x_perp of the linear margin ~ 0.046 (60 starts; median 0.09).
- Shell minima of max(alpha, -Psi/r) over |x| = r: r=0.01: 6.1e-4; 0.02: 4.9e-4; 0.05: 1.8e-3; 0.1: 3.0e-3; 0.2: 8.6e-3. All positive, so numerically every shell out to 0.2 rad is covered by "linear overlap or Psi<0", consistent with the 0.2-0.3 rad numerical collar seen earlier.
- But the relative margin is small (about 0.02-0.04 times r at the worst directions). Certifying a direction cell needs cell size about margin/gradient ~ 0.02-0.03 rad on the 8-sphere of directions. A uniform cover would be about (pi/0.025)^8 ~ 1e16-1e17 cells; an adaptive cover is far smaller where margins are large (median alpha ~0.09), but I have no reliable count yet.

**Status:** design and float evidence only. Rigorous rho is unchanged at 9.733e-3 rad. Not yet clear that the 8D direction cover is affordable; next step would be a Knuth-style estimate of the adaptive direction-cell tree with per-cell rays fixed and the analytic radial bound. Far search outside U: not closable; cyber1 not justified. eta=0.01 piece remains float-only.

## Adaptive direction-cover estimate (2026-10-31, ~10:50 PM PDT, n4_cone_knuth.py)
Cells = 8D boxes on the 18 faces of the max-norm cube of directions; a cell is certified on the radial shell [r0, Q r0] if n4_fast.test kills the 9D bounding box. Knuth random dives, float, ~170-190 nodes/s on the loaded box.
- Q = 2 (dyadic shells): some dives never die (the bounding box keeps radial width r0, which outruns the margin), so the estimate is infinite; medians 7.4e4 / 1.9e7 / 3.0e8 at r0 = 0.01 / 0.05 / 0.1.
- Q = 1.1 (thin shells), 1000 dives each, no infinite dives:

| r0 | mean cells | se | median | max dive | float core-h |
|---|---|---|---|---|---|
| 0.01 | 6.2e6 | 3.4e6 | 1.8e4 | 2.4e9 | 9 |
| 0.05 | 7.4e6 | 1.8e6 | 7.4e4 | 1.2e9 | 12 |
| 0.1 | 1.4e8 | 5.7e7 | 2.9e5 | 3.9e10 | 205 |

- Covering rho = 9.7e-3 to 0.1 takes about 24 shells at Q = 1.1. The cost per shell grows with r (the margin does not scale linearly with r: curvature terms), so the total is about 1e9-3e9 cells, i.e. roughly 2-6 months of float single-core time, and 10-50x more in interval. Knuth means are probably underestimates (heavy tails). Outer radius 0.2 would be worse.
- **Not affordable. The rigorous build was not started; rho unchanged at 9.733e-3 rad. cyber1 not justified.**

**Suggested alternatives:**
1. Accept and harden what is provable now: interval-certify the eta = 0.01 search (turning "R_opt < R* + 0.01" into a rigorous epsilon-optimality theorem), alongside the rigorous local result in U.
2. A higher-order algebraic local certificate (SOS / Positivstellensatz on the degree-4 Taylor model of the 9D pose problem, with an interval remainder) aimed at rho ~0.05-0.1 without any cell cover.
3. A contact-graph case split: near the candidate, enumerate which contacts can be active and use the rigidity of each contact graph, rather than covering pose space.

## SOS assessment and spectral cubic bounds (2026-10-31, ~11:20 PM PDT)
**Probe of the polynomial model first (n4_cubic_probe.py, float).** Using the certificate's own quadratic S and cubic tensor T (dumped via DUMP=...):
- max over unit u of [uSu + Z*T(u,u,u)] is -0.01102 at Z = 0.05, -0.01101 at 0.1, -0.01097 at 0.2, -0.01070 at 0.5. **So the degree-3 model stays negative far beyond the certified Z = 0.05.** The worst direction is the flex (mu0 = 0.01102).
- The cubic injective norm is about 0.115, against the Frobenius bound E = 0.577 used in the certificate (5x loose). The unfolding spectral norm is 0.179 and ||T(d)||_2 = 0.048 (vs Frobenius 0.129).
- **The real cap is the 4th-order remainder:** rem(Z)/Z^2 = 0.0072 at Z = 0.05, growing like Z^2, so it exceeds mu0 = 0.011 near Z ~ 0.06 whatever is done with the cubic. An SOS certificate on the degree-3/4 Taylor model therefore cannot help on its own; the remainder bound has to improve first (exact quartic tensor + 5th-order remainder, or a much tighter 4th-order bound along the flex).
- cvxpy/SCS/Clarabel are not installed; SOS was not built, given the above.

**Rigorous change made:** E (|T(y,y,y)|) and B (|T(d,y,y)|) are now bounded by spectral norms (unfolding T_(1) and T(d)), each certified by interval Cholesky of lambda*I - M M^T (SPEC=1, default). Then a re-scan of (c, beta):
- (9/50, 0.5): 9.81e-3; (3/20, 0.5): 1.177e-2; (13/100, 0.5): 1.200e-2; (1/10, 0.5): 9.81e-3; (3/20, 0.4): 1.184e-2; (3/20, 0.7): 1.109e-2; (9/50, 0.7): 9.25e-3; (4/25, 0.45): 1.110e-2; **(7/50, 0.45): 1.2502e-2**.
- **New certified collar rho_w = 1.250e-2 rad (0.716 deg)** (was 9.733e-3; 1.28x). Run: `NOR=1 CM=7/50 python3 programs/squares/n4_local_iv.py lam_lp.npy 0.45 1e30 results/squares/n4_local_iv.json`.

**Outlook.** Even with an ideal remainder, the Z -> rho_w conversion loses about 4-5x through the normal-pinning lemma, so Z ~ 0.25-0.5 would be needed for rho_w ~ 0.05-0.1. The degree-3 model allows that, but only with a 5th-order (or exact flex-aligned quartic) remainder. That is the next build: exact degree-4 Taylor tensors from n4_taylor (extend taylor_rows to order 4), a 5th-order Leibniz remainder, then a quartic-on-sphere bound (SOS or the s/y split with spectral norms). The far search stays not closable until then; cyber1 not justified. Contact-graph case split: not assessed further this round.

## Degree-4 collar certificate (2026-10-31)
`D4=1 NOR=1 CM=21/200 python3 programs/squares/n4_local_iv.py lam_lp.npy 0.45 1e30 results/squares/n4_local_iv.json`
- programs/squares/n4_taylor.py now supports DEG=4 (cos r gets r^4/24; exp series to order 4). The exact quartic tensor of F
  (sum lam_k g4_k - sum (K z)_k g3_k) is built in interval arithmetic. Pieces on the s/y split: q4d=-7.8e-4 (helpful sign),
  a4=0.0127, b4=0.0418, c4=0.155, e4=0.818 (rigorous min(Frobenius, sqrt(||.||_1||.||_inf)) bounds).
- 5th-order Leibniz remainder (A5 M5 + B4 M4 + B3 M3)/120, interval.
- Result: Z=0.07607, **rho_w = 1.617e-2 rad (0.93 deg)**, up from 1.250e-2. Interval-rigorous.
- New cap: the binding constraint is now multiplier positivity, lam_k - ||K_k|| Z > 0, with K = c G. Z <= lam_min/(c ||G_k||),
  but mu0 (curvature) vanishes for c < ~0.075, so Z cannot exceed ~0.1 and rho ~0.02 within this certificate family,
  regardless of Taylor order. rho >= 0.05 is NOT reachable this way.
- Possible ways around it: (i) allow ball-dependent multipliers lam(z) (dropping contacts whose Lam would go negative; contact-graph
  case split), (ii) a non-linear K(z). Contact-graph split assessment: for |z|~0.3, contacts whose lam_k < ||K_k||Z become
  optional; each sub-case needs its own KKT/curvature check on the reduced contact graph. Number of cases = subsets of weak
  contacts (the 3 free-multiplier contacts plus the small-lam ones), plausibly tens to hundreds, each a few-minute interval run:
  feasible in principle, but rho~0.05 still does not close the far region (outside-U gap remains), so it does not finish the proof.

## Contact-graph case split (2026-10-31, 11 PM PDT)
Implemented as `CS=1`. This is sound: Phi = sum_k max(Lam_k,0) g_k is still a valid certificate, because a feasible z has
every g_k >= 0. Phi = F + sum_{Lam_k<0} |Lam_k| g_k. The dropped contacts are bounded uniformly over all subsets by
max(0, |K_k|Z - lam_k) * (|G_k| Z + (N m^2 + 2 nu m)/2), the same ray bounds as rem(). This covers every drop-subset at once.
The weak contacts are the six with lam = 0.01976 (indices 3,10,12,14,21,23); they are the first to go negative.
- Dropping a contact costs about u(cu - lam_k) > 0, where u = grad g_k . z. Dropping therefore always *hurts* F; it only
  makes the certificate valid. The cost grows linearly past the threshold, so the split adds almost no radius.
  Results: CM=21/200 gives 1.617e-2 (no split needed); CM=14/100 gives 1.270e-2; CM=18/100 gives 0.983e-2.
- Upper bound for any split scheme: with positivity ignored entirely (unsound, a diagnostic only, NOEX=1), the curvature,
  cubic, quartic and remainder bounds cap rho at 1.62e-2 / 2.05e-2 / 2.30e-2 for CM = 0.105 / 0.14 / 0.2.
  **So no contact split within this Taylor-ball method can exceed rho ~ 0.023. rho >= 0.05 is not achievable this way.**
- Certified result unchanged: rho_w = 1.617e-2 rad.
- The far-search gap (R* < R < R*+0.01 with the pose outside U) remains OPEN. Optimality is NOT proven.

## Global contact-graph classification: assessment (2026-10-31, 11:15 PM PDT)
**Logical correction.** "The unique packing at R* is the candidate" does NOT imply R_opt = R*. If some packing had R > R*,
shrinking it would give a packing at R* with *no* active contacts. So uniqueness at R* cannot be proved without first
ruling out R > R*. The plan is circular.
The sound version is the Tammes-style scheme:
1. An optimal packing (at the unknown R_opt) satisfies KKT. It has an active contact set E (vertex-on-edge incidences) that
   carries a nonnegative self-stress, and it is infinitesimally rigid modulo SO(3) for the 9 pose dims + R.
2. Enumerate every such E. For each one, solve the polynomial KKT system and show that every real solution with R >= R* is the
   candidate (up to symmetry), or that no solution exists.

**Size.**
- There are 4*3*4*4 = 192 possible (square, vertex, other square, edge) incidences.
- Rigidity plus stress generically needs |E| >= 11.
- Raw subsets with 11..24 contacts: 2.6e30. Symmetry (S4 on the squares x D4 per square x O(3)) removes only about 1e5-1e6.
- To be workable, the enumeration must be geometric, not combinatorial:
  - each square has angular radius R ~ 0.98 rad (cos-side ~ the candidate's), so a vertex can touch only edges of squares
    adjacent in a spherical map;
  - the 4 squares cover about 2/3 of the sphere, so the "map" (squares plus gaps) has few combinatorial types.
- That classification of contact maps (like plantri on the gap/contact planar graph) is a genuine research project.
  Each surviving type then needs a certified solve: Groebner / homotopy continuation plus interval Krawczyk on a 10-dim
  system with Q(sqrt2, sqrt tau) data.
- The existing η-B&B already plays the role of the geometric pruning. Its outside-U residue (~5e11 boxes) shows the
  near-optimal configurations do not collapse to a few contact types cheaply.

**Status: NOT done; uniqueness NOT proven.** Theorem currently provable (honest):
- (i) Interval-rigorous: the candidate is a strict local maximum of R. No packing with R >= R* has its pose within
  rho_w = 1.617e-2 rad (weighted chart) of the candidate, other than the candidate itself.
- (ii) Float only (not rigorous): R_opt < R* + 0.01.
- Global optimality R_opt = R* = arctan sqrt(1+sqrt5) remains a conjecture.

## Interval hardening of the η = 0.01 global bound (2026-10-31, 11:30 PM PDT)
`programs/squares/n4_bb_iv.py` (main pass) and `programs/squares/n4_bb_iv_surv.py` (survivor/tail passes) are the same B&B as n4_bb, with every KILL proved
in mpmath interval arithmetic (prec 60, outward-rounded float conversion):
- **Motion budgets:** cm and sm are computed in iv, using hw = max(c − lo, hi − c) from the float midpoint, rounded up.
- **cap / minpair:** proved via cosines. arccos(Ci·Cj) + u < X ⇔ Ci·Cj > cos(X − u). cos r2 and sin r2 come from
  tan² r = tan² RT / 2, so no iv acos or atan is needed.
- **Pair overlap (cheb):** the float search only proposes witness points p. A kill is accepted only if
  (p·N_e)/|p| > sin(min(s, π/2)) for all 8 edge normals, with the frames rebuilt in iv at the box midpoint.
- **PairTable:** disabled, because its kills were float-only.
- **Domain:** endpoints widened by 1e-12, so the true 2r, π, 2π, π/2 and the Tammes bound are all covered.
- **Non-kill decisions** ('free' pairs, choice of split variable) never discard a box: a box with all pairs free becomes an
  explicit FEASIBLE survivor. So they need no hardening.
- **What the theorem means:** RT = fl(R*) + 0.01 is used as an exact test radius, so the claim is R_opt < RT.
  Packings with R > RT shrink to RT.
- **Speed:** benchmarked at about 2× float per node (0.031 s vs 0.0145 s on the box, table off in both).
- **Run:** launched on cyber1 at 11:24 PM PDT. `python -u programs/squares/n4_bb_iv.py 0.01 28` runs at BelowNormal, PID 16900, with log
  n4_bb_iv_eta0.01.log and resume-safe checkpoint n4_bb_iv_ckpt_eta0.01.json (gitignored).
  Hard chunks/survivors then go through `programs/squares/n4_bb_iv_surv.py` (TAIL=1 or SRC=...).
- **Status:** RUNNING. The rigorous statement "R_opt < R* + 0.01 (interval)" is claimed only once the main pass plus all
  iv survivor passes reach 0 survivors and 0 FEASIBLE.

## Interval η = 0.01 run finished (2026-11-04 08:32 PST): theorem packaged
main 4096 chunks → 98 survivors; tail 784 boxes → 36; tail2 288 boxes → **0**. No FEASIBLE box, and iv_reject = 0.
The rigorous statement R* ≤ R_opt(4) < fl(R*)+0.01 rad, with its method, statistics, reproduce commands, gaps and a
Lean outline, is in **docs/squares/N4_THEOREM.md**. Checkers: `programs/squares/n4_verify_chain.py` (pass chain) and `programs/squares/n4_upper_exact.py` (exact packing).
