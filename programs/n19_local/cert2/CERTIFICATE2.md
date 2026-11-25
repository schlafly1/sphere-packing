# Explicit-radius certificate (cert2), 24 Nov 2026 PST

Model: x = (u, w_1..w_18). Triangle i has vertex directions Cnum(w_i) Q_i (e_k + u(1,1,1)), triangle 0 is fixed
(the SO(3) gauge), and there are no lifted variables (NV = 55). The 64 branches are 2^3 vertex-to-vertex options times
2^3 shared-edge alternatives (alpha: i's two shared vertices are outside-or-on j's edge; beta: the reverse). Each
branch has 54 constraints h_k >= 0.

explicit2.py R rho (exact Taylor polynomials via fmpq_mpoly; arb):
  u - uhat = sum_k sigma_k h_k + Psi,   sigma_k = lam_k - rho G_k.d   (d = x - xhat)
  Psi >= -A0 - A1|d| + (m - E)|d|^2 on the Euclidean ball |d| <= Rb, Rb^2 = R^2 + r_u^2
  - Q = -H_L/2 + rho(1-eps)G^T G with eps = 1/2. Q - mI is positive definite by an arb LDL check.
  - The cubic term rho sum (G_k d) q_k(d) is split by AM-GM. The quartic remainder is bounded by rho/(4 eps) sum ||H_k||_F^2/4 Rb^2.
  - sum lam_k T_k is aggregated into one polynomial; each monomial is bounded by its maximum on the unit sphere.
  - Also checked: sigma_k >= lam_k - rho |G_k| Rb > 0.
  => on each branch set within the ball, u - uhat >= -A0 - A1^2/(4(m-E)).
Results (all 64 branches pass):
  R = 1e-4,   rho = 1: m ≈ 0.0077, E ≈ 0.0026, worst bound -5.99e-119 (explicit2_FULL_R1e-4_rho1.json, 1079 s)
  R = 1.5e-4, rho = 1: m ≈ 0.0077, E ≈ 0.0044, worst bound -9.23e-119 (explicit2_FULL_R1.5e-4_rho1.json)
  R = 2e-4 fails the sigma check (lam_min = 0.00108).
Nesting covers u below uhat - r_u (r_u = 1e-30), so Lean's uLow = uhat - O(1e-60) is safe.
boxcheck2.py R: the 186 strict hypotheses of the outer-approximation lemmas on the cube |w - what|_inf <= R
(they also pass at R = 1e-3). In Lean these are redone in BoxCheck.lean (132 facts, kernel intervals).
Run: ./run_cert2.sh 3/20000 1
