# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""N=3 congruent spherical squares: exact optimum and complete (global) optimality proof.

THEOREM. Three congruent spherical squares with pairwise disjoint interiors on S^2 have circumradius
R <= R* = arccos(1/sqrt 7) = arctan(sqrt 6) ~ 67.7923457 deg, with equality only for the configuration
below (unique up to isometry): the three lateral faces of the inscribed right triangular prism whose
lateral faces are Euclidean squares (side sqrt(12/7)), projected radially onto S^2.

PROOF (inscribed caps + Tammes N=3).
1. A regular spherical square with circumradius R (< 90 deg) is the intersection of 4 closed hemispheres
   whose boundary great circles are tangent to the circle of radius r about its centre, where (right
   triangle centre / edge midpoint / vertex, angle 45 deg at centre) tan r = tan R * cos 45 = tan R / sqrt 2.
   Hence the open cap B(c, r) lies in the interior of the square.
2. Disjoint interiors => the open caps B(c_i, r) are disjoint => d(c_i, c_j) >= 2r for all i<j.
3. For unit vectors c_1,c_2,c_3: 0 <= |c_1+c_2+c_3|^2 = 3 + 2 sum_{i<j} c_i.c_j, so some c_i.c_j >= -1/2,
   i.e. some d(c_i,c_j) <= 120 deg.  With 2: r <= 60 deg, so tan R = sqrt2 tan r <= sqrt 6.  QED bound.
4. Equality: all c_i.c_j = -1/2 and c_1+c_2+c_3 = 0 (centres equilateral on a great circle), each pair
   of caps tangent at the midpoint m_ij of the arc c_i c_j.  m_ij lies in both closed squares and on the
   boundary of both inscribed caps, hence it is an edge-midpoint (tangency point) of both squares, and both
   squares' edges there lie on the great circle through m_ij perpendicular to the equator.  This fixes every
   spin (edge midpoints at azimuth +-90 deg = along the equator); the squares then share full edges
   pairwise (vertices (cos R) c_i +- ...), the prism configuration.  Feasibility: the three squares are the
   radial projections of three distinct faces of a convex polytope, so interiors are disjoint.

This file verifies all numerical claims in high precision (mpmath, 50 digits) and cross-checks the
configuration with the independent SAT overlap test in sq.py.  No local KKT / branch-and-bound is needed:
the bound is global and analytic.
"""
import json, numpy as np, mpmath as mp, sq
mp.mp.dps = 50
def run():
    Rs = mp.acos(1/mp.sqrt(7)); out = {}
    assert abs(mp.tan(Rs) - mp.sqrt(6)) < mp.mpf(10)**-45
    r = mp.atan(mp.tan(Rs)/mp.sqrt(2)); assert abs(r - mp.pi/3) < mp.mpf(10)**-45
    side = 2*mp.asin(mp.sin(Rs)*mp.sin(mp.pi/4))
    # exact prism vertices: centres c_k on equator at 0,120,240; vertices = cos R c_k + sin R(+-e_k/sqrt2 +- z/sqrt2)
    h = mp.sqrt(mp.mpf(3)/7); rho = mp.sqrt(mp.mpf(4)/7)          # prism: |v|=1, square lateral faces
    P = [mp.matrix([rho*mp.cos(mp.pi/3+2*mp.pi*k/3), rho*mp.sin(mp.pi/3+2*mp.pi*k/3), s*h]) for k in range(3) for s in (1,-1)]
    edge = lambda a,b: mp.sqrt(sum((a[i]-b[i])**2 for i in range(3)))
    assert abs(edge(P[0],P[1]) - edge(P[0],P[2])) < 1e-45            # vertical edge == horizontal edge: squares
    for k in range(3):
        c = mp.matrix([mp.cos(2*mp.pi*k/3), mp.sin(2*mp.pi*k/3), 0])
        # face k uses prism vertices of columns k-1 and k (angles -60,+60 around c_k)
        for v in (P[2*((k-1)%3)], P[2*((k-1)%3)+1], P[2*k], P[2*k+1]):
            assert abs(sum(c[i]*v[i] for i in range(3)) - 1/mp.sqrt(7)) < 1e-45   # circumradius R*
    # spherical area of square: 4*alpha - 2pi; alpha via spherical law of cosines in isoceles triangle
    alpha = 2*mp.acos(mp.tan(side/2)/mp.tan(Rs)); area = 4*alpha - 2*mp.pi
    # complementary check: sphere = 3 squares + 2 spherical triangles (top/bottom prism caps)
    A,B,C = P[0],P[2],P[4]
    dot = lambda a,b: sum(a[i]*b[i] for i in range(3))
    trip = mp.det(mp.matrix([[A[i] for i in range(3)],[B[i] for i in range(3)],[C[i] for i in range(3)]]))
    tri = 2*mp.atan2(abs(trip), 1+dot(A,B)+dot(B,C)+dot(C,A))       # Van Oosterom-Strackee
    assert abs(3*area + 2*tri - 4*mp.pi) < 1e-40
    dens = 3*area/(4*mp.pi)
    # independent float check with sq.py SAT: zero overlap at R*, positive overlap for R*+1e-9 in this config
    Rf = float(Rs); X = [(np.pi/2, 2*np.pi*k/3, np.pi/4) for k in range(3)]
    dep = lambda R: max(sq.depth(sq.verts(*X[i], R), sq.verts(*X[j], R)) for i in range(3) for j in range(i+1,3))
    d0, d1 = dep(Rf), dep(Rf+1e-9); assert d0 <= 1e-14 and d1 > 0
    # random sanity: Monte Carlo over random configs never certifies R>R* (all overlap)
    rng = np.random.default_rng(1); bad = 0
    for _ in range(20000):
        x = np.column_stack([np.arccos(rng.uniform(-1,1,3)), rng.uniform(0,2*np.pi,3), rng.uniform(0,np.pi/2,3)])
        if sq.energy(x.ravel(), 3, Rf+1e-6) == 0: bad += 1
    assert bad == 0
    out = dict(N=3, R_star_deg=mp.nstr(mp.degrees(Rs),20), R_star_exact="arccos(1/sqrt(7)) = arctan(sqrt(6))",
        inradius_deg=mp.nstr(mp.degrees(r),20), side_deg=mp.nstr(mp.degrees(side),20), side_exact="2*arcsin(sqrt(3/7))",
        interior_angle_deg=mp.nstr(mp.degrees(alpha),20), area=mp.nstr(area,20), cap_triangle_area=mp.nstr(tri,20),
        density=mp.nstr(dens,20), configuration="lateral faces of inscribed triangular prism with square faces; centres on equator at 0/120/240 deg, spin 45 deg (edges along meridians); squares share full edges pairwise",
        sat_depth_at_Rstar=d0, sat_depth_at_Rstar_plus_1em9=d1, montecarlo_feasible_above_Rstar=bad,
        proof="inscribed-cap (r=60deg at R*) + Tammes N=3 bound; global, analytic; equality case unique up to isometry",
        status="PROVED (global)")
    json.dump(out, open('n3_certificate.json','w'), indent=1); print(json.dumps(out, indent=1))
if __name__ == '__main__': run()
