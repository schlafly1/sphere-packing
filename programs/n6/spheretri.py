# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
spheretri.py - geometry of congruent equilateral spherical triangles on S^2.

Triangle parameter: theta = each vertex angle, 60 deg < theta <= 90 deg.
All angles are in RADIANS internally; helpers deg()/rad() convert.

Formulas (unit sphere):
  area             A = 3*theta - pi                         (Girard)
  edge (arc)       cos a = cos(theta) / (1 - cos(theta))    (spherical law of
                   cosines for angles, all three equal)
  chord            c = 2 sin(a/2)
  circumradius R   (center -> vertex):  cos R = cot(60deg) * cot(theta/2)
  inradius r       (center -> edge):    cos r = cos(theta/2) / sin(60deg)
  The last two come from the right triangle (center, vertex, edge midpoint),
  with angle 60 deg at the center and theta/2 at the vertex, using
  cos C = cot A cot B  (hypotenuse R)  and  cos A = cos a sin B  (leg r).
"""
import math
import numpy as np
from scipy.spatial.transform import Rotation

deg, rad = math.degrees, math.radians
S60 = math.sin(math.pi / 3)

# ------------------------------------------------------------------
# conversions
def edge_from_theta(t):     return math.acos(math.cos(t) / (1 - math.cos(t)))
def theta_from_edge(a):     return math.acos(math.cos(a) / (1 + math.cos(a)))
def chord_from_edge(a):     return 2 * math.sin(a / 2)
def edge_from_chord(c):     return 2 * math.asin(c / 2)
def area_from_theta(t):     return 3 * t - math.pi
def theta_from_area(A):     return (A + math.pi) / 3
def circumradius(t):        return math.acos(1 / math.tan(math.pi / 3) / math.tan(t / 2))
def inradius(t):            return math.acos(math.cos(t / 2) / S60)
def theta_from_inradius(r): return 2 * math.acos(S60 * math.cos(r))


# ------------------------------------------------------------------
# placement
def canonical_triangle(t):
    """Vertices (3x3 rows, counterclockwise seen from outside) of the
    triangle centered at the north pole, vertices at polar angle R."""
    R = circumradius(t)
    az = np.array([0, 2, 4]) * math.pi / 3
    return np.stack([np.sin(R) * np.cos(az), np.sin(R) * np.sin(az),
                     np.full(3, np.cos(R))], axis=1)

def place(t, rotvec):
    """Canonical triangle rotated by a rotation vector (axis * angle)."""
    return Rotation.from_rotvec(rotvec).apply(canonical_triangle(t))

def place_q(t, quat):
    """Same with a quaternion (x, y, z, w); need not be normalized."""
    return Rotation.from_quat(quat).apply(canonical_triangle(t))

def place_at(t, center, toward):
    """Triangle centered at `center` with first vertex toward `toward`."""
    c = np.asarray(center, float); c /= np.linalg.norm(c)
    w = np.asarray(toward, float); w = w - (w @ c) * c; w /= np.linalg.norm(w)
    M = np.stack([w, np.cross(c, w), c], axis=1)      # maps x,y,z -> w, c x w, c
    return canonical_triangle(t) @ M.T


# ------------------------------------------------------------------
# measurements of a triangle given by vertices
def inward_normals(V):
    """Unit normals n_i of the edge planes (v_i, v_{i+1}), oriented so that
    the triangle is on the side n . x >= 0."""
    N = np.cross(V, np.roll(V, -1, axis=0))
    N /= np.linalg.norm(N, axis=1)[:, None]
    s = np.sign(N @ V.sum(axis=0))
    return N * s[:, None]

def edges(V):
    return np.array([math.acos(np.clip(V[i] @ V[(i + 1) % 3], -1, 1))
                     for i in range(3)])

def angles(V):
    """Vertex angles: angle between tangent directions toward the 2 neighbors."""
    out = []
    for i in range(3):
        p, q, s = V[i], V[(i + 1) % 3], V[(i + 2) % 3]
        tq = q - (q @ p) * p; ts = s - (s @ p) * p
        out.append(math.acos(np.clip(tq @ ts / np.linalg.norm(tq) /
                                     np.linalg.norm(ts), -1, 1)))
    return np.array(out)

def contains(V, P, tol=0.0):
    """Boolean mask: which unit vectors P (k x 3) lie in triangle V."""
    return np.all(np.atleast_2d(P) @ inward_normals(V).T > tol, axis=1)


# ------------------------------------------------------------------
# overlap test
TOL = 1e-12

def _separates(n, A, B, tol):
    """Plane n.x = 0 weakly separates A and B (either orientation)."""
    a, b = A @ n, B @ n
    return (a.min() >= -tol and b.max() <= tol) or \
           (a.max() <= tol and b.min() >= -tol)

def overlaps(A, B, tol=TOL):
    """True iff the open triangles A and B intersect.

    Interiors of the two convex cones spanned by A and B are disjoint iff a
    plane through the origin weakly separates them.  By the separating-axis
    theorem for convex polyhedral cones, it suffices to try (i) the 3+3 edge
    planes (face planes of the cones) and (ii) the 9 planes spanned by one
    vertex of A and one of B (edge x edge).  When A and B lie in a common open
    hemisphere (gnomonic projection -> 2D polygons) the edge planes alone
    suffice; (ii) makes the test exact in all cases.
    Touching (shared edge/vertex, contact along a boundary) counts as NOT
    overlapping, within tolerance tol on the dot products."""
    for n in inward_normals(A):
        if (B @ n).max() <= tol:
            return False
    for n in inward_normals(B):
        if (A @ n).max() <= tol:
            return False
    for a in A:
        for b in B:
            n = np.cross(a, b)
            L = np.linalg.norm(n)
            if L > 1e-14 and _separates(n / L, A, B, tol):
                return False
    return True

def separation(A, B):
    """Signed separation measure (edge planes only):
        max over edge planes n of A of  -max_j n.b_j   and symmetric.
    > 0 : separated, value = sin of the angular gap from that edge's great
          circle to the nearest vertex of the other triangle;
    = 0 : touching;  < 0 : overlapping (penetration depth-like, continuous,
    piecewise smooth -> usable as an optimization penalty, e.g. sum of
    max(0, -separation)^2).  Exact sign whenever A, B lie in a common open
    hemisphere (always true for neighbors that are close); use overlaps()
    for the exact boolean."""
    s1 = max(-(B @ n).max() for n in inward_normals(A))
    s2 = max(-(A @ n).max() for n in inward_normals(B))
    return max(s1, s2)

def any_overlap(tris, tol=TOL):
    """List of index pairs (i, j) that overlap."""
    return [(i, j) for i in range(len(tris)) for j in range(i + 1, len(tris))
            if overlaps(tris[i], tris[j], tol)]


# ------------------------------------------------------------------
# polyhedral packings
def octahedron_faces():
    e = np.eye(3)
    F = []
    for sx in (1, -1):
        for sy in (1, -1):
            for sz in (1, -1):
                V = np.array([sx * e[0], sy * e[1], sz * e[2]], float)
                if np.linalg.det(V) < 0:
                    V = V[[0, 2, 1]]
                F.append(V)
    return F

def icosahedron_faces():
    p = (1 + 5 ** 0.5) / 2
    P = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            P += [(0, s1, s2 * p), (s1, s2 * p, 0), (s2 * p, 0, s1)]
    P = np.array(P, float)
    F = []
    for i in range(12):
        for j in range(i + 1, 12):
            for k in range(j + 1, 12):
                if all(abs(np.linalg.norm(P[u] - P[v]) - 2) < 1e-9
                       for u, v in ((i, j), (j, k), (i, k))):
                    V = P[[i, j, k]] / np.linalg.norm(P[[i, j, k]], axis=1)[:, None]
                    if np.linalg.det(V) < 0:
                        V = V[[0, 2, 1]]
                    F.append(V)
    return F

def spherical_area(V):
    return angles(V).sum() - math.pi


# ------------------------------------------------------------------
# upper bounds
def N_area_bound(t):
    """N <= floor(4 pi / (3 theta - pi))."""
    return math.floor(4 * math.pi / area_from_theta(t) + 1e-9)

def theta_area_bound(N):
    """theta*(N) <= (pi + 4 pi / N) / 3."""
    return (math.pi + 4 * math.pi / N) / 3

def fejes_toth_d(N):
    """Fejes Toth (1943) upper bound on the Tammes distance, rigorous for
    all N >= 3:  d_N <= arccos((cot^2 w - 1)/2),  w = N pi / (6 (N - 2)).
    Exact for N = 3, 4, 6, 12."""
    w = N * math.pi / (6 * (N - 2))
    return math.acos((1 / math.tan(w) ** 2 - 1) / 2)

# Tammes problem: d_N = max over N points on S^2 of min angular distance.
# Values in DEGREES, computed (to 4 decimals) from the coordinates in
#   N. J. A. Sloane, with R. H. Hardin, W. D. Smith et al., "Tables of
#   spherical codes", http://neilsloane.com/packings/dim3/  (pack.3.N.txt).
# Proven optimal: N <= 6, 12 (Fejes Toth 1943), 7, 8, 9 (Schuette & van der
#   Waerden 1951), 10, 11 (Danzer 1963/86; Boeroeczky 1983), 13 (Musin &
#   Tarasov 2012), 14 (Musin & Tarasov 2015), 24 (Robinson 1961).
# All others: best known (a LOWER bound on d_N, not proven optimal).
TAMMES_DEG = {
    3: 120.0, 4: 109.4712, 5: 90.0, 6: 90.0, 7: 77.8695, 8: 74.8585,
    9: 70.5288, 10: 66.1468, 11: 63.4349, 12: 63.4349, 13: 57.1367,
    14: 55.6706, 15: 53.6579, 16: 52.2444, 17: 51.0903, 18: 49.5567,
    19: 47.6919, 20: 47.4310, 21: 45.6132, 22: 44.7402, 23: 43.7100,
    24: 43.6908, 25: 41.6345, 26: 41.0377, 27: 40.6776, 28: 39.3551,
    29: 38.7137, 30: 38.5971, 31: 37.7098, 32: 37.4752, 33: 36.2546,
    34: 35.8078, 35: 35.3198, 36: 35.1897, 37: 34.4224, 38: 34.2507,
    39: 33.4890, 40: 33.1584,
}
TAMMES_PROVEN = set(range(3, 15)) | {24}

def tammes_d_upper(N):
    """A RIGOROUS upper bound on d_N (radians): the proven value if known;
    otherwise the smaller of Fejes Toth's bound and d_M for the largest
    proven M < N (d_N is non-increasing in N).  Values from the table are
    rounded to 4 decimals, so add 1e-4 deg to stay on the safe side."""
    if N in TAMMES_PROVEN:
        return rad(TAMMES_DEG[N] + 1e-4)
    M = max(m for m in TAMMES_PROVEN if m < N)
    return min(fejes_toth_d(N), rad(TAMMES_DEG[M] + 1e-4))

def tammes_d_best_known(N):
    return rad(TAMMES_DEG[N])

def theta_cap_bound(d):
    """Largest theta whose inscribed caps (radius r) can have centers at
    mutual distance >= 2r = d: theta = 2 arccos(sin60 cos(d/2)).
    N disjoint triangles => N disjoint caps of radius r(theta) => the
    incenters are N points with min separation >= 2 r(theta), so
    2 r(theta) <= d_N."""
    return theta_from_inradius(d / 2)

def N_cap_bound(t, dfun, Nmax=200):
    """Largest N with dfun(N) >= 2 r(theta)  (dfun non-increasing in N)."""
    two_r = 2 * inradius(t)
    N = 2
    while N + 1 <= Nmax and dfun(N + 1) >= two_r - 1e-12:
        N += 1
    return N
