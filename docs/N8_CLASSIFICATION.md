# Classification of optimal packings of eight equilateral spherical triangles

Every packing of eight congruent equilateral spherical triangles of side \(90^\circ\) (edge cosine \(0\)) is a twisted octahedron. The regular octahedron is the special case in which the twist is a multiple of \(90^\circ\), and it is exactly the corner-to-corner (edge-to-edge) case. This note is the argument. The Lean development continues through `N8ClassMain.lean`; the two classification theorems are not yet declarations.

## Definitions

A **triangle** is a positively oriented triple \((v_0,v_1,v_2)\) of unit vectors in \(\mathbb{R}^3\) with \(\det(v_0,v_1,v_2)>0\). It is an **octant** when the three vectors are pairwise orthogonal. The closed cone is then the set of nonnegative combinations of the three vertices, and the open cone is the set of positive combinations. On the sphere these are the closed and open spherical triangles of side \(90^\circ\).

An **eight-triangle packing at cosine \(0\)** is eight octants whose open cones are pairwise disjoint. By `n8_cover`, the eight closed cones cover \(\mathbb{R}^3\).

The **standard twisted octahedron** of angle \(\varphi\), with \(\cos\varphi=c\) and \(\sin\varphi=s\), has upper vertex sets
\[
\{e_3,\, \varepsilon_1 e_1,\, \varepsilon_1\varepsilon_2 e_2\}
\]
as \(\varepsilon_i=\pm 1\) runs through the four sign patterns that make a positive octant in the half-space \(x_3\ge 0\), and lower vertex sets obtained by rotating the four coordinate octants in \(x_3\le 0\) through \(\varphi\) about the \(x_3\)-axis. Equivalently, if \(f=c\,e_1+s\,e_2\) and \(Jf=-s\,e_1+c\,e_2\), the lower sets are
\[
\{-e_3,\, \eta f,\, \eta' Jf\}
\]
for the four adjacent orthonormal pairs \((\eta f,\eta' Jf)\). The case \(c\in\{0,\pm 1\}\) (hence \(s\in\{0,\pm 1\}\)) is the regular octahedron: the lower vertices are among \(\{\pm e_1,\pm e_2\}\).

A packing is **corner-to-corner** when no vertex of any triangle lies in the relative interior of an edge of any triangle.

## Octants

Let \(T\) be equilateral of edge cosine \(0\). The Gram matrix of its vertices is the identity, so \(\det^2=1\). Positive orientation forces \(\det=1\). The cross product of two vertices is the third, so each inward edge normal equals the opposite vertex. The closed cone is the closed positive octant of the vertex basis, and the open cone is the open octant.

Consequently the eight open octants of a packing are pairwise disjoint and the eight closed octants cover \(\mathbb{R}^3\).

A unit vector in a closed octant has nonnegative coordinates summing in square to \(1\). It is a vertex, or it lies in the relative interior of an edge, or it lies in the open octant, according as one, two, or three coordinates are positive.

## Vertices do not fall in open octants

Let \(w\) be a vertex of a triangle \(T\) of the packing, and suppose \(w\) lay in the open octant of a triangle \(S\). For small \(\varepsilon>0\) the point \(w+\varepsilon(v_0+v_1+v_2)\), with \(v_k\) the vertices of \(T\), lies in the open cone of \(T\) (the edge normals of \(T\) are nonnegative on \(w\) and positive on the sum of the vertices) and still in the open cone of \(S\) (each coordinate of \(w\) in the frame of \(S\) is positive and a small perturbation stays positive). The open cones would meet. Thus every triangle whose closed cone contains \(w\) has \(w\) as a vertex or in the relative interior of an edge.

## The link of a vertex

Fix a vertex \(w\), and write \(J y=w\times y\) for the rotation by \(90^\circ\) in the plane \(w^\perp\). The triangles whose closed cone contains \(w\) contribute sectors in that plane:

- If the triangle has vertices \(\{w,a,Ja\}\) with \(a\perp w\) unit, its sector is the closed quadrant \(Q(a)=\{y\in w^\perp:\langle a,y\rangle\ge 0,\ \langle Ja,y\rangle\ge 0\}\).
- If \(w=\alpha p+\beta q\) lies in the open edge between orthogonal vertices \(p,q\) and the third vertex is \(r\), then \(r\perp w\), \(r\) is unit, and the sector is the closed half-plane \(\{y\in w^\perp:\langle r,y\rangle\ge 0\}\).

These closed sectors cover \(w^\perp\), and the corresponding open sectors are pairwise disjoint. Indeed, for any \(y\perp w\) the vectors \(w+(1/n)y\) lie in closed cones; by the infinite pigeonhole principle on eight triangles, one cone contains infinitely many of them, hence contains \(w\), and the sector inequalities pass to \(y\). Open cones of the packing are disjoint, and a first-order point \(w+\varepsilon y\) lies in an open cone precisely when \(y\) lies in the open sector.

In the plane, two open half-planes through the origin meet unless their normals are negative multiples of each other. Two opposite open half-planes already cover the complement of a line, so no open quadrant can be placed beside them. A vertex \(w\) belongs to at least one triangle, so at least one open quadrant occurs. Therefore there is at most one edge-triangle through \(w\).

An open quadrant \(Q(a)\) meets an open quadrant \(Q(c)\) if and only if \(\langle a,c\rangle>0\). Writing \(c=\xi a+\eta Ja\) in the orthonormal frame \((a,Ja)\) of the plane, the two strict cones in coordinates meet precisely when \(\xi>0\). Thus open quadrants are pairwise disjoint if and only if their initial vectors have nonpositive inner products.

**One edge-triangle.** Suppose the edge-triangle has apex direction \(r\) (the unique vertex of that triangle orthogonal to \(w\)), and set \(u=-r\). Both generators of any quadrant contained in the opposite closed half-plane \(\{\langle u,\cdot\rangle\ge 0\}\) lie in that half-plane, so \(u\) itself lies in the closed quadrant. It cannot lie in the open quadrant: a neighbourhood of an interior point would meet the open half-plane of the edge-triangle. Thus \(u\) is one of the two extreme rays. The only positively oriented quadrants with this property are \(Q(u)=\mathrm{cone}(u,Ju)\) and \(Q(-Ju)=\mathrm{cone}(-Ju,u)\). Together they are exactly the closed half-plane \(\{\langle u,\cdot\rangle\ge 0\}\), they are disjoint in their interiors, and a single one of them leaves an open quarter uncovered. Covering therefore forces both, and forces the apex to be \(-u\). The picture is two corner triangles with vertex sets \(\{w,u,Ju\}\) and \(\{w,u,-Ju\}\), and one edge-triangle whose apex is \(-u\).

**No edge-triangle.** Start from the quadrant \(Q(a)\) of any triangle that has \(w\) as a vertex, and test the directions \(y_n=-(1/n)a+Ja\), which lie just outside \(Q(a)\) on the side of the ray \(Ja\). Some quadrant of the packing contains infinitely many \(y_n\). Its initial vector \(c=\xi a+\eta Ja\) satisfies \(\xi\le 0\) by disjointness from \(Q(a)\), and the closed inequalities on \(y_n\) pass to the limit \(Ja\), giving \(\xi\ge 0\) and \(\eta\ge 0\). Hence \(c=Ja\), and \(Q(Ja)\) occurs. Iterating gives \(Q(-a)\) and \(Q(-Ja)\). These four quadrants tile the plane. A fifth initial vector would have nonpositive inner product with all four of \(a,Ja,-a,-Ja\), which forces it to vanish. So there are exactly four corner triangles, with vertex sets
\[
\{w,a,Ja\},\quad \{w,Ja,-a\},\quad \{w,-a,-Ja\},\quad \{w,-Ja,a\},
\]
and no edge through \(w\).

In all, every vertex is of one of the two types:

- **Pole (type 4).** Four corner triangles, as above, and no edge through the vertex. The four triangles fill the closed half-space \(\{\langle w,\cdot\rangle\ge 0\}\).
- **T-junction (type 2).** Two corner triangles \(\{w,u,Ju\}\) and \(\{w,u,-Ju\}\), and one edge-triangle with apex \(-u\) whose opposite edge contains \(w\) in its relative interior. The edge lies in the plane orthogonal to the apex \(-u\), and it passes through \(w\).

(The four pole triangles fill the hemisphere because a vector with nonnegative component along \(w\) has equatorial part in one of the four quadrants.)

## A T-junction produces a pole

Suppose \(w\) is type 2, with partner \(u\) and outer vertices \(\pm s\), where \(s=Jw\) in the sense of the classification above: the corner triangles are \(\{w,u,s\}\) and \(\{w,u,-s\}\), and the edge-triangle \(L\) has apex \(-u\). The great circle through the edge of \(L\) is the equator of \(u\). Both outer edges of the corner triangles, from \(w\) to \(s\) and from \(w\) to \(-s\), lie on that same equator: the endpoints of the edge of \(L\) lie strictly between \(w\) and \(\pm s\).

Apply a rotation of \(\mathbb{R}^3\) carrying \(u\) to \(e_3\), \(w\) to \(e_1\) and \(s\) to \(e_2\), so one corner triangle is the standard octant \((e_1,e_2,e_3)\) and the other is \(\{e_1,-e_2,e_3\}\). The edge-triangle \(L\) then has apex \(-e_3\) and an equatorial edge through \(e_1\). Writing \(e_1=\alpha p+\beta q\) with \(\alpha,\beta>0\) and \(\alpha^2+\beta^2=1\), the endpoints are \(p=(\alpha,\beta,0)\) and \(q=(\beta,-\alpha,0)\), and \(p\) lies in the open edge from \(e_1\) to \(e_2\).

Now stand at the vertex \(s=e_2\). Its known corner quadrant, in the plane \(e_2^\perp\), is \(\mathrm{cone}(e_3,e_1)\). A type-2 (or type-4) completion that places a second quadrant adjacent to this one, forming a half-plane on one side or the other, has exactly two possibilities:

- **Pole option.** The second triangle has vertex set \(\{e_2,-e_1,e_3\}\). The shared ray is \(e_3\).
- **Flip option.** The second triangle has vertex set \(\{e_1,e_2,-e_3\}\). The shared ray is \(e_1\).

The flip option is the octant \(\{x_1\ge 0,\ x_2\ge 0,\ x_3\le 0\}\). The point \(p+\varepsilon q-e_3\), for small \(\varepsilon>0\), lies in the open cone of \(L\) (coefficients \(1,\varepsilon,1\)) and in that octant (the \(e_2\)-coordinate \(\beta-\varepsilon\alpha\) stays positive). The open cones would meet. The flip option is therefore impossible.

The pole option must occur: the packing contains a triangle with vertex set \(\{e_3,e_2,-e_1\}\). Together with the two original corner triangles, the pole \(e_3\) is a vertex of at least three triangles. The link classification allows only two or four, so it is a vertex of four. It is a pole.

(The same conclusion holds in the original frame: the partner \(u\) of any T-junction is a pole.)

## From a pole to the twisted octahedron

Let \(w\) be a pole, with equatorial frame \(a\) and \(b=w\times a\). The four triangles
\[
\{w,a,b\},\ \{w,b,-a\},\ \{w,-a,-b\},\ \{w,-b,a\}
\]
are in the packing, and their union is the closed half-space \(\{\langle w,\cdot\rangle\ge 0\}\). Every other open cone is disjoint from the open half-space \(\{\langle w,\cdot\rangle>0\}\), so every other triangle lies in \(\{\langle w,\cdot\rangle\le 0\}\). There are four such lower triangles.

Every equatorial vector \(y\perp w\) lies in a lower closed cone: \(y-(1/n)w\) has negative component along \(w\), so it is not in an upper closed cone, and a lower cone containing infinitely many of these points contains \(y\). The intersection of a lower closed octant with the equator plane \(w^\perp\) is a single ray or a closed quarter-plane, according as one or two vertices lie in the plane (three is impossible, and none does not meet the equator except at the origin). Quarter-planes are quadrants of the sort already classified. Their open quadrants are disjoint because the open cones are disjoint, and they cover the equator plane. The no-edge case of the link classification, applied inside this plane, says that the quadrants are exactly the four quadrants of a single orthonormal frame \((f,w\times f)\) of \(w^\perp\).

There are four lower triangles and four quadrants, so each lower triangle contributes one equatorial edge. Its third vertex is orthogonal to both endpoints of that edge, hence parallel to \(w\), and it lies in \(\{\langle w,\cdot\rangle\le 0\}\), so it equals \(-w\). The lower vertex sets are therefore
\[
\{-w,f,w\times f\},\ \{-w,w\times f,-f\},\ \{-w,-f,-(w\times f)\},\ \{-w,-(w\times f),f\}.
\]

Transport the orthonormal frame \((a,b,w)\) to \((e_1,e_2,e_3)\) by the orthogonal map \(Q\) determined by that frame. Then \(f=c\,a+s\,b\) becomes \((c,s,0)\) with \(c^2+s^2=1\), and \(w\times f\) becomes \((-s,c,0)\). These are the upper coordinate octants and the lower coordinate octants rotated about \(e_3\) by the angle with cosine \(c\) and sine \(s\).

If every vertex one meets at the start is already a pole, the same hemisphere analysis applies directly to it. If one meets a T-junction first, the previous section produces a pole and the hemisphere analysis applies to that pole. Every packing arises in this way.

## Corner-to-corner

A vertex that lies in the relative interior of an edge is a T-junction, and conversely every T-junction vertex lies in an open edge (the edge of the unique edge-triangle through it, or equally the endpoints of that edge lie in open edges of the corner triangles). Thus the packing is corner-to-corner if and only if every vertex is a pole.

In a twisted octahedron the equatorial vertices of the lower frame lie on the equator, which is tiled by the four upper edges. If \(c\neq 0\) and \(s\neq 0\), the vector \(f=c\,e_1+s\,e_2\) is a positive combination of two signed axis vectors \(\varepsilon_1 e_1\) and \(\varepsilon_2 e_2\), and those two vectors are the endpoints of one upper equatorial edge. So \(f\) lies in an open upper edge, and the packing is not corner-to-corner.

Conversely, if the packing is corner-to-corner, the classification still supplies \(c,s\) with \(c^2+s^2=1\), and the previous paragraph forces \(c=0\) or \(s=0\). The four algebraic possibilities are
\[
(c,s)\in\{(1,0),(-1,0),(0,1),(0,-1)\},
\]
i.e. rotation by a multiple of \(90^\circ\). Each of these rotations permutes the set \(\{\pm e_1,\pm e_2\}\) up to signs, so the lower vertex sets are coordinate octants. Every triangle is the image, under the same orthogonal map, of a coordinate octant of the regular octahedron.

## Precise Lean statement still to be registered

The argument above is the intended proof of the following statement, written against the existing definitions. It is **not yet a Lean theorem**. No `sorry` is used in the development.

```lean
def HasVertices (T : SphericalTriangle) (a b c : Vec3) : Prop :=
  (∀ k, T.v k = a ∨ T.v k = b ∨ T.v k = c) ∧
  (∃ k, T.v k = a) ∧ (∃ k, T.v k = b) ∧ (∃ k, T.v k = c)

def refVertex (c s : ℝ) (upper : Bool) (b0 b1 : Bool) : Fin 3 → Vec3 :=
  if upper then octV b0 b1 true
  else fun k => ![c * (octV b0 b1 false k) 0 - s * (octV b0 b1 false k) 1,
                  s * (octV b0 b1 false k) 0 + c * (octV b0 b1 false k) 1,
                  (octV b0 b1 false k) 2]

def InOpenEdge (T : SphericalTriangle) (x : Vec3) : Prop :=
  (∃ α β, 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
      x = fun i => α * T.v 0 i + β * T.v 1 i) ∨
  (∃ α β, 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
      x = fun i => α * T.v 1 i + β * T.v 2 i) ∨
  (∃ α β, 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
      x = fun i => α * T.v 2 i + β * T.v 0 i)

def CornerToCorner (P : EightTrianglePacking 0) : Prop :=
  ∀ i j : Fin 8, ∀ k : Fin 3, ¬ InOpenEdge (P.triangles j) ((P.triangles i).v k)

-- target, not yet proved in Lean:
theorem n8_classification (P : EightTrianglePacking 0) :
    ∃ F : ONBFrame, ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      ∀ i : Fin 8, ∃ upper : Bool, ∃ b0 b1 : Bool,
        HasVertices (P.triangles i)
          (preimage F (refVertex c s upper b0 b1 0))
          (preimage F (refVertex c s upper b0 b1 1))
          (preimage F (refVertex c s upper b0 b1 2))

theorem n8_corner_to_corner_octahedron (P : EightTrianglePacking 0)
    (h : CornerToCorner P) :
    ∃ F : ONBFrame, ∀ i, ∃ b0 b1 b2 : Bool,
      HasVertices (P.triangles i)
        (preimage F (octV b0 b1 b2 0))
        (preimage F (octV b0 b1 b2 1))
        (preimage F (octV b0 b1 b2 2))
```

`ONBFrame`, `pullVertex`, `preimage`, and `pullTri` are defined in `N8ClassProof.lean`. `preimage F` is the orthogonal map sending the standard basis to `F.q0, F.q1, F.q2`.

## What Lean already proves

| Statement | Lean name |
|---|---|
| Edge cosine \(0\) gives determinant \(1\) | `N8.octant_det_eq_one` |
| Edge normals equal the vertices | `N8.edgeNormal_eq_vertex` |
| Closed cones are the vertex octants and cover \(\mathbb{R}^3\) | `N8.mem_closedCone_iff`, `N8.closedCone_cover` |
| A vertex lies in no open octant of the packing | `N8.vertex_not_mem_openCone` |
| Orthonormal expansion and Parseval | `N8.expand_onb`, `N8.parseval_onb` |
| Pullback along a positive orthonormal frame preserves octant packings, and sends the source triangle to the standard basis | `N8.pullTri_equilateral`, `N8.pullTri_disjoint`, `N8.pull_octant_vertex` |
| A unit vector in a closed octant is a vertex or lies on an open edge | `N8.support_edge_or_vertex` |
| The ray just outside the positive quadrant is owned by the adjacent octant \(\{e_2,e_1,-e_0\}\) or by an edge-triangle through \(e_2\) with apex \(-e_0\) | `N8.past_e1_owner` |
| The same dichotomy at \(e_0\), and the next quadrant once the west octant is present | `N8.past_owner_at_e0`, `N8.past_owner_after_west`, `N8.past_owner_after_sw` |
| Four upper octants, or one edge through \(e_2\) with apex \(-e_0\) or \(-e_1\) | `N8.upper_or_edge`, `N8.edge_apex_e0_meets`, `N8.edges_through_e2_meet` |
| Every other open cone lies in \(z\le 0\), and \(-e_2\) lies in a lower cone | `N8.other_open_z_nonpos`, `N8.negE2_lower`, `N8.legs_equatorial` |
| Some lower triangle has two equatorial vertices, and any such pair forces the third vertex to be \(-e_2\) by cycling onto the \(01\)-pair | `N8.exists_double_equatorial`, `N8.pair01_negE2`, `N8.any_pair_negE2` |
| That octant orders as legs \((c,s,0)\), \((s,-c,0)\), \(-e_2\) | `N8.legs_form`, `N8.ordered_negE2` |
| An open edge through \(e_2\) with apex \(-e_0\) has endpoints in the \(yz\)-plane, and cannot occur once four cones meet at \(-e_2\) and the standard octant is present | `N8.edge_legs_negE0`, `N8.no_edge_apex0` |
| The four upper sign patterns are `refVertex` with `upper = true` | `N8.refVertex`, `N8.hasVertices_ref_std`, `N8.hasVertices_ref_west`, `N8.hasVertices_ref_sw`, `N8.hasVertices_ref_se` |
| Four upper octants determine the twisted octahedron, by exhausting `Fin 8` | `N8.class_of_four_upper`, `N8.eight_eq_univ` |
| An edge through `e₂` with apex `-e₀` meets the west octant, and one with apex `-e₁` meets the southeast octant | `N8.edge_meets_west`, `N8.edge_meets_se` |
| Two distinct edges through `e₂` with the same apex `-e₀` meet | `N8.two_edges_meet` |
| The closed cone of an edge through `e₂` with apex `-e₁` lies in `z ≥ 0` | `N8.edge_z_nonneg_negE1` |

## What remains in Lean

1. The initial `upper_or_edge` edge branch, where the normalized `e₂` is a T-junction rather than a pole. The partner is `-apex`. `frame120` (apex `-e₀`) or `frame240` (apex `-e₁`) sends that partner to `e₂` and keeps the standard octant. `upper_or_edge` there returns four upper octants — and `N8.classify_comp` transports `class_of_four_upper` back — or another edge. An apex `-e₀` edge at the partner meets the west octant or a second such edge. The remaining case is an apex `-e₁` edge at the partner together with an edge through `e₀` whose apex is also `-e₁`, in the presence of the standard octant, the west octant, and the transported original edge. Those two open cones do not always meet. Their closed cones, with the other three, leave a complement that can contain four directions with pairwise negative dots, but every such quadruple moves with the endpoint angles: the negative octant itself is disjoint from all five open cones, so one fixed test point there is covered by a sixth triangle and does not by itself overflow `Fin 8`.
2. `n8_corner_to_corner_octahedron` is the classification plus the observation that `c ≠ 0` and `s ≠ 0` put a lower vertex on an open upper edge.

`n8_classification` and `n8_corner_to_corner_octahedron` are not Lean declarations. `class_of_four_upper`, `refVertex`, and `CornerToCorner` are. No `sorry` is used.
