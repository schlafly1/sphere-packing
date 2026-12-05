"""Shared spherical geometry and an orthographic raster renderer for the article figures."""
import numpy as np

def unit(v):
    v = np.asarray(v, float); return v / np.linalg.norm(v)

def regular_polygon(c, R, d, spin=0.0, e1=None):
    """Vertices of a regular spherical d-gon, center c, circumradius R (radians).
    spin rotates the first vertex about c.  Returned counterclockwise seen from outside."""
    c = unit(c)
    if e1 is None:
        a = np.array([0, 0, 1.0]) if abs(c[2]) < 0.9 else np.array([1.0, 0, 0])
        e1 = unit(a - (a @ c) * c)
    else:
        e1 = unit(np.asarray(e1, float) - (np.asarray(e1, float) @ c) * c)
    e2 = np.cross(c, e1)
    ks = spin + 2 * np.pi * np.arange(d) / d
    return np.array([np.cos(R) * c + np.sin(R) * (np.cos(k) * e1 + np.sin(k) * e2) for k in ks])

def orient_ccw(V):
    """Order vertices so that (v_k x v_{k+1}) . centroid > 0."""
    V = np.asarray(V, float); g = unit(V.sum(0))
    if np.cross(V[0], V[1]) @ g < 0: V = V[::-1]
    return V

def edge_normals(V):
    V = orient_ccw(V); n = len(V)
    return np.array([unit(np.cross(V[k], V[(k + 1) % n])) for k in range(n)])

def arc(p, q, n=80):
    p, q = unit(p), unit(q)
    w = np.arccos(np.clip(p @ q, -1, 1))
    if w < 1e-12: return np.array([p, q])
    t = np.linspace(0, 1, n)[:, None]
    return (np.sin((1 - t) * w) * p + np.sin(t * w) * q) / np.sin(w)

def rot_view(lon_deg, lat_deg):
    """Rotation taking world coords to view coords (x right, y up, z toward viewer).
    Viewer sits in direction (lon, lat)."""
    lo, la = np.radians(lon_deg), np.radians(lat_deg)
    f = np.array([np.cos(la) * np.cos(lo), np.cos(la) * np.sin(lo), np.sin(la)])  # toward viewer
    up0 = np.array([0, 0, 1.0])
    if abs(f @ up0) > 0.999: up0 = np.array([0, 1.0, 0])
    r = unit(np.cross(up0, f)); u = np.cross(f, r)
    return np.vstack([r, u, f])

LIGHT = unit([-0.45, 0.55, 0.70])

def hex2rgb(h):
    h = h.lstrip('#'); return np.array([int(h[i:i + 2], 16) / 255 for i in (0, 2, 4)])

def render(ax, polys=(), caps=(), view=(30, 25), res=700, edges=True, edge_lw=0.9,
           base='#f2f2f2', grid=False, extra_arcs=(), points=(), back_ghost=False, regions=(), caps_on_top=False):
    """polys: list of (vertices, color).  caps: list of (center, radius, color, alpha)."""
    M = rot_view(*view)
    xs = np.linspace(-1, 1, res); X, Y = np.meshgrid(xs, xs[::-1])
    rr = X**2 + Y**2; inside = rr <= 1
    Z = np.sqrt(np.clip(1 - rr, 0, None))
    P = np.stack([X, Y, Z], -1) @ M          # world coordinates of visible points
    img = np.ones((res, res, 4)); img[..., 3] = 0
    col = np.broadcast_to(hex2rgb(base), (res, res, 3)).copy()
    def do_caps():
        for (c, r, color, alpha) in caps:
            m = (P @ unit(c)) > np.cos(r)
            col[m] = (1 - alpha) * col[m] + alpha * hex2rgb(color)
    if not caps_on_top: do_caps()
    for V, color in polys:
        Nn = edge_normals(V)
        m = np.all(np.einsum('ijk,lk->ijl', P, Nn) > 0, -1) & ((P @ unit(np.asarray(V).sum(0))) > 0)
        col[m] = hex2rgb(color)
    if caps_on_top: do_caps()
    for (Nn, color, alpha) in regions:
        Nn = np.asarray(Nn, float)
        m = np.all(np.einsum('ijk,lk->ijl', P, Nn) > 0, -1)
        col[m] = (1 - alpha) * col[m] + alpha * hex2rgb(color)
    shade = 0.68 + 0.32 * np.clip(np.stack([X, Y, Z], -1) @ LIGHT, 0, 1)
    img[..., :3] = np.clip(col * shade[..., None] + 0.12 * (1 - shade[..., None]) * 0, 0, 1)
    img[..., 3] = inside.astype(float)
    ax.imshow(img, extent=(-1, 1, -1, 1), interpolation='bilinear', zorder=1)
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(np.cos(t), np.sin(t), color='#555555', lw=0.8, zorder=5)

    def draw_curve(pts, **kw):
        q = pts @ M.T; vis = q[:, 2] > 0
        start = None
        for i in range(len(q) + 1):
            if i < len(q) and vis[i]:
                if start is None: start = i
            else:
                if start is not None and i - start > 1:
                    ax.plot(q[start:i, 0], q[start:i, 1], **kw)
                start = None
    if grid:
        for lat in range(-60, 90, 30):
            la = np.radians(lat); lo = np.linspace(0, 2 * np.pi, 300)
            draw_curve(np.stack([np.cos(la) * np.cos(lo), np.cos(la) * np.sin(lo), np.sin(la) * np.ones_like(lo)], -1),
                       color='#bbbbbb', lw=0.4, zorder=2)
        for lon in range(0, 360, 30):
            lo = np.radians(lon); la = np.linspace(-np.pi / 2, np.pi / 2, 200)
            draw_curve(np.stack([np.cos(la) * np.cos(lo), np.cos(la) * np.sin(lo), np.sin(la)], -1),
                       color='#bbbbbb', lw=0.4, zorder=2)
    if edges:
        for V, color in polys:
            V = orient_ccw(V)
            for k in range(len(V)):
                draw_curve(arc(V[k], V[(k + 1) % len(V)]), color='#222222', lw=edge_lw, zorder=4)
        for (c, r, color, alpha) in caps:
            c = unit(c); a = np.array([0, 0, 1.0]) if abs(c[2]) < 0.9 else np.array([1.0, 0, 0])
            e1 = unit(a - (a @ c) * c); e2 = np.cross(c, e1); t2 = np.linspace(0, 2 * np.pi, 300)[:, None]
            draw_curve(np.cos(r) * c + np.sin(r) * (np.cos(t2) * e1 + np.sin(t2) * e2), color='#333333', lw=0.6, zorder=3)
    for pts, kw in extra_arcs:
        draw_curve(np.asarray(pts), **kw)
    for p, kw in points:
        q = M @ unit(p)
        if q[2] > 0: ax.plot([q[0]], [q[1]], **kw)
    ax.set_xlim(-1.03, 1.03); ax.set_ylim(-1.03, 1.03); ax.set_aspect('equal'); ax.axis('off')
    return M

def overlap_check(polys, n=200000, seed=1):
    """Monte Carlo check that open polygons are pairwise disjoint; returns max count of
    polygons containing a random point (should be <= 1), plus the covered fraction."""
    rng = np.random.default_rng(seed); X = rng.normal(size=(n, 3)); X /= np.linalg.norm(X, axis=1)[:, None]
    cnt = np.zeros(n, int)
    for V in polys:
        Nn = edge_normals(V); g = unit(np.asarray(V).sum(0))
        cnt += (np.all(X @ Nn.T > 1e-12, 1) & (X @ g > 0)).astype(int)
    return cnt.max(), (cnt > 0).mean()

def sep_check(V1, V2):
    """Exact-ish disjointness via separating plane: some edge normal of one polygon
    has all vertices of the other on the nonpositive side (up to tol)."""
    for A, B in ((V1, V2), (V2, V1)):
        for n in edge_normals(A):
            if np.all(np.asarray(B) @ n <= 1e-9): return True
    return False
