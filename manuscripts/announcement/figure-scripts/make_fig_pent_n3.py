# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Figures for the 'Three pentagons' subsection of announcement.tex.

Writes fig_pent_n3.pdf (sphere views) and fig_pent_n3_lunes.pdf (equal-area lune map).

Coordinates are the exact closed forms of the paper, in the lune frame: the common pole W
of the three separating great circles is +z, the lune boundaries are the meridians at
longitudes -60, 60, 180 deg, and pentagon P_k^{+/-} has circumradius arctan 2, center on
the central meridian of lune L_k (longitude 120k deg) at height +/- sqrt((5-2 sqrt5)/15),
and one vertex pointing directly away from the pole it faces.  The script checks that
these packings are rotations of the Lean models
    icosahedralPacking = (pentN, pentL0, pentL2),  mixedPacking = (pentN, pentX1, pentX3)
of PentagonN3/Models.lean (frames copied below), and that the pentagons do not overlap.
Run from this directory:  python3 make_fig_pent_n3.py
Writes the PDFs into ../figures/.
"""
import math, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, Circle

HERE = os.path.dirname(os.path.abspath(__file__))
FIGDIR = os.path.normpath(os.path.join(HERE, "..", "figures"))
plt.rcParams.update({"font.size": 10, "font.family": "serif", "mathtext.fontset": "cm",
                     "pdf.fonttype": 42})
PALETTE = ["#4C72B0", "#DD8452", "#55A868"]
S5 = math.sqrt(5.0)
RSTAR = math.atan(2.0)
LAM = math.asin(math.sqrt((5 - 2 * S5) / 15))      # latitude of the centers
Z = np.array([0, 0, 1.0])

def unit(v):
    v = np.asarray(v, float)
    return v / np.linalg.norm(v, axis=-1, keepdims=True)

def slerp(a, b, n):
    om = math.acos(max(-1.0, min(1.0, float(a @ b))))
    if om < 1e-12:
        return np.repeat(a[None], n, 0)
    t = np.linspace(0, 1, n)[:, None]
    return (np.sin((1 - t) * om) * a + np.sin(t * om) * b) / math.sin(om)

def boundary(V, n=120):
    return np.vstack([slerp(V[k], V[(k + 1) % len(V)], n)[:-1] for k in range(len(V))])

# ------------------------------------------------------------- the packings
def pentagon(k, sign):
    """P_k^sign in the lune frame: returns (center, 5 vertices in cyclic order)."""
    psi = math.radians(120 * k)
    lat = sign * LAM
    c = np.array([math.cos(lat) * math.cos(psi), math.cos(lat) * math.sin(psi), math.sin(lat)])
    east = np.array([-math.sin(psi), math.cos(psi), 0.0])
    away = unit(-sign * Z + sign * (c @ Z) * c)       # tangent pointing away from the pole sign*W
    V = [math.cos(RSTAR) * c + math.sin(RSTAR) * (math.cos(2 * math.pi * j / 5) * away
                                                 + math.sin(2 * math.pi * j / 5) * east)
         for j in range(5)]
    return c, unit(np.array(V))

ICO = [pentagon(0, +1), pentagon(1, +1), pentagon(2, +1)]
MIX = [pentagon(0, +1), pentagon(1, +1), pentagon(2, -1)]

# ------------------------------------------------------------- checks
def inside(c, V, X, eps=1e-9):
    ok = np.ones(len(X), bool)
    for k in range(5):
        n = np.cross(V[k], V[(k + 1) % 5])
        if n @ c < 0:
            n = -n
        ok &= X @ n > eps
    return ok

def check_packing(P, name, ns=20000, rng=np.random.default_rng(1)):
    worst = 0
    for i, (ci, Vi) in enumerate(P):
        w = rng.dirichlet(np.ones(5), ns)
        X = unit(w @ Vi)
        for j, (cj, Vj) in enumerate(P):
            if i != j:
                worst = max(worst, int(inside(cj, Vj, X, 1e-7).sum()))
    assert worst == 0, name
    dots = sorted(round(float(P[i][0] @ P[j][0]), 12) for i in range(3) for j in range(i + 1, 3))
    print(f"[{name}] no overlap; center dots {dots}")
    return dots

def lean_models():
    s1 = math.sqrt((5 + S5) / 8); c1 = (S5 - 1) / 4; c2 = -(S5 + 1) / 4; s2 = 2 * s1 * c1
    cx = [1, c1, c2, c2, c1]; sy = [0, s1, s2, -s2, -s1]
    v = lambda *a: np.array(a, float)
    fN = (v(1, 0, 0), v(0, 1, 0), v(0, 0, 1))
    fX1 = (v(-S5 / 20 - 1 / 4, s1 * S5 / 10 - s1 / 2, -2 * S5 / 5), v(-s1 * S5 / 2 + s1 / 2, S5 / 4 + 1 / 4, 0),
           v(S5 / 10 + 1 / 2, -s1 * S5 / 5 + s1, -S5 / 5))
    fX3 = (v(4 * S5 / 15 - 1 / 3, 4 * s1 * S5 / 15, -S5 / 5 - 1 / 3), v(4 * s1 * S5 / 15, -S5 / 3, 2 * s1 * S5 / 15 - 2 * s1 / 3),
           v(-S5 / 5 - 1 / 3, 2 * s1 * S5 / 15 - 2 * s1 / 3, S5 / 15 - 2 / 3))
    fL2 = (v(-S5 / 20 - 1 / 4, s1 * S5 / 2 - s1 / 2, S5 / 10 + 1 / 2), v(-s1 * S5 / 10 + s1 / 2, S5 / 4 + 1 / 4, s1 * S5 / 5 - s1),
           v(-2 * S5 / 5, 0, -S5 / 5))
    cR, sR = 1 / S5, 2 / S5
    pent = lambda f: (f[2], np.array([cR * f[2] + sR * (cx[k] * f[0] + sy[k] * f[1]) for k in range(5)]))
    return [pent(fN), pent(fX1), pent(fL2)], [pent(fN), pent(fX1), pent(fX3)]

def congruent(A, B):
    """Is packing A a rotation of packing B (some relabeling of pentagons)?"""
    import itertools
    for perm in itertools.permutations(range(3)):
        CA = np.array([A[i][0] for i in range(3)]); CB = np.array([B[perm[i]][0] for i in range(3)])
        # add a fourth vector (cross product) to pin the rotation
        CA4 = np.vstack([CA, np.cross(CA[0], CA[1])]); CB4 = np.vstack([CB, np.cross(CB[0], CB[1])])
        U, _, Wt = np.linalg.svd(CB4.T @ CA4)
        Q = U @ np.diag([1, 1, np.linalg.det(U @ Wt)]) @ Wt          # Q @ a ~ b
        if np.abs(CA @ Q.T - CB).max() > 1e-9:
            continue
        ok = all(np.abs(np.sort(np.round((A[i][1] @ Q.T), 9), 0) - np.sort(np.round(B[perm[i]][1], 9), 0)).max() < 1e-8
                 for i in range(3))
        if ok:
            return True
    return False

# ------------------------------------------------------------- drawing
def view_basis(d, up=None):
    d = unit(d)
    if up is None:
        up = Z if abs(d[2]) < 0.95 else np.array([0, 1.0, 0])
    e2 = unit(up - (up @ d) * d)
    e1 = np.cross(e2, d)
    return d, e1, e2

def clip_front(P, d):
    out = []; n = len(P); s = P @ d
    for i in range(n):
        a, b = P[i], P[(i + 1) % n]; sa, sb = s[i], s[(i + 1) % n]
        if sa >= 0:
            out.append((a, 0))
        if (sa >= 0) != (sb >= 0):
            t = sa / (sa - sb); q = unit(a + t * (b - a)); q = unit(q - (q @ d) * d)
            out.append((q, 1 if sa >= 0 else 2))
    if not out:
        return None
    pts = []; m = len(out)
    for i in range(m):
        p, flag = out[i]; pts.append(p[None])
        if flag == 1:
            j = (i + 1) % m
            while out[j][1] != 2:
                j = (j + 1) % m
            pts.append(slerp(p, out[j][0], 80)[1:-1])
    return np.vstack(pts)

def _line(ax, proj, X, d, **kw):
    vis = X @ d >= 0
    Y = proj(X).astype(float); Y[~vis] = np.nan
    ax.plot(Y[:, 0], Y[:, 1], solid_capstyle="round", **kw)

def meridian(lon_deg, n=361):
    t = np.linspace(-np.pi / 2, np.pi / 2, n); L = math.radians(lon_deg)
    return np.stack([np.cos(t) * math.cos(L), np.cos(t) * math.sin(L), np.sin(t)], -1)

def draw(ax, P, d, up=None, title=None, ghost=None, labels=("$P_0$", "$P_1$", "$P_2$")):
    d, e1, e2 = view_basis(d, up)
    proj = lambda X: np.stack([X @ e1, X @ e2], -1)
    ax.add_patch(Circle((0, 0), 1, facecolor="#F4F4F4", edgecolor="0.25", lw=1.0, zorder=0))
    phi = np.linspace(0, 2 * np.pi, 361)
    _line(ax, proj, np.stack([np.cos(phi), np.sin(phi), 0 * phi], -1), d, color="0.78", lw=0.7, zorder=1)
    for lon in (-60, 60, 180):
        _line(ax, proj, meridian(lon), d, color="0.35", lw=0.8, ls=(0, (4, 3)), zorder=1.5)
    for k, (c, V) in enumerate(P):
        B = boundary(V); C = clip_front(B, d)
        if C is not None and len(C) > 2:
            ax.add_patch(Polygon(proj(C), closed=True, facecolor=PALETTE[k], alpha=0.85,
                                 edgecolor="none", zorder=2))
        _line(ax, proj, np.vstack([B, B[:1]]), d, color="k", lw=1.2, zorder=3)
        if C is not None and len(C) > 2:
            Q = proj(C); x, y = Q[:, 0], Q[:, 1]
            cr = x * np.roll(y, -1) - np.roll(x, -1) * y; area = cr.sum() / 2
            if abs(area) > 0.12 and c @ d > -0.3:
                gx = ((x + np.roll(x, -1)) * cr).sum() / (6 * area)
                gy = ((y + np.roll(y, -1)) * cr).sum() / (6 * area)
                if c @ d > 0.3:
                    gx, gy = proj(c)
                ax.text(gx, gy, labels[k], ha="center", va="center", fontsize=9.5, zorder=5)
    if ghost is not None:
        B = boundary(ghost[1])
        _line(ax, proj, np.vstack([B, B[:1]]), d, color="0.15", lw=1.0, ls=(0, (2, 2)), zorder=4)
    for p in (Z, -Z):
        if p @ d > 1e-9:
            ax.plot(*proj(p), marker="o", ms=4, color="k", zorder=6)
    ax.set_xlim(-1.06, 1.06); ax.set_ylim(-1.06, 1.06)
    ax.set_aspect("equal"); ax.axis("off")
    if title:
        ax.set_title(title, fontsize=9.5)

def save(fig, name):
    fig.savefig(os.path.join(FIGDIR, f"{name}.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join("/tmp", f"{name}.png"), bbox_inches="tight", dpi=110)
    plt.close(fig); print("wrote", name)

def main():
    di = check_packing(ICO, "icosahedral"); dm = check_packing(MIX, "mixed")
    assert np.allclose(di, [-S5 / 5] * 3) and np.allclose(dm, sorted([-S5 / 5, S5 / 15 - 2 / 3, S5 / 15 - 2 / 3]))
    Li, Lm = lean_models()
    assert congruent(ICO, Li) and congruent(MIX, Lm) and not congruent(ICO, Lm)
    print("lune-frame packings are rotations of the Lean icosahedralPacking / mixedPacking")

    side = unit([math.cos(math.radians(240)), math.sin(math.radians(240)), 0.12])
    fig, axs = plt.subplots(2, 3, figsize=(9.2, 6.4))
    draw(axs[0, 0], ICO, Z, title="Icosahedral, seen from the pole $W$")
    draw(axs[0, 1], ICO, -Z, title="Icosahedral, seen from $-W$\n(four empty faces)")
    draw(axs[0, 2], ICO, side, title="Icosahedral, facing lune $L_2$")
    draw(axs[1, 0], MIX, Z, ghost=ICO[2], title="Mixed, seen from the pole $W$")
    draw(axs[1, 1], MIX, -Z, title="Mixed, seen from $-W$")
    draw(axs[1, 2], MIX, side, ghost=ICO[2], title="Mixed, facing lune $L_2$")
    save(fig, "fig_pent_n3")

    # equal-area lune map: x = longitude, y = height z
    fig, axs = plt.subplots(1, 2, figsize=(9.2, 2.9))
    lon = np.linspace(-180, 180, 1441); zz = np.linspace(-1, 1, 721)
    Lg, Zg = np.meshgrid(np.radians(lon), zz)
    X = np.stack([np.sqrt(1 - Zg ** 2) * np.cos(Lg), np.sqrt(1 - Zg ** 2) * np.sin(Lg), Zg], -1).reshape(-1, 3)
    h0, h1 = math.sin(LAM), math.sqrt((5 + 2 * S5) / 15)
    for ax, P, ttl in ((axs[0], ICO, "Icosahedral"), (axs[1], MIX, "Mixed")):
        img = np.ones((X.shape[0], 4)); img[:, :3] = 0.96
        for k, (c, V) in enumerate(P):
            img[inside(c, V, X, 0), :3] = matplotlib.colors.to_rgb(PALETTE[k])
        ax.imshow(img.reshape(len(zz), len(lon), 4), extent=(-180, 180, -1, 1), origin="lower",
                  aspect="auto", interpolation="nearest")
        for b in (-60, 60, 180, -180):
            ax.axvline(b, color="k", lw=1.0, ls="--")
        top = ax.secondary_xaxis("top")
        top.set_xticks([-120, 0, 120]); top.set_xticklabels(["$L_2$", "$L_0$", "$L_1$"])
        top.tick_params(length=0, labelsize=9, labelcolor="0.25")
        for k, (c, V) in enumerate(P):
            ax.text(math.degrees(math.atan2(c[1], c[0])), c[2], f"$P_{k}$", ha="center", va="center", fontsize=10)
        ax.set_xticks([-180, -120, -60, 0, 60, 120, 180]); ax.set_xlabel("longitude (deg)")
        ax.set_yticks([-1, -h1, -h0, h0, h1, 1])
        ax.set_yticklabels(["$-1$", "$-h_1$", "$-h_0$", "$h_0$", "$h_1$", "1"])
        ax.set_ylabel("height $z$"); ax.set_title(ttl + ": the three $120^\\circ$ lunes", fontsize=9.5, pad=16)
    save(fig, "fig_pent_n3_lunes")

if __name__ == "__main__":
    main()
