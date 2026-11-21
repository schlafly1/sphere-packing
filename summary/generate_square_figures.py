# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Draw the square packings named in summary.tex.

Coordinates for N=3 and N=4 come from docs/viewer/build_viewer.py.
The cube faces are the coordinate squares used in SquaresN6.cubeSquare.
"""
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "docs" / "viewer"))
import build_viewer as bv  # noqa: E402

OUT = Path(__file__).resolve().parent / "figures"
COLORS = ["#2563EB", "#DC2626", "#059669", "#D97706", "#7C3AED", "#0891B2"]


def _square_mesh(verts, n=10, radius=1.004):
    v = [np.asarray(p, dtype=float) for p in verts]
    polys = []
    for i in range(n):
        for j in range(n):
            def point(a, b):
                w00 = (1 - a) * (1 - b)
                w10 = a * (1 - b)
                w11 = a * b
                w01 = (1 - a) * b
                p = w00 * v[0] + w10 * v[1] + w11 * v[2] + w01 * v[3]
                return p / np.linalg.norm(p) * radius

            a0, a1 = i / n, (i + 1) / n
            b0, b1 = j / n, (j + 1) / n
            polys.append([point(a0, b0), point(a1, b0), point(a1, b1), point(a0, b1)])
    return polys


def _hemisphere_mesh(sign, n_th=18, n_ph=36, radius=1.004):
    polys = []
    for i in range(n_th):
        for j in range(n_ph):
            th0 = (math.pi / 2) * i / n_th
            th1 = (math.pi / 2) * (i + 1) / n_th
            ph0 = 2 * math.pi * j / n_ph
            ph1 = 2 * math.pi * (j + 1) / n_ph

            def point(th, ph):
                radial = math.sin(th)
                return np.array(
                    [radial * math.cos(ph), radial * math.sin(ph), sign * math.cos(th)]
                ) * radius

            polys.append([point(th0, ph0), point(th1, ph0), point(th1, ph1), point(th0, ph1)])
    return polys


def _boundary(verts, m=40, radius=1.012):
    segs = []
    v = [np.asarray(p, dtype=float) for p in verts]
    for i in range(4):
        a, b = v[i], v[(i + 1) % 4]
        pts = []
        for s in np.linspace(0.0, 1.0, m):
            p = (1 - s) * a + s * b
            pts.append(p / np.linalg.norm(p) * radius)
        segs.append(pts)
    return segs


def draw(path, squares, elev=22, azim=35, title=""):
    fig = plt.figure(figsize=(4.5, 4.15), dpi=160)
    fig.patch.set_facecolor("white")
    ax = fig.add_subplot(111, projection="3d")
    u, v = np.mgrid[0 : 2 * np.pi : 48j, 0 : np.pi : 24j]
    ax.plot_surface(
        0.985 * np.cos(u) * np.sin(v),
        0.985 * np.sin(u) * np.sin(v),
        0.985 * np.cos(v),
        color="#E2E8F0",
        alpha=0.55,
        linewidth=0,
        shade=True,
    )
    ang = np.linspace(0, 2 * np.pi, 160)
    ax.plot(np.cos(ang), np.sin(ang), np.zeros_like(ang), color="#94A3B8", lw=0.6, ls="--")
    for i, item in enumerate(squares):
        kind, data = item
        color = COLORS[i % len(COLORS)]
        if kind == "hemi":
            polys = _hemisphere_mesh(data)
        else:
            polys = _square_mesh(data)
            for seg in _boundary(data):
                xs, ys, zs = zip(*seg)
                ax.plot(xs, ys, zs, color="#0F172A", lw=0.9)
        ax.add_collection3d(
            Poly3DCollection(polys, facecolor=color, edgecolor="none", alpha=0.88)
        )
    ax.set_box_aspect((1, 1, 1))
    lim = 0.78
    ax.set_xlim(-lim, lim)
    ax.set_ylim(-lim, lim)
    ax.set_zlim(-lim, lim)
    ax.set_axis_off()
    ax.view_init(elev=elev, azim=azim)
    if title:
        ax.set_title(title, fontsize=11, pad=2, color="#0F172A")
    fig.tight_layout()
    fig.savefig(path, bbox_inches="tight", pad_inches=0.02)
    plt.close(fig)


def cube_faces(drop=None):
    h = math.sqrt(2) / 2
    frames = [
        ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
        ((-1, 0, 0), (0, 1, 0), (0, 0, 1)),
        ((0, 1, 0), (0, 0, 1), (1, 0, 0)),
        ((0, -1, 0), (0, 0, 1), (1, 0, 0)),
        ((0, 0, 1), (1, 0, 0), (0, 1, 0)),
        ((0, 0, -1), (1, 0, 0), (0, 1, 0)),
    ]
    faces = []
    for i, (c, e1, e2) in enumerate(frames):
        if drop is not None and i == drop:
            continue
        faces.append(("sq", bv.sq_verts(c, e1, e2, h, h)))
    return faces


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    draw(
        OUT / "fig_sq_n2.pdf",
        [("hemi", 1), ("hemi", -1)],
        elev=18,
        azim=28,
        title="N = 2 hemispheres",
    )
    draw(
        OUT / "fig_sq_n3.pdf",
        [("sq", v) for v in bv.n3_squares()],
        elev=18,
        azim=24,
        title="N = 3 right prism",
    )
    draw(
        OUT / "fig_sq_n4.pdf",
        [("sq", v) for v in bv.n4_squares()],
        elev=20,
        azim=32,
        title="N = 4 candidate",
    )
    draw(OUT / "fig_sq_n6.pdf", cube_faces(), elev=22, azim=38, title="N = 6 cube")
    draw(
        OUT / "fig_sq_n5.pdf",
        cube_faces(drop=0),
        elev=22,
        azim=38,
        title="N = 5, cube minus one face",
    )


if __name__ == "__main__":
    main()
