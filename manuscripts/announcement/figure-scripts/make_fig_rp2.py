# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Figures for the RP^2 section: N=2 shared/mixed pairs and N=3 fan vs pinwheel.

Each RP^2 triangle T is drawn together with its antipode -T (lighter shade) in an orthographic
view of the front hemisphere, so every point of RP^2 appears (once, up to the boundary circle).
Run: python make_fig_rp2.py  (writes fig_rp2_n2.pdf, fig_rp2_n3.pdf in ../figures/)
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
import matplotlib.colors as mc

HERE = os.path.dirname(os.path.abspath(__file__))
FIGDIR = os.path.normpath(os.path.join(HERE, "..", "figures"))

COLS = ["#1f77b4", "#ff7f0e", "#2ca02c"]

def unit(v):
    v = np.asarray(v, float); return v / np.linalg.norm(v)

def frame(d):
    d = unit(d)
    a = np.array([0, 0, 1.0]) if abs(d[2]) < 0.9 else np.array([1.0, 0, 0])
    e1 = unit(np.cross(a, d)); e2 = np.cross(d, e1)
    return d, e1, e2

def lighten(c, f):
    r, g, b = mc.to_rgb(c); return (1 - f + f * r, 1 - f + f * g, 1 - f + f * b)

def draw_tri(ax, V, d, e1, e2, color, n=40, label=None):
    V = [unit(v) for v in V]
    pts = {}
    for i in range(n + 1):
        for j in range(n + 1 - i):
            k = n - i - j
            pts[(i, j)] = unit(i * V[0] + j * V[1] + k * V[2])
    polys = []
    for i in range(n):
        for j in range(n - i):
            tris = [[(i, j), (i + 1, j), (i, j + 1)]]
            if i + j < n - 1:
                tris.append([(i + 1, j), (i + 1, j + 1), (i, j + 1)])
            for t in tris:
                P = [pts[q] for q in t]
                if all(p @ d > 0 for p in P):
                    polys.append([(p @ e1, p @ e2) for p in P])
    ax.add_collection(PolyCollection(polys, facecolors=color, edgecolors=color, linewidths=0.3))
    for a, b in [(0, 1), (1, 2), (2, 0)]:
        s = np.linspace(0, 1, 200)
        arc = np.array([unit((1 - t) * V[a] + t * V[b]) for t in s])
        front = arc @ d > 0
        xy = np.c_[arc @ e1, arc @ e2]
        seg = []
        for f, p in zip(front, xy):
            if f: seg.append(p)
            elif seg:
                ax.plot(*np.array(seg).T, color="k", lw=0.7); seg = []
        if seg: ax.plot(*np.array(seg).T, color="k", lw=0.7)
    if label:
        c = unit(sum(V))
        if c @ d > 0:
            ax.text(c @ e1, c @ e2, label, ha="center", va="center", fontsize=9)

def panel(ax, tris, d, title, labels):
    d, e1, e2 = frame(d)
    ax.add_patch(plt.Circle((0, 0), 1, fill=False, color="0.4", lw=0.8))
    for i, T in enumerate(tris):
        draw_tri(ax, T, d, e1, e2, lighten(COLS[i], 0.85), label=labels[i])
        draw_tri(ax, [-v for v in T], d, e1, e2, lighten(COLS[i], 0.4),
                 label=r"$-$" + labels[i])
    ax.set_xlim(-1.05, 1.05); ax.set_ylim(-1.05, 1.05); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=10)

r = np.radians
ex, ey, ez = np.eye(3)
# N = 2, u = e_z, w = e_y.  Shared: both type A (common vertex u).  Mixed: T0 type A, -T1 type B.
a, b = r(25), r(35)
T0 = [ez, np.array([np.cos(a), np.sin(a), 0]), np.array([-np.sin(a), np.cos(a), 0])]
mT1_shared = [ez, np.array([np.cos(b), -np.sin(b), 0]), np.array([-np.sin(b), -np.cos(b), 0])]
mT1_mixed = [-ey, np.array([np.cos(b), 0, np.sin(b)]), np.array([-np.sin(b), 0, np.cos(b)])]
view = [0.35, 0.25, 1.0]
fig, axs = plt.subplots(1, 2, figsize=(7.0, 3.6))
panel(axs[0], [T0, [-v for v in mT1_shared]], view, "shared vertex (types A, A)",
      [r"$T_1$", r"$T_2$"])
panel(axs[1], [T0, [-v for v in mT1_mixed]], view, "mixed (types A, B)", [r"$T_1$", r"$T_2$"])
fig.tight_layout(); fig.savefig(os.path.join(FIGDIR, "fig_rp2_n2.pdf")); plt.close(fig)

# N = 3: fan (three octants around e_z, one spun) and the exact pinwheel.
s = r(20)
R = np.array([[np.cos(s), -np.sin(s), 0], [np.sin(s), np.cos(s), 0], [0, 0, 1]])
fan = [[ez, ex, ey], [ez, ey, -ex], [ez, R @ -ex, R @ -ey]]
sq = np.sqrt(27985.0)
f0 = np.array([-12, -3, 4]) / 13
f1 = np.array([57, -20, 156]) / sq
f2 = np.array([-388, 2100, 411]) / (13 * sq)
C = lambda v: np.array([v[2], v[0], v[1]])
P1 = [f0, f1, f2]; P2 = [C(v) for v in P1]; P3 = [C(v) for v in P2]
fig, axs = plt.subplots(1, 2, figsize=(7.0, 3.6))
labs = [r"$T_1$", r"$T_2$", r"$T_3$"]
panel(axs[0], fan, [0.3, 0.2, 1.0], "fan (common vertex)", labs)
panel(axs[1], [P1, P2, P3], [1, 1, 1], "pinwheel (no shared vertex)", labs)
fig.tight_layout(); fig.savefig(os.path.join(FIGDIR, "fig_rp2_n3.pdf")); plt.close(fig)
