"""
generate_figures.py - Generate publication-quality figures (PNG + PDF) for
the N=5 equilateral spherical triangles paper in sphere-triangles/figures/:

  1. fig1_optimal_k23.png / .pdf : Multi-view (3D perspective, North-Pole C_3 view,
     Equatorial view, and annotated K_{2,3} bipartite contact & incidence graph)
     of the optimal C_{3h} configuration at theta* = arccos(-1/7) ~= 98.2132107 deg.
  2. fig2_local_maxima.png / .pdf : Side-by-side 3D views and contact graphs of
     all three local maxima discovered in the 392-start SLSQP survey
     (98.2132107 deg, 97.6283722 deg, 97.6247189 deg).
  3. fig3_proof_architecture.png / .pdf : Diagram of the three-pillar computer-assisted
     proof architecture and nested domain decomposition (8-D global far search
     outside 6.0 deg collar -> collar peel 6.0 deg to 2.62 deg -> Stage 1 & 2
     spin bridge [-60 deg, 60 deg]^4 to [-2.65 deg, 2.65 deg]^12 -> exact Q(sqrt(3))
     Positivstellensatz certificate on [-3.00 deg, 3.00 deg]^12).
"""
import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Circle, FancyArrowPatch
from mpl_toolkits.mplot3d.art3d import Poly3DCollection, Line3DCollection


COLORS = ["#2563EB", "#DC2626", "#059669", "#D97706", "#7C3AED"]
LABELS_OPT = [r"$T_N$", r"$T_S$", r"$E_0$", r"$E_1$", r"$E_2$"]


def _patch_faces(V, k=16, radius=1.002, light_dir=np.array([0.35, -0.45, 0.82])):
    V = np.asarray(V, dtype=float)
    if np.linalg.det(V) < 0:
        V = V[[0, 2, 1]]
    light_dir = light_dir / np.linalg.norm(light_dir)

    def pt(i, j):
        p = V[0] * (k - i - j) / k + V[1] * i / k + V[2] * j / k
        return (p / np.linalg.norm(p)) * radius

    polys = []
    normals = []
    for i in range(k):
        for j in range(k - i):
            p0, p1, p2 = pt(i, j), pt(i + 1, j), pt(i, j + 1)
            polys.append([p0, p1, p2])
            n = (p0 + p1 + p2) / 3.0
            normals.append(n / np.linalg.norm(n))
            if i + j < k - 1:
                p3 = pt(i + 1, j + 1)
                polys.append([p1, p3, p2])
                n2 = (p1 + p3 + p2) / 3.0
                normals.append(n2 / np.linalg.norm(n2))
    return polys, np.array(normals)


def _shade_colors(base_hex, normals, light_dir=np.array([0.35, -0.45, 0.82])):
    light_dir = light_dir / np.linalg.norm(light_dir)
    rgb = np.array(matplotlib.colors.to_rgb(base_hex))
    dots = np.clip(normals @ light_dir, -1.0, 1.0)
    intensity = 0.62 + 0.36 * np.maximum(0.0, dots) + 0.08 * np.maximum(0.0, -dots)
    shaded = np.clip(rgb[None, :] * intensity[:, None], 0.0, 1.0)
    alpha = np.full((len(normals), 1), 0.96)
    return np.hstack([shaded, alpha])


def _arc_segments(V, m=48, radius=1.006):
    segs = []
    for i in range(3):
        a, b = V[i], V[(i + 1) % 3]
        pts = []
        for s in np.linspace(0.0, 1.0, m):
            p = (1.0 - s) * a + s * b
            pts.append((p / np.linalg.norm(p)) * radius)
        for q in range(m - 1):
            segs.append([pts[q], pts[q + 1]])
    return segs


def draw_sphere_packing(ax, V_all, inc_pts, elev=24, azim=35, title="", colors=COLORS):
    # Underlying unit sphere
    u, v = np.mgrid[0 : 2 * np.pi : 64j, 0 : np.pi : 32j]
    xs = 0.988 * np.cos(u) * np.sin(v)
    ys = 0.988 * np.sin(u) * np.sin(v)
    zs = 0.988 * np.cos(v)
    ax.plot_surface(xs, ys, zs, color="#E2E8F0", alpha=0.92, linewidth=0, shade=True, zorder=1)

    # Subtle equator + prime meridian
    ang = np.linspace(0, 2 * np.pi, 120)
    ax.plot(0.994 * np.cos(ang), 0.994 * np.sin(ang), np.zeros_like(ang), color="#94A3B8", lw=0.6, ls="--")

    # View-dependent light direction
    el_r, az_r = math.radians(elev + 20), math.radians(azim - 25)
    light_dir = np.array([math.cos(el_r) * math.cos(az_r), math.cos(el_r) * math.sin(az_r), math.sin(el_r)])

    for i, V in enumerate(V_all):
        polys, norms = _patch_faces(V, k=16, radius=1.002, light_dir=light_dir)
        fcols = _shade_colors(colors[i % len(colors)], norms, light_dir=light_dir)
        ax.add_collection3d(Poly3DCollection(polys, facecolors=fcols, edgecolors="none", zorder=2))
        ax.add_collection3d(Line3DCollection(_arc_segments(V, m=44, radius=1.007), colors="#0F172A", lw=1.35, zorder=3))

    if inc_pts is not None and len(inc_pts) > 0:
        pts = np.asarray(inc_pts, dtype=float) * 1.015
        ax.scatter(
            pts[:, 0],
            pts[:, 1],
            pts[:, 2],
            s=34,
            c="#FACC15",
            edgecolors="#0F172A",
            linewidths=0.9,
            depthshade=False,
            zorder=10,
        )

    ax.set_box_aspect((1, 1, 1))
    lim = 0.80
    ax.set_xlim(-lim, lim)
    ax.set_ylim(-lim, lim)
    ax.set_zlim(-lim, lim)
    ax.set_axis_off()
    ax.view_init(elev=elev, azim=azim)
    if title:
        ax.set_title(title, fontsize=10.5, fontweight="bold", pad=2, color="#0F172A")


def generate_fig1(cfg_opt, out_dir):
    fig = plt.figure(figsize=(15.5, 4.3), dpi=220)
    fig.patch.set_facecolor("white")

    V_opt = np.asarray(cfg_opt["vertices"], dtype=float)
    inc_pts = [inc["point"] for inc in cfg_opt["incidences"]]

    views = [
        (24, 38, "(a) Perspective View (elev 24°, azim 38°)"),
        (88, -90, "(b) North-Pole View (C₃ Symmetry)"),
        (4, 30, "(c) Equatorial Bipyramid View (C_h Mirror)"),
    ]
    for idx, (el, az, title) in enumerate(views):
        ax = fig.add_subplot(1, 4, idx + 1, projection="3d")
        draw_sphere_packing(ax, V_opt, inc_pts, elev=el, azim=az, title=title)

    # Panel (d): K_{2,3} Bipartite Contact Graph
    ax4 = fig.add_subplot(1, 4, 4)
    ax4.set_xlim(-1.25, 1.25)
    ax4.set_ylim(-1.15, 1.15)
    ax4.set_aspect("equal")
    ax4.axis("off")
    ax4.set_title(r"(d) Contact Graph $K_{2,3}$ (12 Incidences)", fontsize=10.5, fontweight="bold", pad=8, color="#0F172A")

    pos = {
        0: (-0.62, 0.55),   # T_N
        1: (-0.62, -0.55),  # T_S
        2: (0.62, 0.72),    # E_0
        3: (0.62, 0.00),    # E_1
        4: (0.62, -0.72),   # E_2
    }

    for p_idx in [0, 1]:
        for e_idx in [2, 3, 4]:
            x0, y0 = pos[p_idx]
            x1, y1 = pos[e_idx]
            ax4.plot([x0, x1], [y0, y1], color="#334155", lw=2.2, zorder=1)
            mx, my = 0.5 * (x0 + x1), 0.5 * (y0 + y1)
            ax4.scatter([mx], [my], s=42, c="#FACC15", edgecolors="#0F172A", lw=0.8, zorder=3)

    node_sub = ["(deg 3)", "(deg 3)", "(deg 2)", "(deg 2)", "(deg 2)"]
    for i, (x, y) in pos.items():
        circ = Circle((x, y), 0.21, facecolor=COLORS[i], edgecolor="#0F172A", lw=1.6, zorder=4)
        ax4.add_patch(circ)
        ax4.text(x, y + 0.02, LABELS_OPT[i], color="white", fontsize=11, fontweight="bold", ha="center", va="center", zorder=5)
        ax4.text(x, y - 0.30, node_sub[i], color="#334155", fontsize=8.5, ha="center", va="top")

    ax4.text(
        0.0,
        -1.08,
        "Each solid edge = partial edge-on-edge contact\n(2 vertex-on-edge incidences × 6 = 12 scalar constraints)",
        fontsize=8.3,
        color="#334155",
        ha="center",
        va="center",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#F8FAFC", edgecolor="#CBD5E1"),
    )

    fig.suptitle(
        r"Optimal $N=5$ Spherical Triangle Packing: $C_{3h} / K_{2,3}$ Bipyramid at $\theta^*(5) = \arccos(-1/7) \approx 98.2132107^\circ$ ($R = 60^\circ$, $\cos a = -1/8$)",
        fontsize=12.5,
        fontweight="bold",
        y=0.99,
        color="#0F172A",
    )
    plt.tight_layout(rect=[0, 0, 1, 0.94])
    for ext in ("png", "pdf"):
        p = os.path.join(out_dir, f"fig1_optimal_k23.{ext}")
        fig.savefig(p, dpi=220, bbox_inches="tight")
        print("Wrote", p)
    plt.close(fig)


def generate_fig2(configs, out_dir):
    fig = plt.figure(figsize=(15.0, 8.2), dpi=220)
    fig.patch.set_facecolor("white")

    titles = [
        r"1. Global Maximum ($C_{3h}$ Bipyramid)" + "\n" + r"$\theta^* = \arccos(-1/7) \approx 98.2132107^\circ$ (285/392 runs)",
        r"2. Second Local Maximum ($4+1$ Band)" + "\n" + r"$\theta_2 \approx 97.6283722^\circ$ (43/392 runs, $C_1$)",
        r"3. Third Local Maximum ($K_5 \setminus 2e$)" + "\n" + r"$\theta_3 \approx 97.6247189^\circ$ (64/392 runs, $C_1$)",
    ]
    sub_notes = [
        "6 edge-edge contacts (12 incidences)\nContact graph $K_{2,3}$, degrees (3, 3, 2, 2, 2)",
        "5 edge-edge + 2 vertex-edge contacts (12 incidences)\n7 edges (5-cycle + 2 chords), degrees (3, 3, 3, 3, 2)",
        "4 edge-edge + 4 vertex-edge contacts (12 incidences)\n8 edges ($K_5$ minus 2 disjoint edges), degrees (4, 3, 3, 3, 3)",
    ]

    for col, cfg in enumerate(configs):
        V_all = np.asarray(cfg["vertices"], dtype=float)
        inc_pts = [inc["point"] for inc in cfg["incidences"]]
        ax3d = fig.add_subplot(2, 3, col + 1, projection="3d")
        draw_sphere_packing(ax3d, V_all, inc_pts, elev=25, azim=35, title=titles[col])

        # Bottom row: Contact graph diagram
        axg = fig.add_subplot(2, 3, col + 4)
        axg.set_xlim(-1.35, 1.35)
        axg.set_ylim(-1.30, 1.20)
        axg.set_aspect("equal")
        axg.axis("off")

        if col == 0:
            pos = {0: (-0.65, 0.50), 1: (-0.65, -0.50), 2: (0.65, 0.68), 3: (0.65, 0.0), 4: (0.65, -0.68)}
            lbls = LABELS_OPT
        else:
            # Pentagon layout for 5-vertex graphs
            pos = {}
            for k in range(5):
                ang = math.pi / 2 + 2 * math.pi * k / 5
                pos[k] = (0.78 * math.cos(ang), 0.78 * math.sin(ang) - 0.05)
            lbls = [f"$T_{k}$" for k in range(5)]

        degs = [0] * 5
        for i, j, ctype in cfg["contacts"]:
            degs[i] += 1
            degs[j] += 1
            x0, y0 = pos[i]
            x1, y1 = pos[j]
            if "collinear" in ctype:
                axg.plot([x0, x1], [y0, y1], color="#1E293B", lw=2.5, ls="-", zorder=2)
                mx, my = 0.5 * (x0 + x1), 0.5 * (y0 + y1)
                axg.scatter([mx], [my], s=36, c="#FACC15", edgecolors="#0F172A", lw=0.8, zorder=3)
            else:
                axg.plot([x0, x1], [y0, y1], color="#DC2626", lw=1.8, ls="--", zorder=1)

        for k in range(5):
            x, y = pos[k]
            circ = Circle((x, y), 0.19, facecolor=COLORS[k], edgecolor="#0F172A", lw=1.5, zorder=4)
            axg.add_patch(circ)
            axg.text(x, y, lbls[k], color="white", fontsize=10.5, fontweight="bold", ha="center", va="center", zorder=5)

        axg.text(
            0.0,
            -1.15,
            sub_notes[col] + "\nSolid line = edge-on-edge (2 inc.) · Dashed red = vertex-on-edge (1 inc.)",
            fontsize=8.3,
            color="#334155",
            ha="center",
            va="center",
            bbox=dict(boxstyle="round,pad=0.35", facecolor="#F8FAFC", edgecolor="#CBD5E1"),
        )

    fig.suptitle(
        "Comparison of the Three Apparent Local Maxima for Packing Five Congruent Equilateral Spherical Triangles on $S^2$",
        fontsize=13,
        fontweight="bold",
        y=0.98,
        color="#0F172A",
    )
    plt.tight_layout(rect=[0, 0, 1, 0.94])
    for ext in ("png", "pdf"):
        p = os.path.join(out_dir, f"fig2_local_maxima.{ext}")
        fig.savefig(p, dpi=220, bbox_inches="tight")
        print("Wrote", p)
    plt.close(fig)


def generate_fig3(out_dir):
    fig, ax = plt.subplots(figsize=(14.2, 6.8), dpi=220)
    fig.patch.set_facecolor("white")
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 56)
    ax.axis("off")

    ax.text(
        50,
        53.2,
        r"Computer-Assisted Proof Architecture: Global-to-Local Domain Decomposition at $\theta^* = \arccos(-1/7) \approx 98.2132107^\circ$",
        fontsize=13,
        fontweight="bold",
        ha="center",
        va="center",
        color="#0F172A",
    )
    ax.text(
        50,
        50.3,
        r"Complete partition of the 12-dimensional configuration space $\mathcal{C}_5 = \mathrm{SO}(3)^5 / \mathrm{SO}(3)$ modulo $S_5$ relabelling and $D_3$ symmetry",
        fontsize=9.8,
        ha="center",
        va="center",
        color="#475569",
    )

    boxes = [
        {
            "x": 2.5,
            "y": 14.0,
            "w": 21.5,
            "h": 32.5,
            "fc": "#EFF6FF",
            "ec": "#2563EB",
            "title": "Pillar 3A: Global Far Search\n(8-D Centre Space)",
            "code": "python/n5_far.py (--collar-deg 6.0)",
            "domain": r"Domain: $\max_{k<7} |c_k - c_k^*| \geq 6.0^\circ$" + "\n" + r"Spins $\tilde{\phi}_i \in [0^\circ, 120^\circ)^4$ eliminated",
            "bullets": [
                "• Geodesic parallel-transport spin frames",
                "• Min-pair pin $t_1 = d_{\\min} \\in [2r, 90^\\circ]$",
                "• 4-corner/4-edge quasiconvex CSP tightening",
                "• Hierarchical $O(1)$ tables $G_1(36)\\to G_2(108)\\to G_3(216)$",
                "• Correlated South-Pole star AC-3 ($M=648$)",
            ],
            "result": "13,235,121 boxes processed\n0 survivors outside 6.0° collar\n(100.00000% tree, 19,052.58 s / 24w)",
            "res_bg": "#DBEAFE",
        },
        {
            "x": 27.0,
            "y": 14.0,
            "w": 21.5,
            "h": 32.5,
            "fc": "#ECFDF5",
            "ec": "#059669",
            "title": "Pillar 3B: Collar Peeling\n(6.0° → 2.62° Annulus)",
            "code": "python/n5_far.py (collar_peel)",
            "domain": r"Domain: $2.62^\circ < \max_{k<7} |c_k - c_k^*| \leq 6.0^\circ$" + "\n" + r"(55,129 collar boxes from Pillar 3A)",
            "bullets": [
                "• Exact 2-stage midpoint spin pruner",
                "  ($M = 216 \\to 648$, $w_\\phi = 0.0926^\\circ$)",
                "• Exact South-Pole star contraction",
                "• 2-stage $4\\times 3$ equatorial sub-cell",
                "  float64 refinement + 3-ring AC-3",
            ],
            "result": "160,542 boxes processed\n0 survivors in (2.62°, 6.0°]\n(100.00000% peeled, 110.54 s / 24w)",
            "res_bg": "#D1FAE5",
        },
        {
            "x": 51.5,
            "y": 14.0,
            "w": 21.5,
            "h": 32.5,
            "fc": "#FFFBEB",
            "ec": "#D97706",
            "title": "Pillar 2A: 2-Stage Spin Bridge\n([-60°, 60°]⁴ → [-2.65°, 2.65°]¹²)",
            "code": "python/n5_local.py (Stages 1 & 2)",
            "domain": r"Domain: $|b_S|,|c_S|,|a_m|,|b_m| \leq 2.65^\circ$" + "\n" + r"Spins $(a_S, c_0, c_1, c_2) \in [-60^\circ, 60^\circ]^4$",
            "bullets": [
                "• Exact $Q = R_z(30^\\circ)\\mathrm{diag}(1,-1,1)$",
                "  isometry (zero nonlinear distortion)",
                "• Stage 1 (9 steps): contracts spins to",
                "  125 $S$-boxes × 41 $E$-boxes; certifies all",
                "  24 non-touching edges $\\leq -0.2748 < 0$",
                "• Stage 2 (13 steps): paired $N+S$ gradient",
                "  cancellation prunes spins $> 2.65^\\circ$",
            ],
            "result": "13 bisection steps (0.67 s)\n0 survivors outside [-2.65°, 2.65°]¹²\nAll 12 incidences g_k(x) ≥ 0 active",
            "res_bg": "#FEF3C7",
        },
        {
            "x": 76.0,
            "y": 14.0,
            "w": 21.5,
            "h": 32.5,
            "fc": "#F5F3FF",
            "ec": "#7C3AED",
            "title": "Pillar 2B & 1: Exact Local Proof\n([-3.00°, 3.00°]¹² Cube & x = 0)",
            "code": "python/n5_local.py & n5_exact_verify.py",
            "domain": r"Domain: Single unsplit 12-D cube" + "\n" + r"$x \in [-3.00^\circ, 3.00^\circ]^{12} \supset [-2.65^\circ, 2.65^\circ]^{12}$",
            "bullets": [
                "• Rank-11 Jacobian $J$, 1-D $C_3$ flex $d$,",
                "  positive stress $\\lambda = (1^6, 6^6)^T$, $\\kappa = \\frac{105\\sqrt{3}}{44}$",
                "• Positivstellensatz $\\Lambda(x) = \\lambda - K_0 x$ in",
                "  $\\mathbb{Q}(\\sqrt{3})$ cancels cross-term & cubic flex",
                "• 120-bit interval check (`mpmath.iv`) +",
                "  exact Leibniz $D^4 g_k$ bound ($c_4 = \\sqrt{3}/32$)",
            ],
            "result": "det₂(M) = 1.9316 > 0 on [-2.65°]¹²\ndet₂(M) = 0.2760 > 0 on [-3.00°]¹²\nUnique survivor: x = 0 (exact K_{2,3})",
            "res_bg": "#EDE9FE",
        },
    ]

    for b in boxes:
        rect = FancyBboxPatch(
            (b["x"], b["y"]),
            b["w"],
            b["h"],
            boxstyle="round,pad=0.6,rounding_size=1.2",
            facecolor=b["fc"],
            edgecolor=b["ec"],
            linewidth=2.0,
        )
        ax.add_patch(rect)
        cx = b["x"] + 0.5 * b["w"]
        ax.text(cx, b["y"] + b["h"] - 2.2, b["title"], fontsize=10.2, fontweight="bold", ha="center", va="top", color="#0F172A")
        ax.text(
            cx,
            b["y"] + b["h"] - 6.0,
            b["code"],
            fontsize=8.2,
            family="monospace",
            ha="center",
            va="top",
            color=b["ec"],
            bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor=b["ec"], lw=0.8),
        )
        ax.text(cx, b["y"] + b["h"] - 9.0, b["domain"], fontsize=8.4, ha="center", va="top", color="#1E293B")

        y_cur = b["y"] + b["h"] - 13.5
        for line in b["bullets"]:
            ax.text(b["x"] + 0.8, y_cur, line, fontsize=8.0, ha="left", va="top", color="#334155")
            y_cur -= 2.15

        res_box = FancyBboxPatch(
            (b["x"] + 0.9, b["y"] + 0.9),
            b["w"] - 1.8,
            5.8,
            boxstyle="round,pad=0.3,rounding_size=0.7",
            facecolor=b["res_bg"],
            edgecolor=b["ec"],
            linewidth=1.2,
        )
        ax.add_patch(res_box)
        ax.text(cx, b["y"] + 3.8, b["result"], fontsize=8.2, fontweight="bold", ha="center", va="center", color="#0F172A")

    # Arrows connecting the stages
    for x_start in (24.2, 48.7, 73.2):
        arr = FancyArrowPatch(
            (x_start, 30.0),
            (x_start + 2.6, 30.0),
            arrowstyle="-|>,head_length=6,head_width=4",
            linewidth=2.2,
            color="#334155",
        )
        ax.add_patch(arr)

    # Bottom summary banner showing strict nesting margins
    banner = FancyBboxPatch(
        (2.5, 2.2),
        95.0,
        9.0,
        boxstyle="round,pad=0.5,rounding_size=1.0",
        facecolor="#F8FAFC",
        edgecolor="#64748B",
        linewidth=1.5,
    )
    ax.add_patch(banner)
    ax.text(
        50.0,
        8.4,
        r"Strict Overlap & Safety Margins Across All Hand-Off Boundaries (Concentric Monotonicity $\theta \geq \theta^* \Rightarrow \mathrm{Infeasible}$):",
        fontsize=9.6,
        fontweight="bold",
        ha="center",
        va="center",
        color="#0F172A",
    )
    ax.text(
        50.0,
        5.0,
        r"$\mathcal{C}_5 \setminus B_\infty(c^*, 6.0^\circ)$ [0 survivors]  $\longrightarrow$  "
        r"$B_\infty(c^*, 6.0^\circ) \setminus B_\infty(c^*, 2.62^\circ)$ [0 survivors]  $\subsetneq$  "
        r"Bridge Collar $2.65^\circ \times [-60^\circ, 60^\circ]^4 \to [-2.65^\circ, 2.65^\circ]^{12}$ [0 survivors]  $\subsetneq$  "
        r"Positivstellensatz Cube $[-3.00^\circ, 3.00^\circ]^{12}$ [Unique Point $x=0$]",
        fontsize=8.7,
        ha="center",
        va="center",
        color="#1E293B",
    )

    plt.tight_layout()
    for ext in ("png", "pdf"):
        p = os.path.join(out_dir, f"fig3_proof_architecture.{ext}")
        fig.savefig(p, dpi=220, bbox_inches="tight")
        print("Wrote", p)
    plt.close(fig)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    repo = os.path.dirname(here)
    best_path = os.path.join(repo, "results", "n5", "n5_best.json")
    out_dir = here
    os.makedirs(out_dir, exist_ok=True)

    with open(best_path) as f:
        data = json.load(f)

    configs = data["local_optima_configs"]
    generate_fig1(configs[0], out_dir)
    generate_fig2(configs, out_dir)
    generate_fig3(out_dir)


if __name__ == "__main__":
    main()
