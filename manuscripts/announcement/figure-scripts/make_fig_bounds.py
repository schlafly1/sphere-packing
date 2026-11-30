# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""fig_bounds.pdf: area and inscribed-circle (Tammes) bounds on theta*(N) for triangles, with the known values.
Adapted from the earlier summary/figures/make_figures.py; only the legend wording changed.
Usage: python3 make_fig_bounds.py   (writes fig_bounds.pdf in ../figures/)"""
import math, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__))
FIGDIR = os.path.normpath(os.path.join(HERE, "..", "figures"))
plt.rcParams.update({"font.size": 10, "font.family": "serif", "mathtext.fontset": "cm", "pdf.fonttype": 42})
PALETTE = ["#4C72B0", "#DD8452", "#55A868", "#C44E52", "#8172B3"]
tammes_d = {2: 180, 3: 120, 4: math.degrees(math.acos(-1 / 3)), 5: 90, 6: 90, 7: 77.8695421,
            8: 74.8584922, 9: 70.5287794, 10: 66.1468220, 11: 63.4349488, 12: 63.4349488}
Ns = np.arange(2, 13)
area = 60 + 240 / Ns
tam = [2 * math.degrees(math.acos(math.sqrt(3) / 2 * math.cos(math.radians(tammes_d[n] / 2)))) for n in Ns]
fig, ax = plt.subplots(figsize=(7.2, 4.0))
ax.plot(Ns, area, "-o", color=PALETTE[0], ms=4, label="area bound $60^\\circ+240^\\circ/N$")
ax.plot(Ns, tam, "-s", color=PALETTE[1], ms=4, label="inscribed-circle (Tammes) bound")
known = {2: 180, 3: 120, 4: 120, 5: 98.2132107, 8: 90}
ax.plot(list(known), list(known.values()), "*", color=PALETTE[3], ms=13, label="proved maximum $\\theta^*(N)$", zorder=5)
ax.plot([6], [96.0002279], "D", color=PALETTE[2], ms=7,
        label="$N=6$: candidate, a certified local maximum\n(global search not yet run)", zorder=5)
ax.plot([7], [90], "v", color="k", mfc="w", ms=8, label="$N=7$: $90^\\circ$ lower bound\n(conjectured maximum)", zorder=5)
for n, v in known.items():
    ax.annotate(f"{v:.4g}$^\\circ$", (n, v), textcoords="offset points", xytext=(6, 4), fontsize=8)
ax.annotate("96.0002$^\\circ$", (6, 96.0002), textcoords="offset points", xytext=(-48, -12), fontsize=8)
ax.set_xlabel("number of triangles $N$"); ax.set_ylabel("interior angle $\\theta$ (deg)")
ax.set_xticks(Ns); ax.set_ylim(70, 185); ax.grid(alpha=0.3)
ax.legend(fontsize=8, loc="upper right")
fig.savefig(os.path.join(FIGDIR, "fig_bounds.pdf"), bbox_inches="tight")
print("wrote fig_bounds.pdf")
