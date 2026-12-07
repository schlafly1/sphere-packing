# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Figures for four_squares_certified.tex.

usage: python make_figures.py   (from this folder)
Reads ../../results/squares_cert/manifest.sha256.txt and summary.json; writes figures/*.pdf.
"""
import json
import os

import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, '..', '..', 'results', 'squares_cert')
OUT = os.path.join(HERE, 'figures')
os.makedirs(OUT, exist_ok=True)
plt.rcParams.update({'font.size': 10, 'font.family': 'serif'})


def unit(v):
    v = np.asarray(v, float)
    return v / np.linalg.norm(v)


def d2_squares():
    """The D2 candidate of programs/squares/n4_exact.py, numerically."""
    tau = (np.sqrt(5) - 1) / 2
    s2 = np.sqrt(2)
    a, b = tau / s2, np.sqrt(tau)
    c = s2 * (2 - tau) / 2
    d = s2 * (2 - 3 * tau) / 2
    e = (2 - 3 * tau) / np.sqrt(tau)
    sq0 = np.array([[a, b, -a], [-d, -e, -c], [-c, -e, -d], [-a, b, a]])
    sq0 = np.array([unit(v) for v in sq0])
    mats = [np.eye(3), np.diag([1, -1, -1]), np.diag([-1, 1, -1]), np.diag([-1, -1, 1])]
    return [sq0 @ M.T for M in mats]


def slerp(p, q, n):
    w = np.arccos(np.clip(p @ q, -1, 1))
    t = np.linspace(0, 1, n)
    return np.array([(np.sin((1 - x) * w) * p + np.sin(x * w) * q) / np.sin(w) for x in t])


def view_basis(el, az):
    """Orthonormal (right, up, toward-viewer) basis for elevation/azimuth in degrees."""
    el, az = np.radians(el), np.radians(az)
    w = np.array([np.cos(el) * np.cos(az), np.cos(el) * np.sin(az), np.sin(el)])
    r = unit(np.cross([0, 0, 1], w))
    u = np.cross(w, r)
    return r, u, w


def fig_packing():
    sqs = d2_squares()
    R0 = np.arctan(np.sqrt(1 + np.sqrt(5)))
    normals = []
    for V in sqs:  # sanity: circumradius R0 about the normalized vertex mean
        cen = unit(V.sum(0))
        assert np.allclose(np.arccos(V @ cen), R0, atol=1e-12)
        N = np.array([unit(np.cross(V[i], V[(i + 1) % 4])) for i in range(4)])
        N = np.where((N @ cen)[:, None] > 0, N, -N)
        normals.append(N)
    cols = np.array([[0.30, 0.45, 0.69], [0.87, 0.52, 0.32], [0.33, 0.66, 0.41], [0.77, 0.31, 0.32]])
    fig, axs = plt.subplots(1, 2, figsize=(6.4, 3.2))
    n = 700
    g = np.linspace(-1, 1, n)
    X, Y = np.meshgrid(g, -g)
    inside = X ** 2 + Y ** 2 < 1
    Z = np.sqrt(np.clip(1 - X ** 2 - Y ** 2, 0, 1))
    light = unit([-0.4, 0.5, 0.75])
    for ax, (el, az) in zip(axs, [(28, 35), (-25, 215)]):
        r, u, w = view_basis(el, az)
        P = X[..., None] * r + Y[..., None] * u + Z[..., None] * w
        img = np.ones((n, n, 3))
        shade = 0.55 + 0.45 * np.clip(X * light[0] + Y * light[1] + Z * light[2], 0, 1)
        base = np.full((n, n, 3), 0.93)
        for N, col in zip(normals, cols):
            m = np.all(np.einsum('ijk,lk->ijl', P, N) > 0, axis=2)
            base[m] = col
        img[inside] = (base * shade[..., None])[inside]
        ax.imshow(img, extent=(-1, 1, -1, 1))
        for V in sqs:
            for i in range(4):
                e = slerp(V[i], V[(i + 1) % 4], 120)
                ex_, ey_, ez_ = e @ r, e @ u, e @ w
                vis = np.ma.masked_where(ez_ < 0, ex_)
                ax.plot(vis, ey_, color='k', linewidth=0.9)
        t = np.linspace(0, 2 * np.pi, 400)
        ax.plot(np.cos(t), np.sin(t), color='0.3', linewidth=0.8)
        ax.set_xlim(-1.03, 1.03); ax.set_ylim(-1.03, 1.03); ax.set_aspect('equal'); ax.set_axis_off()
    fig.subplots_adjust(left=0.01, right=0.99, top=0.99, bottom=0.01, wspace=0.04)
    fig.savefig(os.path.join(OUT, 'fig_d2_packing.pdf'), dpi=200)
    fig.savefig(os.path.join(OUT, 'fig_d2_packing.png'), dpi=150)
    plt.close(fig)


def read_manifest():
    rows = []
    for ln in open(os.path.join(RES, 'manifest.sha256.txt')):
        if ln.startswith('#'):
            continue
        h, f, b, n, s = ln.split()
        p, c = f.split('/')
        rows.append((p, int(c[6:11]), int(b), int(n), int(s)))
    return rows


def fig_chunks(rows):
    fig, axs = plt.subplots(1, 3, figsize=(7.2, 2.6), gridspec_kw={'width_ratios': [4, 1.6, 1.2]})
    spec = [('pass0_main', 'pass 0: 4096 chunks', 5e6), ('pass1_tail1', 'pass 1: 736', 1e6),
            ('pass2_tail2', 'pass 2: 208', 3e6)]
    for ax, (p, title, cap) in zip(axs, spec):
        r = sorted([x for x in rows if x[0] == p], key=lambda x: x[1])
        idx = np.array([x[1] for x in r]); n = np.array([x[3] for x in r])
        s = np.array([x[4] for x in r])
        ax.scatter(idx[s == 0], n[s == 0], s=2, color='#4c72b0', label='closed')
        ax.scatter(idx[s > 0], n[s > 0], s=8, color='#c44e52', marker='x', label='left open')
        ax.axhline(cap, color='0.5', linestyle=':', linewidth=0.8)
        ax.set_yscale('log'); ax.set_ylim(0.5, 2e7)
        ax.set_title(title, fontsize=9); ax.set_xlabel('chunk index', fontsize=8)
        ax.tick_params(labelsize=7)
    axs[0].set_ylabel('nodes per chunk', fontsize=8)
    axs[0].legend(fontsize=7, loc='upper left', markerscale=2)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, 'fig_chunk_nodes.pdf'))
    plt.close(fig)


def fig_kills():
    S = json.load(open(os.path.join(RES, 'summary.json')))
    kinds = ['cap', 'minpair', 'overlap', 'pairref']
    passes = ['pass0_main', 'pass1_tail1', 'pass2_tail2']
    fig, ax = plt.subplots(figsize=(5.2, 2.6))
    x = np.arange(len(passes)); w = 0.2
    for k, kind in enumerate(kinds):
        ax.bar(x + (k - 1.5) * w, [S['passes'][p]['leaves'][kind] for p in passes], w, label=kind)
    ax.set_yscale('log'); ax.set_xticks(x); ax.set_xticklabels(['pass 0', 'pass 1', 'pass 2'])
    ax.set_ylabel('leaves'); ax.legend(fontsize=8, ncol=4, loc='upper right')
    ax.set_ylim(1e4, 3e8)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, 'fig_kill_counts.pdf'))
    plt.close(fig)


def fig_flow():
    items = [('gauge domain\n$D\\subset\\mathbb{R}^9$', 1.55), ('pass 0\n4096 chunks\ncap $5\\cdot 10^6$', 1.55),
             ('92 open\nboxes', 1.05), ('pass 1\n$92\\times 8=736$\ncap $10^6$', 1.55),
             ('26 open\nboxes', 1.05), ('pass 2\n$26\\times 8=208$\n0 open', 1.55)]
    labels = ['12 splits', '', '3 splits', '', '3 splits']
    gap = (10.4 - sum(w for _, w in items)) / (len(items) - 1)
    fig, ax = plt.subplots(figsize=(7.2, 1.6))
    ax.set_axis_off(); ax.set_xlim(-0.05, 10.45); ax.set_ylim(0.1, 1.65)
    x = 0.0
    right = []
    for k, (t, w) in enumerate(items):
        ax.add_patch(plt.Rectangle((x, 0.25), w, 1.1, fill=False, linewidth=1.0))
        ax.text(x + w / 2, 0.8, t, ha='center', va='center', fontsize=7.5)
        if k:
            xa = right[-1]
            ax.annotate('', xy=(x, 0.8), xytext=(xa, 0.8), arrowprops=dict(arrowstyle='->', lw=0.9))
            if labels[k - 1]:
                ax.text((xa + x) / 2, 1.47, labels[k - 1], ha='center', fontsize=7)
        right.append(x + w)
        x += w + gap
    fig.savefig(os.path.join(OUT, 'fig_passes.pdf'), bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    rows = read_manifest()
    fig_packing()
    fig_chunks(rows)
    fig_kills()
    fig_flow()
    print('wrote', sorted(os.listdir(OUT)))
