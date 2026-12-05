"""Figures for the undergraduate article.  Run: venv/bin/python make_figures.py"""
import os, json, math, numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, RegularPolygon, Polygon as MPoly
from sphgeom import *
from configs import *
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm', 'pdf.fonttype': 42})
FD = 'figures/'
C3 = ['#4C72B0', '#DD8452', '#55A868']
PAL = ['#4C72B0', '#DD8452', '#55A868', '#C44E52', '#8172B3', '#937860', '#DA8BC3', '#8C8C8C']
RES = 650
def save(fig, name):
    fig.savefig(FD + name + '.pdf', bbox_inches='tight', pad_inches=0.02, dpi=300)
    fig.savefig(FD + name + '.png', bbox_inches='tight', pad_inches=0.02, dpi=160)
    plt.close(fig)
def cap_radius_from_theta(th):   # inscribed radius of equilateral triangle with angle th
    return math.acos(2 * math.cos(th / 2) / math.sqrt(3))
def R_from_theta(th):
    g = math.cos(th); return math.acos(math.sqrt((1 + g) / (3 * (1 - g))))
def proj(M, p):
    q = M @ unit(p); return q[0], q[1]

# ---------------------------------------------------------------- Fig 1: planar packings
def fig_planar():
    fig, axs = plt.subplots(1, 3, figsize=(6.4, 2.2))
    ax = axs[0]
    for i in range(-1, 6):
        for j in range(-1, 6):
            ax.add_patch(Circle((i, j), 0.5, fc='#c6d4ea', ec='#33415c', lw=0.6))
    ax.set_title('square: density $\\pi/4\\approx0.785$', fontsize=8)
    ax = axs[1]
    for j in range(-1, 7):
        for i in range(-1, 6):
            x = i + 0.5 * (j % 2); y = j * math.sqrt(3) / 2
            ax.add_patch(Circle((x, y), 0.5, fc='#f3cfb4', ec='#6b3d1f', lw=0.6))
    ax.set_title('hexagonal: density $\\pi/\\sqrt{12}\\approx0.907$', fontsize=8)
    ax = axs[2]
    s3 = math.sqrt(3)
    for j in range(-1, 7):
        for i in range(-2, 7):
            x0 = i + 0.5 * (j % 2); y0 = j * s3 / 2
            up = [(x0, y0), (x0 + 1, y0), (x0 + 0.5, y0 + s3 / 2)]
            dn = [(x0 + 1, y0), (x0 + 1.5, y0 + s3 / 2), (x0 + 0.5, y0 + s3 / 2)]
            ax.add_patch(MPoly(up, fc='#c9e3c9', ec='#245524', lw=0.6))
            ax.add_patch(MPoly(dn, fc='#e8f3e8', ec='#245524', lw=0.6))
    ax.set_title('triangles tile: density $1$', fontsize=8)
    for ax in axs:
        ax.set_xlim(0, 4.2); ax.set_ylim(0, 4.2); ax.set_aspect('equal'); ax.axis('off')
    save(fig, 'fig_planar')

# ---------------------------------------------------------------- Fig 2: Tammes caps
def tammes_points():
    eq = [np.array([math.cos(t), math.sin(t), 0]) for t in np.radians([0, 120, 240])]
    tet = [Pp, B0, B1, B2]
    octa = [np.array(v, float) for v in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]]
    p = (1 + 5 ** .5) / 2
    ico = []
    for a in (1, -1):
        for b in (p, -p):
            ico += [np.array([0, a, b]), np.array([a, b, 0]), np.array([b, 0, a])]
    ico = [unit(v) for v in ico]
    return {3: eq, 4: tet, 6: octa, 12: ico}
def min_angle(P):
    return min(math.acos(np.clip(unit(a) @ unit(b), -1, 1)) for i, a in enumerate(P) for b in P[i + 1:])
def fig_tammes():
    T = tammes_points()
    fig, axs = plt.subplots(1, 4, figsize=(6.4, 1.85))
    views = {3: (20, 62), 4: (25, 20), 6: (30, 25), 12: (15, 20)}
    for ax, (N, P) in zip(axs, T.items()):
        r = min_angle(P) / 2
        render(ax, caps=[(c, r, PAL[i % 8], 0.85) for i, c in enumerate(P)], view=views[N], res=RES)
        ax.set_title(f'$N={N}$, $\\psi={math.degrees(2 * r):.2f}^\\circ$', fontsize=8)
    save(fig, 'fig_tammes')

# ---------------------------------------------------------------- Fig 3: equilateral triangles of several sizes
def fig_triangles():
    fig, axs = plt.subplots(1, 4, figsize=(6.4, 1.85))
    view = (20, 25); M = rot_view(*view); c = M[2]
    up = M[1]
    fracs = {70: '1/24', 90: '1/8', 120: '1/4', 150: '3/8'}
    for ax, th in zip(axs, [70, 90, 120, 150]):
        R = R_from_theta(math.radians(th))
        V = regular_polygon(c, R, 3, spin=math.pi / 2, e1=M[0])
        render(ax, polys=[(V, '#C44E52')], view=view, res=RES, grid=True)
        area = 3 * math.radians(th) - math.pi
        assert abs(area / (4 * math.pi) - eval(fracs[th])) < 1e-12
        ax.set_title(f'$\\theta={th}^\\circ$\narea $={fracs[th]}$ of sphere', fontsize=8)
    save(fig, 'fig_triangles')

# ---------------------------------------------------------------- Fig 4: lune and Girard
def fig_girard():
    fig, axs = plt.subplots(1, 2, figsize=(4.6, 2.3))
    view = (20, 22)
    # (a) a lune of angle alpha between meridians at longitudes 0 and 70 degrees
    a0, a1 = math.radians(-10), math.radians(60)
    n0 = np.array([-math.sin(a0), math.cos(a0), 0]); n1 = -np.array([-math.sin(a1), math.cos(a1), 0])
    mer = lambda lo: np.array([[math.cos(t) * math.cos(lo), math.cos(t) * math.sin(lo), math.sin(t)] for t in np.linspace(-math.pi / 2, math.pi / 2, 200)])
    M = render(axs[0], regions=[([n0, n1], '#8172B3', 0.75)], view=view, res=RES,
               extra_arcs=[(mer(a0), dict(color='k', lw=0.9, zorder=4)), (mer(a1), dict(color='k', lw=0.9, zorder=4))],
               points=[(Pp, dict(marker='o', ms=3, color='k', zorder=6))])
    x, y = proj(M, Pp); axs[0].text(x + 0.05, y + 0.04, '$P$', fontsize=9)
    mid = unit([math.cos((a0 + a1) / 2), math.sin((a0 + a1) / 2), 0.35])
    x, y = proj(M, unit([math.cos((a0 + a1) / 2), math.sin((a0 + a1) / 2), 2.6]))
    axs[0].text(x - 0.04, y - 0.2, '$\\alpha$', fontsize=10)
    axs[0].set_title('(a) a lune: area $2\\alpha$', fontsize=10)
    # (b) a spherical triangle ABC with its three lunes
    A = unit([0.95, 0.05, 0.55]); B = unit([0.55, 0.85, -0.15]); C = unit([1.0, -0.55, -0.35])
    def hs(p, q, r):   # normal of great circle pq oriented toward r
        n = unit(np.cross(p, q)); return n if n @ r > 0 else -n
    nAB, nBC, nCA = hs(A, B, C), hs(B, C, A), hs(C, A, B)
    regs = [([nAB, nCA], '#4C72B0', 0.35), ([nAB, nBC], '#DD8452', 0.35), ([nBC, nCA], '#55A868', 0.35),
            ([nAB, nBC, nCA], '#C44E52', 0.9)]
    def gc(n):
        n = unit(n); a = unit(np.cross(n, [0.3, 0.2, 0.9])); b = np.cross(n, a)
        t = np.linspace(0, 2 * math.pi, 400)[:, None]; return np.cos(t) * a + np.sin(t) * b
    M = render(axs[1], regions=regs, view=(10, 8), res=RES,
               extra_arcs=[(gc(n), dict(color='#333333', lw=0.6, zorder=4)) for n in (nAB, nBC, nCA)])
    for p, s, d in [(A, 'A', (0.03, 0.05)), (B, 'B', (0.04, 0.02)), (C, 'C', (0.03, -0.1))]:
        x, y = proj(M, p); axs[1].text(x + d[0], y + d[1], f'${s}$', fontsize=9)
    axs[1].set_title('(b) three lunes at $A,B,C$', fontsize=10)
    save(fig, 'fig_girard')

# ---------------------------------------------------------------- Fig 5: anatomy of a regular polygon, and polarity
def fig_anatomy():
    fig, axs = plt.subplots(1, 2, figsize=(4.6, 2.3))
    view = (0, 20); M = rot_view(*view); c = M[2]
    d, R = 5, math.radians(42)
    V = regular_polygon(c, R, d, spin=math.pi / 2, e1=M[0])
    r = math.atan(math.cos(math.pi / d) * math.tan(R))
    Mid = unit(V[0] + V[1])
    arcs = [(arc(c, V[0]), dict(color='#C44E52', lw=1.4, zorder=6)), (arc(c, Mid), dict(color='#4C72B0', lw=1.4, zorder=6)),
            (arc(Mid, V[0]), dict(color='#55A868', lw=1.8, zorder=6))]
    M = render(axs[0], polys=[(V, '#f6dcb8')], caps=[(c, r, '#9fb6dc', 0.55)], caps_on_top=True, view=view, res=RES, extra_arcs=arcs,
               points=[(p, dict(marker='o', ms=2.5, color='k', zorder=7)) for p in (c, V[0], Mid)])
    for p, s, dd in [(c, 'C', (-0.11, -0.07)), (V[0], 'V', (0.04, 0.02)), (Mid, 'M', (-0.13, 0.03))]:
        x, y = proj(M, p); axs[0].text(x + dd[0], y + dd[1], f'${s}$', fontsize=9)
    axs[0].set_title('(c) $CV=R,\\ CM=r,\\ MV=a/2$', fontsize=10)
    # polarity: tetrahedral face (theta = 120) and its polar triangle (side 60 degrees)
    th = math.radians(120); R = R_from_theta(th)
    P = regular_polygon(c, R, 3, spin=math.pi / 2, e1=M[0])
    Ps = edge_normals(P)
    M = render(axs[1], polys=[(P, '#f6dcb8'), (Ps, '#8172B3')], view=view, res=RES)
    axs[1].text(-0.08, -0.02, '$P^*$', color='w', fontsize=10)
    x, y = proj(M, P[0]); axs[1].text(x - 0.1, y - 0.18, '$P$', fontsize=10)
    axs[1].set_title('(d) $P$ and its polar $P^*$', fontsize=10)
    save(fig, 'fig_anatomy')

# ---------------------------------------------------------------- Fig 6: the two maximal packings of three triangles
def fig_n3():
    fig, axs = plt.subplots(1, 4, figsize=(6.4, 1.85))
    for k, (P, nm) in enumerate([(classI, 'Class I'), (classII, 'Class II')]):
        for j, view in enumerate([(0, 40), (180, -40)]):
            render(axs[2 * k + j], polys=[(T, C3[i]) for i, T in enumerate(P)], view=view, res=RES)
            axs[2 * k + j].set_title(f'{nm}, ' + ('from above' if j == 0 else 'from below'), fontsize=8)
    save(fig, 'fig_n3')

def fig_n3_map():
    """Equal-area map: x = longitude, y = z."""
    fig, axs = plt.subplots(1, 2, figsize=(6.4, 1.9), sharey=True)
    lo = np.linspace(-180, 180, 1441); z = np.linspace(-1, 1, 801)
    L, Z = np.meshgrid(np.radians(lo), z); S = np.sqrt(1 - Z**2)
    X = np.stack([S * np.cos(L), S * np.sin(L), Z], -1)
    for ax, (P, nm) in zip(axs, [(classI, 'Class I'), (classII, 'Class II')]):
        img = np.ones(X.shape[:2] + (3,))
        for i, T in enumerate(P):
            m = np.all(X @ edge_normals(T).T > 0, -1); img[m] = hex2rgb(C3[i])
        ax.imshow(img, extent=(-180, 180, -1, 1), origin='lower', aspect='auto', interpolation='nearest')
        for m_ in (-60, 60, 180, -180):
            ax.axvline(m_, color='k', ls='--', lw=0.7)
        ax.set_xticks([-180, -60, 60, 180]); ax.set_xlabel('longitude (deg)', fontsize=8)
        ax.set_title(nm, fontsize=8)
    axs[0].set_ylabel('height $z$', fontsize=8)
    save(fig, 'fig_n3_map')

# ---------------------------------------------------------------- Fig 7: Tammes configurations that give polygon packings
def ngon_at(c, r, d, toward):
    """Regular d-gon with inradius r centered at c, an edge midpoint facing `toward`."""
    R = math.atan(math.tan(r) / math.cos(math.pi / d))
    return regular_polygon(c, R, d, spin=-math.pi / d, e1=unit(toward) - (unit(toward) @ unit(c)) * unit(c))
def fig_tammes_polys():
    cfgs = []
    eq = [np.array([math.cos(t), math.sin(t), 0]) for t in np.radians([0, 120, 240])]
    cfgs.append(('three squares', eq, 4, math.radians(60), [Pp] * 3, (60, 35)))
    tet = [Pp, B0, B1, B2]
    cfgs.append(('four hexagons', tet, 6, math.acos(-1 / 3) / 2, [B0, Pp, Pp, Pp], (25, 20)))
    five = [Pp, Pm, np.array([1., 0, 0]), np.array([0, 1., 0]), np.array([-1., 0, 0])]
    cfgs.append(('five squares', five, 4, math.radians(45), [np.array([1., 0, 0])] * 2 + [Pp] * 3, (-45, 25)))
    octa = [np.array(v, float) for v in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]]
    cfgs.append(('six octagons', octa, 8, math.radians(45), [Pp] * 4 + [np.array([1., 0, 0])] * 2, (45, 35)))
    fig, axs = plt.subplots(2, 4, figsize=(6.4, 3.5))
    info = []
    for k, (nm, cs, d, r, tow, view) in enumerate(cfgs):
        polys = [ngon_at(c, r, d, t) for c, t in zip(cs, tow)]
        mx, dens = overlap_check(polys, 300000)
        info.append((nm, mx, dens, math.degrees(r)))
        render(axs[0, k], caps=[(c, r, PAL[i], 0.85) for i, c in enumerate(cs)], view=view, res=RES)
        render(axs[1, k], polys=[(V, PAL[i]) for i, V in enumerate(polys)], caps=[(c, r, '#ffffff', 0.35) for c in cs],
               view=view, res=RES)
        axs[0, k].set_title(f'{len(cs)} caps, $r={math.degrees(r):.2f}^\\circ$', fontsize=8)
        axs[1, k].set_title(nm, fontsize=8)
    save(fig, 'fig_tammes_polys')
    return info

# ---------------------------------------------------------------- Fig 8: bounds for triangles
def fig_bounds():
    tammes_d = {2: 180, 3: 120, 4: math.degrees(math.acos(-1 / 3)), 5: 90, 6: 90, 7: 77.8695421,
                8: 74.8584922, 9: 70.5287794, 10: 66.1468220, 11: 63.4349488, 12: 63.4349488}
    Ns = np.arange(2, 13)
    area = 60 + 240 / Ns
    tam = [2 * math.degrees(math.acos(math.sqrt(3) / 2 * math.cos(math.radians(tammes_d[n] / 2)))) for n in Ns]
    fig, ax = plt.subplots(figsize=(3.7, 2.2))
    ax.plot(Ns, area, '-o', color=PAL[0], ms=3, lw=1, label='area bound $60^\\circ+240^\\circ/N$')
    ax.plot(Ns, tam, '-s', color=PAL[1], ms=3, lw=1, label='inscribed-cap (Tammes) bound')
    known = {2: 180, 3: 120, 4: 120, 5: 98.2132107, 8: 90}
    ax.plot(list(known), list(known.values()), '*', color=PAL[3], ms=10, label='known maximum $\\theta^*(N)$', zorder=5)
    for n, v in known.items():
        if n > 2: ax.annotate(f'{v:.4g}$^\\circ$', (n, v), textcoords='offset points', xytext=(-8, -13) if n in (3, 5) else (5, 3), fontsize=7)
    ax.set_xlabel('number of triangles $N$'); ax.set_ylabel('$\\theta$ (degrees)')
    ax.set_xticks(Ns); ax.set_ylim(70, 185); ax.grid(alpha=0.3); ax.legend(fontsize=7, loc='upper right')
    save(fig, 'fig_bounds')
    return list(zip(Ns.tolist(), area.tolist(), tam))

# ---------------------------------------------------------------- Fig 9: five triangles
def fig_n5():
    fig, axs = plt.subplots(1, 3, figsize=(5.6, 1.95))
    th = math.acos(-1 / 7); r = cap_radius_from_theta(th)
    cs = [unit(T.sum(0)) for T in n5]
    for ax, view in zip(axs[:2], [(30, 35), (210, -35)]):
        render(ax, polys=[(T, PAL[i]) for i, T in enumerate(n5)], view=view, res=RES)
    render(axs[2], polys=[(T, PAL[i]) for i, T in enumerate(n5)], caps=[(c, r, '#ffffff', 0.55) for c in cs],
           view=(30, 35), res=RES)
    axs[0].set_title('front', fontsize=8); axs[1].set_title('back', fontsize=8)
    axs[2].set_title(f'inscribed caps, $r={math.degrees(r):.2f}^\\circ$', fontsize=8)
    save(fig, 'fig_n5')
    return math.degrees(r)

# ---------------------------------------------------------------- Fig 10: nineteen triangles
def fig_n19():
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../docs/viewer/n19_data.json'))); m = {x['id']: x for x in d['models']}
    fig, axs = plt.subplots(1, 4, figsize=(6.4, 1.85))
    for k, (P, key, nm) in enumerate([(n19, 'n19_schlafly', 'larger packing'), (ico19, 'n19_ico_minus_face', 'icosahedron minus a face')]):
        cols = m[key]['cols']
        for j, view in enumerate([(30, 50), (30, -50)]):
            render(axs[2 * k + j], polys=[(T, cols[i]) for i, T in enumerate(P)], view=view, res=RES, edge_lw=0.6)
            axs[2 * k + j].set_title(('top' if j == 0 else 'bottom'), fontsize=8)
    fig.text(0.29, 1.03, '19 triangles, $\\theta\\approx72.0289^\\circ$', ha='center', fontsize=8.5)
    fig.text(0.73, 1.03, 'icosahedron minus a face, $\\theta=72^\\circ$', ha='center', fontsize=8.5)
    save(fig, 'fig_n19')

if __name__ == '__main__':
    fig_planar(); fig_tammes(); fig_triangles(); fig_girard(); fig_anatomy(); fig_n3(); fig_n3_map()
    print('tammes polys', fig_tammes_polys())
    print('bounds', fig_bounds())
    print('n5 cap r', fig_n5())
    fig_n19()
    print('done')
