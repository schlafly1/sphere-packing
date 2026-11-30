# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Build docs/viewer/viewers.html: one clickable list of every viewer in docs/viewer/.

Usage: python3 programs/viewers/build_viewers_index.py
(Thumbnails come from programs/viewers/make_thumbs.py.)
"""
import html, os

HERE = os.path.dirname(os.path.abspath(__file__))
VDIR = os.path.abspath(os.path.join(HERE, '..', '..', 'docs', 'viewer'))

GL3D = '3D WebGL, .glb'
C2D = '2D canvas, embedded vertices'

# (title, href, thumb, kind, status, description, contents)
GROUPS = [
 ('Start here', 'Two pages that each hold many packings.', [
  ('All S² packings (one page)', 'index.html', 'index', C2D, 'mixed',
   'Pick any of the 11 sphere packings from a menu.',
   'N=3 triangles I and II · N=4 · N=5 K₂,₃ and locals A, B · N=6 · N=8 octahedron and twist · N=3 and N=4 squares'),
  ('3D gallery: N = 3 and N = 5 triangles', 's2-triangles-glb.html', 's2-triangles-glb', GL3D, 'mixed',
   'Nine .glb models side by side: optimal classes, saddle points and local maxima.',
   'N=3: Class I, Class II, saddles 1–4 · N=5: optimum 98.2132°, local maxima 97.6284°, 97.6247°'),
 ]),
 ('Triangles on the sphere', 'Congruent equilateral spherical triangles on S², by N.', [
  ('N = 3, Class I', 'n3-triangles-class-I.html', 'n3-triangles-class-I', C2D, 'Lean',
   'Three faces of the regular tetrahedron, 120°.', ''),
  ('N = 3, Class II', 'n3-triangles-class-II.html', 'n3-triangles-class-II', C2D, 'Lean',
   'The other optimal class at 120°: one triangle is an antipodal tetrahedron face.', ''),
  ('N = 3 in 3D (with saddles)', 's2-triangles-glb.html#n3', 's2-triangles-glb-n3', GL3D, 'mixed',
   'Both optimal classes and the four saddle points as .glb models.', '6 models'),
  ('N = 4, tetrahedron', 'n4-triangles.html', 'n4-triangles', C2D, 'Lean',
   'The unique optimal packing at 120°.', ''),
  ('N = 5, K₂,₃', 'n5-triangles.html', 'n5-triangles', C2D, 'Lean (existence)',
   'The packing at cos θ = −1/7 (98.2132°).', ''),
  ('N = 5, local maximum A', 'n5-triangles-local-a.html', 'n5-triangles-local-a', C2D, 'numerical',
   'A local maximum near 97.628°.', ''),
  ('N = 5, local maximum B', 'n5-triangles-local-b.html', 'n5-triangles-local-b', C2D, 'numerical',
   'A local maximum near 97.625°.', ''),
  ('N = 5 in 3D', 's2-triangles-glb.html#n5', 's2-triangles-glb-n5', GL3D, 'mixed',
   'The optimum and the two local maxima as .glb models.', '3 models'),
  ('N = 6, D₃ candidate', 'n6-triangles.html', 'n6-triangles', C2D, 'local certificate',
   'Locally certified; global optimality is open.', ''),
  ('N = 8, regular octahedron', 'n8-triangles-octahedron.html', 'n8-triangles-octahedron', C2D, 'Lean',
   'The corner-to-corner case of the twisted-octahedron classification.', ''),
  ('N = 8, twist cos 3/5', 'n8-triangles-twist.html', 'n8-triangles-twist', C2D, 'Lean',
   'Another optimal packing: the lower octants rotated by arccos 3/5.', ''),
 ]),
 ('Saddle points and other critical configurations', 'Critical points that are not global maxima.', [
  ('N = 3 saddle points', 's2-triangles-glb.html#n3', 's2-triangles-glb-n3', GL3D, 'algebraic',
   'Four saddles between Class I and Class II.',
   'Saddle 1 118.2606° · Saddle 2 (C₃ₕ) 114.9315° · Saddle 3 (C₂ᵥ) 114.6950° · Saddle 4 (D₃ₕ) 104.4775°'),
  ('N = 5 local maxima', 's2-triangles-glb.html#n5', 's2-triangles-glb-n5', GL3D, 'numerical',
   'Two local maxima just below the optimum.', '97.6284° (4-cycle + band) · 97.6247° (K₅ minus 2 edges)'),
 ]),
 ('19 triangles', 'The icosahedron minus a face (72°) is not optimal.', [
  ('N = 19 (animated)', 'n19.html', 'n19', GL3D, 'Lean + numerical',
   'The Schlafly C₃ packing, the exact Lean packing and the icosahedron minus a face, with a morph animation.',
   '72.0289° (Schlafly) · 72.0207° (Lean n19_exists) · 72° (icosahedron minus a face) · morph'),
 ]),
 ('Squares', 'Congruent spherical squares on S².', [
  ('N = 3 squares, right prism', 'n3-squares.html', 'n3-squares', C2D, 'Lean',
   'The unique optimal packing, including the spin about each center.', ''),
  ('N = 4 squares, D₂ candidate', 'n4-squares.html', 'n4-squares', C2D, 'exact candidate',
   'R* = arctan √(1+√5); exact optimality is open.', ''),
 ]),
 ('Pentagons', 'Congruent regular spherical pentagons on S².', [
  ('N = 3 pentagons, icosahedral', 'pentagons-n3.html#model=0', 'pentagons-n3', GL3D, 'Lean',
   'Circumradius arctan 2; the icosahedral vertex figure.', 'lean/PentagonN3'),
  ('N = 3 pentagons, mixed', 'pentagons-n3.html#model=1', 'pentagons-n3-mixed', GL3D, 'Lean',
   'The second optimal class at arctan 2.', 'lean/PentagonN3'),
 ]),
 ('Regular d-gons', 'Further maximal packings of congruent regular spherical polygons.', [
  ('N = 5 hexagons', 'n5-hexagons.html', 'n5-hexagons', GL3D, 'paper + Lean bound',
   'The unique class (2,2,2) at R = arctan(1/cos(π/6)) ≈ 49.1066°.', 'Thm. ngon56'),
  ('N = 5 octagons, two classes', 'n5-octagons.html', 'n5-octagons', GL3D, 'paper + Lean bound',
   'Classes (2,2,4) (cube minus a face) and (2,3,3), both at R ≈ 47.2658°.', '2 models'),
  ('N = 5 14-gons, two classes', 'n5-14gons.html', 'n5-14gons', GL3D, 'paper + Lean bound',
   'Classes (4,4,6) and (4,5,5) at the same maximal R ≈ 45.7273°. Discrete, not a continuous family.',
   '2 models'),
  ('N = 7 18-gons, Tammes-7', 'n7-18gons.html', 'n7-18gons', GL3D, 'paper (Tammes)',
   'Unique packing from the Tammes-7 configuration, R ≈ 39.3642°, symmetry C₃ᵥ.',
   'θ₇ ≈ 77.8695421554° · 12 contacts'),
 ]),
 ('Projective plane RP²', 'Triangles in RP², drawn on S² with their antipodes.', [
  ('RP² packings (animated)', 'rp2.html', 'rp2', GL3D, 'Lean + numerical',
   '13 models and two continuous morph families.',
   'N=1 · N=2 shared, mixed · N=3 fan, hybrid, pinwheel (Lean and generic) · N=4 octahedron · N=10 icosahedron · morphs'),
  ('RP², N = 5 (best found)', 'rp2-n5.html', 'rp2-n5', GL3D, 'numerical',
   'The best five-triangle packing found by multistart search.', ''),
 ]),
]

def card(t):
    title, href, thumb, kind, status, desc, contents = t
    e = html.escape
    c = f'<div class="contents">{e(contents)}</div>' if contents else ''
    return (f'<a class="card" href="{e(href)}"><img src="thumbs/{thumb}.jpg" alt="" loading="lazy">'
            f'<div class="body"><div class="t">{e(title)}</div><div class="d">{e(desc)}</div>{c}'
            f'<div class="tags"><span class="tag">{e(status)}</span><span class="tag k">{e(kind)}</span>'
            f'<span class="file">{e(href.split("#")[0])}</span></div></div></a>')

def models_table():
    rows = []
    for f in sorted(os.listdir(os.path.join(VDIR, 'models'))):
        if f.endswith('.glb'):
            kb = os.path.getsize(os.path.join(VDIR, 'models', f)) / 1024
            stl = f[:-4] + '.stl'
            s = f' · <a href="models/{stl}">.stl</a>' if os.path.exists(os.path.join(VDIR, 'models', stl)) else ''
            rows.append(f'<li><a href="models/{f}">{f}</a> <span>({kb:,.0f} KB)</span>{s}</li>')
    return '\n'.join(rows), len(rows)

sections = []
n_cards = 0
for name, sub, items in GROUPS:
    n_cards += len(items)
    sections.append(f'<section><h2>{html.escape(name)}</h2><p class="sub">{html.escape(sub)}</p>'
                    f'<div class="grid">{"".join(card(t) for t in items)}</div></section>')
rows, nglb = models_table()
pages = sorted({t[1].split('#')[0] for _, _, items in GROUPS for t in items})

page = f'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>All packing viewers</title>
<style>
  :root {{ color-scheme: dark; }}
  body {{ margin: 0; font: 15px/1.45 system-ui, sans-serif; background: #0f172a; color: #e2e8f0; }}
  header {{ padding: 18px 22px 4px; }}
  h1 {{ font-size: 1.4rem; margin: 0 0 4px; }}
  header p {{ margin: 0; color: #94a3b8; max-width: 80rem; }}
  section {{ padding: 6px 22px 10px; }}
  h2 {{ font-size: 1.1rem; margin: 14px 0 0; color: #f8fafc; }}
  .sub {{ margin: 0 0 8px; color: #94a3b8; font-size: 0.9rem; }}
  .grid {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(250px, 1fr)); gap: 12px; }}
  a.card {{ display: flex; flex-direction: column; background: #1e293b; border: 1px solid #334155; border-radius: 10px;
           overflow: hidden; color: inherit; text-decoration: none; transition: border-color .15s, transform .15s; }}
  a.card:hover {{ border-color: #60a5fa; transform: translateY(-2px); }}
  a.card img {{ width: 100%; aspect-ratio: 4 / 3; object-fit: cover; display: block; background: #0f172a; }}
  .body {{ padding: 8px 10px 10px; display: flex; flex-direction: column; gap: 4px; flex: 1; }}
  .t {{ font-weight: 600; }}
  .d {{ color: #cbd5e1; font-size: 0.88rem; }}
  .contents {{ color: #94a3b8; font-size: 0.8rem; }}
  .tags {{ margin-top: auto; display: flex; flex-wrap: wrap; gap: 6px; align-items: center; padding-top: 4px; }}
  .tag {{ font-size: 0.72rem; background: #0f766e; color: #ecfeff; border-radius: 999px; padding: 1px 8px; }}
  .tag.k {{ background: #334155; color: #cbd5e1; }}
  .file {{ font-size: 0.72rem; color: #64748b; font-family: ui-monospace, monospace; }}
  details {{ padding: 10px 22px 24px; color: #94a3b8; }}
  details ul {{ columns: 3 260px; font-size: 0.85rem; }}
  details a {{ color: #93c5fd; }}
  footer {{ padding: 0 22px 22px; color: #64748b; font-size: 0.8rem; }}
</style>
</head>
<body>
<header>
  <h1>All packing viewers</h1>
  <p>{n_cards} entries on {len(pages)} pages. Click a picture to open its viewer. Every page is self-contained and works over <code>file://</code> (no server, no network).
  Tags give the status: Lean = proved in Lean; numerical = found by search, not certified.</p>
</header>
{"".join(sections)}
<details><summary>All {nglb} .glb model files (download)</summary><ul>
{rows}
</ul></details>
<footer>Built by <code>programs/viewers/build_viewers_index.py</code>; thumbnails by <code>programs/viewers/make_thumbs.py</code>; link check <code>programs/viewers/check_links.py</code>.</footer>
</body>
</html>
'''
open(os.path.join(VDIR, 'viewers.html'), 'w').write(page)
print('viewers.html', n_cards, 'cards,', len(pages), 'pages,', nglb, 'glb')
