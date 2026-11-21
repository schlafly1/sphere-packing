# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Build small self-contained viewers for .glb models that had no HTML page.

Each page embeds its .glb files (base64) so it works over file:// with no server.
The rendering engine is programs/rp2_viewer/engine_from_viewer.js (from the math
repo's sphere-triangles/viewer.html), with two patches: normals are computed when a
.glb has no NORMAL attribute, and back-face culling is off.

Usage: python3 programs/viewers/build_glb_pages.py   (writes into docs/viewer/)
"""
import base64, json, os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
VDIR = os.path.join(ROOT, 'docs', 'viewer')
engine = open(os.path.join(ROOT, 'programs', 'rp2_viewer', 'engine_from_viewer.js')).read()

old = 'const norms = getAccArray(prim.attributes.NORMAL);'
assert old in engine
engine = engine.replace(old, '''const indices0 = getAccArray(prim.indices);
        const norms = prim.attributes.NORMAL != null ? getAccArray(prim.attributes.NORMAL) : computeNormals(verts, indices0);''')
engine = engine.replace('  function parseGLB(arrayBuffer) {', '''  function computeNormals(v, idx) {
    const n = new Float32Array(v.length);
    for (let t = 0; t < idx.length; t += 3) {
      const a = 3 * idx[t], b = 3 * idx[t + 1], c = 3 * idx[t + 2];
      const ux = v[b] - v[a], uy = v[b + 1] - v[a + 1], uz = v[b + 2] - v[a + 2];
      const wx = v[c] - v[a], wy = v[c + 1] - v[a + 1], wz = v[c + 2] - v[a + 2];
      const nx = uy * wz - uz * wy, ny = uz * wx - ux * wz, nz = ux * wy - uy * wx;
      for (const k of [a, b, c]) { n[k] += nx; n[k + 1] += ny; n[k + 2] += nz; }
    }
    for (let i = 0; i < n.length; i += 3) {
      const l = Math.hypot(n[i], n[i + 1], n[i + 2]) || 1;
      n[i] /= l; n[i + 1] /= l; n[i + 2] /= l;
    }
    return n;
  }

  function parseGLB(arrayBuffer) {''')
engine = engine.replace('gl.enable(gl.CULL_FACE);', 'gl.disable(gl.CULL_FACE);')
engine = engine.replace('if (!gl || this.canvas.offsetParent === null) return;', 'if (!gl) return;')
engine = engine.replace('if (lname.includes("unit_sphere")) category = "sphere";',
                        'if (lname.includes("unit_sphere") || lname === "sphere") category = "sphere";')

PAGES = [
    dict(file='pentagons-n3.html',
         title='Three regular pentagons on the sphere (N = 3)',
         intro='The two optimal packings of three congruent regular spherical pentagons, circumradius arctan 2 '
               '(Lean: <code>lean/PentagonN3</code>, the lune bound and uniqueness up to rotation).',
         models=[('pentagons_n3_icosahedral.glb', 'Icosahedral vertex figure',
                  'Inradius arctan φ. Adjacent pentagons share a full edge; centers at inner product −√5/5.'),
                 ('pentagons_n3_mixed.glb', 'Mixed packing',
                  'Two pentagons in the same corner of their 120° lunes share an edge; the third sits in the opposite corner.')]),
    dict(file='rp2-n5.html',
         title='Five triangles in RP² (numerical best)',
         intro='The best packing of five congruent equilateral triangles in the projective plane found by '
               'multistart search (each triangle shown with its antipode on S²). Numerical, not certified.',
         models=[('rp2_n5_best.glb', 'RP² N = 5, best found', 'From sphere-triangles/rp2/n5 in the math repo.')]),
]

TEMPLATE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>__TITLE__</title>
<style>
  :root { color-scheme: dark; }
  body { margin: 0; font: 15px/1.45 system-ui, sans-serif; background: #0f172a; color: #e2e8f0; }
  header { padding: 14px 18px 6px; }
  h1 { font-size: 1.2rem; margin: 0 0 6px; }
  p { margin: 0; color: #94a3b8; max-width: 72rem; }
  .bar { display: flex; flex-wrap: wrap; gap: 8px; padding: 10px 18px; align-items: center; }
  button, a.btn { background: #1e293b; color: #e2e8f0; border: 1px solid #334155; border-radius: 8px; padding: 6px 10px; font: inherit; cursor: pointer; text-decoration: none; }
  button.active { background: #2563eb; border-color: #3b82f6; }
  canvas { width: min(960px, 100vw); height: min(680px, 74vh); display: block; margin: 0 auto; touch-action: none; }
  #desc, #status-0 { padding: 4px 18px; color: #94a3b8; font-size: 0.9rem; text-align: center; }
  label { color: #cbd5e1; font-size: 0.9rem; }
  footer { padding: 8px 18px 18px; color: #64748b; font-size: 0.8rem; text-align: center; }
</style>
</head>
<body>
<header><h1>__TITLE__</h1><p>__INTRO__</p></header>
<div class="bar" id="tabs">__TABS__
  <label><input type="checkbox" id="rot" checked> auto-rotate</label>
  <label><input type="checkbox" id="sph" checked> sphere</label>
  <a class="btn" id="dl" href="#" download>Download .glb</a>
  <a class="btn" href="viewers.html">All viewers</a>
</div>
<canvas id="canvas-0"></canvas>
<div id="desc"></div>
<div id="status-0"></div>
<footer>Drag to rotate, right-drag or shift-drag to pan, scroll to zoom. The .glb files are embedded in this page; they are also in <code>models/</code>.</footer>
<script>
const MODELS = __DATA__;
(function () {
__ENGINE__
  const viewer = new GLBViewer(document.getElementById("canvas-0"), document.getElementById("status-0"));
  viewer.dist = 3.7;
  const flags = { autoRotate: true, sphere: true, graticule: true, edges: true, contacts: true };
  document.getElementById("rot").onchange = e => flags.autoRotate = e.target.checked;
  document.getElementById("sph").onchange = e => flags.sphere = e.target.checked;
  function b64(s) { const bin = atob(s); const u = new Uint8Array(bin.length); for (let i = 0; i < bin.length; i++) u[i] = bin.charCodeAt(i); return u.buffer; }
  function show(i) {
    const m = MODELS[i];
    document.querySelectorAll("#tabs button").forEach((b, k) => b.classList.toggle("active", k === i));
    document.getElementById("desc").textContent = m.desc;
    document.getElementById("dl").href = "models/" + m.file;
    viewer.loadGLBBuffer(b64(m.b64), m.title);
  }
  document.querySelectorAll("#tabs button").forEach((b, k) => b.onclick = () => show(k));
  const params = new URLSearchParams(location.hash.slice(1));
  show(Math.min(MODELS.length - 1, parseInt(params.get("model") || "0", 10) || 0));
  if (params.has("yaw")) { viewer.yaw = parseFloat(params.get("yaw")); flags.autoRotate = false; document.getElementById("rot").checked = false; }
  if (params.has("pitch")) viewer.pitch = parseFloat(params.get("pitch"));
  let last = performance.now();
  function loop(t) { viewer.render((t - last) / 1000, flags); last = t; requestAnimationFrame(loop); }
  requestAnimationFrame(loop);
})();
</script>
</body>
</html>
'''

for pg in PAGES:
    data, tabs = [], []
    for k, (fn, title, desc) in enumerate(pg['models']):
        raw = open(os.path.join(VDIR, 'models', fn), 'rb').read()
        data.append(dict(file=fn, title=title, desc=desc, b64=base64.b64encode(raw).decode()))
        tabs.append(f'  <button>{title}</button>')
    html = (TEMPLATE.replace('__TITLE__', pg['title']).replace('__INTRO__', pg['intro'])
            .replace('__TABS__', '\n'.join(tabs)).replace('__ENGINE__', engine)
            .replace('__DATA__', json.dumps(data, separators=(',', ':'))))
    open(os.path.join(VDIR, pg['file']), 'w').write(html)
    print(pg['file'], len(html))
