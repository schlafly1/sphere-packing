#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Build docs/viewer/rp2.html: a single self-contained file (no network, works over file://).

Same approach and style as sphere-triangles/viewer.html: the vertex data are embedded, and the page builds
watertight .glb models in the browser (encodeGLB), parses them back (parseGLB), and draws them with plain
WebGL.  The "Download .glb" link points to the matching models/<id>.glb from make_rp2_glb.py.  Two morph
entries animate continuously through the hybrid and pinwheel families (play/pause and a slider).

The rendering engine (mesh builders, encodeGLB, parseGLB, shaders, orbit camera) is copied from
sphere-triangles/viewer.html (schlafly1/math), with translucency added for the unit sphere.

Usage: build_rp2_viewer.py [viewer_dir] [path/to/sphere-triangles/viewer.html]
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
vdir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'docs', 'viewer')
src = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, 'engine_from_viewer.js')
data = json.load(open(os.path.join(vdir, 'rp2_data.json')))

if src.endswith('.html'):
    html = open(src).read()
    a = html.index('  function norm3(v) {')
    b = html.index('  const viewers = [];')
    engine = html[a:b]
    open(os.path.join(HERE, 'engine_from_viewer.js'), 'w').write(engine)
else:
    engine = open(src).read()

# --- patches: translucent parts, generic categories
engine = engine.replace(
    'if (lname.includes("unit_sphere")) category = "sphere";',
    'if (lname.includes("unit_sphere")) category = "sphere";\n        else if (lname.includes("shared_vertices")) category = "contacts";')
old_loop = engine[engine.index('      for (const part of this.gpuParts) {'):engine.index('    }\n  }\n', engine.index('      for (const part of this.gpuParts) {'))]
new_loop = '''      for (const pass of [0, 1]) {
        if (pass === 1) { gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false); }
        for (const part of this.gpuParts) {
          const translucent = part.color[3] < 0.999;
          if ((pass === 1) !== translucent) continue;
          if (part.category === "sphere" && !flags.sphere) continue;
          if (part.category === "graticule" && !flags.graticule) continue;
          if (part.category === "edges" && !flags.edges) continue;
          if (part.category === "contacts" && !flags.contacts) continue;
          gl.bindBuffer(gl.ARRAY_BUFFER, part.vbo);
          gl.vertexAttribPointer(this.loc.aPos, 3, gl.FLOAT, false, 0, 0);
          gl.bindBuffer(gl.ARRAY_BUFFER, part.nbo);
          gl.vertexAttribPointer(this.loc.aNorm, 3, gl.FLOAT, false, 0, 0);
          gl.uniform4fv(this.loc.uColor, part.color);
          gl.uniform3fv(this.loc.uEmissive, part.emissive);
          gl.uniform1f(this.loc.uRoughness, part.roughness);
          gl.uniform1f(this.loc.uMetallic, part.metallic);
          gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, part.ibo);
          gl.drawElements(gl.TRIANGLES, part.count, part.indexType, 0);
        }
      }
      gl.disable(gl.BLEND); gl.depthMask(true);
'''
engine = engine.replace(old_loop, new_loop)
assert 'pass === 1' in engine
engine = engine.replace('if (!gl || this.canvas.offsetParent === null) return;', 'if (!gl) return;')
engine = engine.replace('materials.push(mat);', 'if (p.color[3] < 0.999) mat.alphaMode = "BLEND";\n      materials.push(mat);')

# --- slim embedded data
def slim(m):
    keep = {k: m[k] for k in ('id', 'title', 'group', 'lean', 'numerical', 'params', 'verification', 'badge',
                              'draw', 'shared_axes', 'glb') if k in m}
    return keep
DATA = dict(models=[slim(m) for m in data['models']],
            morphs=[{k: m[k] for k in ('id', 'title', 'frames', 'verification', 'params', 'caption')}
                    for m in data['morphs']],
            palette=data['palette'], sampling=data['sampling'])

GROUPS = [('all', 'All'), ('n12', 'N = 1, 2'), ('n3', 'N = 3'), ('n410', 'N = 4, 10'), ('morph', 'Family morphs')]

page = r'''<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>RP&sup2; Triangle Packings — Interactive 3D .glb Viewer</title>
  <style>
    .box code { white-space: normal; overflow-wrap: anywhere; }
    :root { --bg: #0f172a; --panel: #1e293b; --border: #334155; --text: #f8fafc; --muted: #94a3b8; --accent: #38bdf8; }
    * { box-sizing: border-box; margin: 0; padding: 0; }
    body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
           background: var(--bg); color: var(--text); min-height: 100vh; display: flex; flex-direction: column; }
    header { padding: 14px 22px; background: var(--panel); border-bottom: 1px solid var(--border); display: flex;
             flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 12px; }
    header h1 { font-size: 1.12rem; font-weight: 700; letter-spacing: -0.01em; }
    header p { font-size: 0.82rem; color: var(--muted); margin-top: 2px; }
    .controls { display: flex; flex-wrap: wrap; gap: 10px; align-items: center; font-size: 0.82rem; }
    .controls label { display: inline-flex; align-items: center; gap: 5px; cursor: pointer; color: #cbd5e1; user-select: none; }
    .filter-tabs { display: inline-flex; background: #0f172a; border: 1px solid var(--border); border-radius: 7px; overflow: hidden; }
    .tab-btn { background: transparent; color: #cbd5e1; border: none; padding: 6px 12px; font-size: 0.78rem; font-weight: 600; cursor: pointer; }
    .tab-btn.active { background: #2563eb; color: #ffffff; }
    .btn { background: #2563eb; color: #fff; border: 1px solid #3b82f6; padding: 5px 10px; border-radius: 6px; font-size: 0.76rem;
           font-weight: 600; cursor: pointer; text-decoration: none; display: inline-flex; align-items: center; gap: 4px; }
    .btn:hover { background: #1d4ed8; }
    .btn-secondary { background: #334155; border-color: #475569; }
    .btn-secondary:hover { background: #475569; }
    .model-bar { display: flex; flex-wrap: wrap; gap: 6px; padding: 12px 14px 0 14px; }
    .model-btn { background: #172033; color: #cbd5e1; border: 1px solid var(--border); border-radius: 7px; padding: 6px 10px;
                 font-size: 0.78rem; font-weight: 600; cursor: pointer; }
    .model-btn.active { background: #2563eb; color: #fff; border-color: #3b82f6; }
    .main { display: grid; grid-template-columns: minmax(0, 1fr) 380px; gap: 14px; padding: 14px; flex: 1; }
    @media (max-width: 980px) { .main { grid-template-columns: 1fr; } }
    .card { background: var(--panel); border: 1px solid var(--border); border-radius: 10px; display: flex; flex-direction: column; overflow: hidden; }
    .canvas-wrap { position: relative; flex: 1; min-height: 560px; background: radial-gradient(circle at 50% 38%, #1e293b 0%, #090d16 100%); }
    canvas { width: 100%; height: 100%; display: block; cursor: grab; position: absolute; inset: 0; }
    canvas:active { cursor: grabbing; }
    .overlay-bar { position: absolute; bottom: 8px; left: 8px; right: 8px; display: flex; align-items: center; justify-content: space-between; gap: 6px; pointer-events: none; }
    .overlay-bar > * { pointer-events: auto; }
    .status-pill { font-size: 0.71rem; color: #cbd5e1; background: rgba(15, 23, 42, 0.82); border: 1px solid rgba(51, 65, 85, 0.85);
                   padding: 3px 8px; border-radius: 6px; }
    .morph-bar { display: none; align-items: center; gap: 10px; padding: 8px 14px; border-top: 1px solid var(--border); background: #0f172a; font-size: 0.8rem; color: var(--muted); }
    .morph-bar input[type=range] { flex: 1; }
    .side { padding: 14px; display: flex; flex-direction: column; gap: 10px; font-size: 0.82rem; line-height: 1.42; color: #cbd5e1; }
    .side h2 { font-size: 0.98rem; color: #f8fafc; }
    .badge { font-size: 0.71rem; font-weight: 700; padding: 2px 8px; border-radius: 999px; white-space: nowrap; align-self: flex-start; }
    .badge-opt { background: rgba(16, 185, 129, 0.18); color: #34d399; border: 1px solid rgba(16, 185, 129, 0.35); }
    .badge-loc { background: rgba(245, 158, 11, 0.18); color: #fbbf24; border: 1px solid rgba(245, 158, 11, 0.35); }
    .box { background: #0f172a; border: 1px solid var(--border); border-radius: 8px; padding: 8px 10px; }
    .box b { color: #f1f5f9; }
    code { color: #e2e8f0; background: #0f172a; padding: 1px 5px; border-radius: 4px; font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 0.76rem; }
    .legend { display: flex; flex-wrap: wrap; gap: 8px; }
    .dot { width: 9px; height: 9px; border-radius: 50%; display: inline-block; margin-right: 3px; }
    footer { padding: 6px 22px 14px; color: var(--muted); font-size: 0.76rem; }
    body.shot header, body.shot .model-bar, body.shot .side, body.shot footer, body.shot .overlay-bar, body.shot .morph-bar { display: none !important; }
    body.shot .main { grid-template-columns: 1fr; padding: 0; }
    body.shot .card { border: none; border-radius: 0; }
    body.shot .canvas-wrap { min-height: 100vh; }
  </style>
</head>
<body>
  <header>
    <div>
      <h1>Packings of the Projective Plane RP&sup2; by Equilateral Triangles — Interactive 3D .glb Viewer</h1>
      <p>Each RP&sup2; triangle is shown as its antipodal pair on S&sup2; (one color per RP&sup2; triangle; the lighter shade is the antipode). Gold dots: RP&sup2; vertices shared by two or more triangles. Drag to orbit · Scroll to zoom · Works over <code>file://</code></p>
    </div>
    <div class="controls">
      <div class="filter-tabs" id="tabs">__TABS__</div>
      <label><input type="checkbox" id="chk-autorotate" checked /> Auto-rotate</label>
      <label><input type="checkbox" id="chk-sphere" checked /> Translucent sphere</label>
      <label><input type="checkbox" id="chk-edges" checked /> Black borders</label>
      <label><input type="checkbox" id="chk-contacts" checked /> Shared vertices</label>
      <button class="btn btn-secondary" id="btn-reset">Reset camera</button>
      <a class="btn btn-secondary" href="index.html" style="text-decoration:none">S&sup2; packings</a>
      <a class="btn btn-secondary" href="n19.html" style="text-decoration:none">19 triangles</a>
      <a class="btn btn-secondary" href="viewers.html" style="text-decoration:none">All viewers</a>
    </div>
  </header>
  <div class="model-bar" id="model-bar"></div>
  <div class="main">
    <div class="card">
      <div class="canvas-wrap">
        <canvas id="canvas-0"></canvas>
        <div class="overlay-bar">
          <span class="status-pill" id="status-0">Building watertight .glb…</span>
          <a class="btn" id="dl-0" href="#" download>⬇ Download .glb</a>
          <a class="btn" id="stl-0" href="#" title="Uncolored STL copy; GitHub's file view renders .stl files in 3D">STL (view on GitHub)</a>
        </div>
      </div>
      <div class="morph-bar" id="morph-bar">
        <button class="btn" id="btn-play">❚❚ Pause</button>
        <input type="range" id="morph-slider" min="0" max="120" value="0" />
        <span id="morph-label">frame 1</span>
      </div>
    </div>
    <div class="card side" id="side"></div>
  </div>
  <footer>Lean files: <code>lean/RP2</code> (no <code>sorry</code>, axioms propext, Classical.choice, Quot.sound only). Models and checks: <code>programs/rp2_viewer/make_rp2_glb.py</code>. Rendering engine from <code>sphere-triangles/viewer.html</code>.</footer>
  <script>
  const DATA = __DATA__;
  const PALETTE_HEX = DATA.palette;
__ENGINE__
  function hexRGBA(h, light) {
    const c = [1, 3, 5].map(k => parseInt(h.substr(k, 2), 16) / 255).map(x => x * (1 - light) + light);
    return [c[0], c[1], c[2], 1.0];
  }
  let SPHERE = null;
  function rp2Parts(draw, sharedAxes, sub) {
    if (!SPHERE) SPHERE = buildUvSphere(0.988, 48, 96);
    const parts = [{ name: "unit_sphere", category: "sphere", ...SPHERE, color: [0.86, 0.90, 0.96, 0.20], roughness: 0.75, metallic: 0.0 }];
    const borders = [];
    draw.forEach((entry, i) => {
      const col = PALETTE_HEX[i % PALETTE_HEX.length];
      [[0, 0.0], [1, 0.45]].forEach(([lift, light]) => {
        const shells = entry[lift].map(V => buildSphericalTriangleMesh(cols(V), 1.0030, 0.9965, sub));
        parts.push({ name: `T${i + 1}${lift ? "_antipode" : ""}`, category: "triangle", ...mergeMeshes(shells),
                     color: hexRGBA(col, light), roughness: 0.38, metallic: 0.08 });
        for (const V of entry[lift + 2]) borders.push(buildTriangleBorderLoop(cols(V), 1.0030 + i * 0.00015, 0.0085, 28, 12));
      });
    });
    parts.push({ name: "triangle_edges", category: "edges", ...mergeMeshes(borders), color: [0.10, 0.12, 0.16, 1.0], roughness: 0.30, metallic: 0.15 });
    if (sharedAxes && sharedAxes.length) {
      const dots = [];
      for (const p of sharedAxes) for (const s of [1, -1]) dots.push(buildUvSphere(0.026, 14, 24, scale3(p, s * 1.0030)));
      parts.push({ name: "shared_vertices_contacts", category: "contacts", ...mergeMeshes(dots), color: [1.0, 0.84, 0.10, 1.0],
                   emissive: [0.22, 0.16, 0.0], roughness: 0.22, metallic: 0.45 });
    }
    return parts;
  }
  // matrices are stored row-major with vertices as columns
  function cols(M) { return [0, 1, 2].map(k => [M[0][k], M[1][k], M[2][k]]); }
  function sharedAxesOf(Ts) {
    const axes = [];
    for (let a = 0; a < Ts.length; a++) for (let b = a + 1; b < Ts.length; b++)
      for (const v of cols(Ts[a])) for (const w of cols(Ts[b]))
        if (Math.abs(Math.abs(dot3(v, w)) - 1) < 1e-9 && !axes.some(q => Math.abs(Math.abs(dot3(q, v)) - 1) < 1e-9)) axes.push(v);
    return axes;
  }
  function negT(M) { const C = cols(M); const V = [C[0], C[2], C[1]].map(v => v.map(x => -x)); return [0, 1, 2].map(r => V.map(v => v[r])); }
  function drawOf(Ts) { return Ts.map(T => [[T], [negT(T)], [T], [negT(T)]]); }

  const ENTRIES = DATA.models.map(m => ({ kind: "model", ...m })).concat(DATA.morphs.map(m => ({ kind: "morph", group: "morph", ...m })));
  const viewer = new GLBViewer(document.getElementById("canvas-0"), document.getElementById("status-0"));
  viewer.resetCamera = function () { this.yaw = -0.62; this.pitch = 0.34; this.dist = 3.45; this.panX = 0; this.panY = 0; };
  viewer.resetCamera();
  let current = null, morph = { playing: true, t: 0, dir: 1, frame: -1 };
  const dl = document.getElementById("dl-0");
  const stl = document.getElementById("stl-0");

  function legendHTML(n) {
    let s = '<div class="legend">';
    for (let i = 0; i < n; i++) s += `<span><i class="dot" style="background:${PALETTE_HEX[i % PALETTE_HEX.length]}"></i>T${i + 1} / −T${i + 1}</span>`;
    return s + '<span><i class="dot" style="background:#FFD61A"></i>shared vertex</span></div>';
  }
  function fmt(x) { return typeof x === "number" ? (Math.abs(x) < 1e-3 && x !== 0 ? x.toExponential(1) : (+x.toFixed(4)).toString()) : JSON.stringify(x); }
  function sideHTML(e) {
    const v = e.verification || {};
    const badge = e.kind === "morph" ? '<span class="badge badge-loc">numerical family</span>'
      : (e.badge === "numerical" ? '<span class="badge badge-loc">numerical sample · type Lean</span>' : `<span class="badge badge-opt">${e.badge === "Lean type" ? "type Lean · example numerical" : "Lean"}</span>`);
    let s = `<h2>${e.title}</h2>${badge}`;
    if (e.kind === "morph") {
      s += `<div class="box">${e.caption}</div>`;
    } else {
      s += `<div class="box"><b>Lean-proved.</b> ${e.lean}</div><div class="box"><b>Numerical.</b> ${e.numerical}</div>`;
    }
    s += '<div class="box"><b>Parameters.</b><br>' + Object.entries(e.params).map(([k, x]) => `${k}: <code>${fmt(x)}</code>`).join("<br>") + "</div>";
    s += '<div class="box"><b>Numerical check (make_rp2_glb.py).</b><br>' + Object.entries(v).map(([k, x]) => `${k}: <code>${fmt(x)}</code>`).join("<br>") + "</div>";
    const n = e.kind === "morph" ? 3 : e.draw.length;
    s += legendHTML(n);
    return s;
  }
  function show(id) {
    const e = ENTRIES.find(x => x.id === id) || ENTRIES[0];
    current = e;
    document.querySelectorAll(".model-btn").forEach(b => b.classList.toggle("active", b.dataset.id === e.id));
    document.getElementById("side").innerHTML = sideHTML(e);
    document.getElementById("morph-bar").style.display = e.kind === "morph" ? "flex" : "none";
    if (e.kind === "model") {
      const buf = encodeGLB(rp2Parts(e.draw, e.shared_axes, 24), { name: e.id });
      viewer.loadGLBBuffer(buf, e.glb);
      dl.href = e.glb; dl.download = e.glb.split("/").pop(); dl.textContent = "⬇ Download .glb";
      stl.href = e.glb.replace(/\.glb$/, ".stl"); stl.style.display = "";
    } else {
      morph.frame = -1; morph.t = 0; morph.dir = 1;
      document.getElementById("morph-slider").max = e.frames.length - 1;
      setFrame(0);
    }
  }
  function setFrame(k) {
    const e = current;
    k = Math.max(0, Math.min(e.frames.length - 1, k));
    if (k === morph.frame) return;
    morph.frame = k;
    const Ts = e.frames[k];
    const buf = encodeGLB(rp2Parts(drawOf(Ts), sharedAxesOf(Ts), 14), { name: `${e.id}_frame${k}` });
    viewer.loadGLBBuffer(buf, `${e.id} · frame ${k + 1}/${e.frames.length}`);
    document.getElementById("morph-slider").value = k;
    document.getElementById("morph-label").textContent = `frame ${k + 1} / ${e.frames.length}`;
    if (dl.href.startsWith("blob:")) URL.revokeObjectURL(dl.href);
    dl.href = URL.createObjectURL(new Blob([buf], { type: "model/gltf-binary" }));
    dl.download = `${e.id}_frame${k + 1}.glb`; dl.textContent = "⬇ Download frame .glb";
    stl.style.display = "none";
  }
  function buildBar(filter) {
    const bar = document.getElementById("model-bar");
    bar.innerHTML = "";
    for (const e of ENTRIES) {
      if (filter !== "all" && e.group !== filter) continue;
      const b = document.createElement("button");
      b.className = "model-btn" + (current && current.id === e.id ? " active" : "");
      b.dataset.id = e.id; b.textContent = e.title.replace(/ \(.*?\)$/, "");
      b.addEventListener("click", () => show(e.id));
      bar.appendChild(b);
    }
  }
  document.querySelectorAll(".tab-btn").forEach(btn => btn.addEventListener("click", () => {
    document.querySelectorAll(".tab-btn").forEach(b => b.classList.remove("active"));
    btn.classList.add("active");
    buildBar(btn.dataset.filter);
    const first = ENTRIES.find(e => btn.dataset.filter === "all" || e.group === btn.dataset.filter);
    if (first && (btn.dataset.filter !== "all")) show(first.id);
  }));
  document.getElementById("btn-reset").addEventListener("click", () => viewer.resetCamera());
  document.getElementById("btn-play").addEventListener("click", () => {
    morph.playing = !morph.playing;
    document.getElementById("btn-play").textContent = morph.playing ? "❚❚ Pause" : "▶ Play";
  });
  document.getElementById("morph-slider").addEventListener("input", ev => {
    morph.playing = false; document.getElementById("btn-play").textContent = "▶ Play";
    morph.t = +ev.target.value; setFrame(+ev.target.value);
  });

  const params = new URLSearchParams(location.hash.slice(1));
  const shot = params.get("shot");
  if (shot) { document.body.classList.add("shot"); }
  buildBar("all");
  show(shot || params.get("model") || "rp2_n3_pinwheel_lean");
  if (shot && params.get("frame")) { morph.playing = false; setFrame(+params.get("frame")); }
  if (shot) { viewer.dist = 3.25; }

  let lastTime = performance.now();
  function animate(now) {
    const dt = Math.min(0.05, (now - lastTime) / 1000);
    lastTime = now;
    if (current && current.kind === "morph" && morph.playing) {
      morph.t += morph.dir * dt * 24;
      const n = current.frames.length - 1;
      if (morph.t >= n) { morph.t = n; morph.dir = -1; }
      if (morph.t <= 0) { morph.t = 0; morph.dir = 1; }
      setFrame(Math.round(morph.t));
    }
    const flags = {
      autoRotate: !shot && document.getElementById("chk-autorotate").checked,
      sphere: document.getElementById("chk-sphere").checked,
      graticule: false,
      edges: document.getElementById("chk-edges").checked,
      contacts: document.getElementById("chk-contacts").checked
    };
    viewer.render(dt, flags);
    requestAnimationFrame(animate);
  }
  requestAnimationFrame(animate);
  </script>
</body>
</html>
'''
tabs = ''.join(f'<button class="tab-btn{" active" if k == "all" else ""}" data-filter="{k}">{v}</button>' for k, v in GROUPS)
page = page.replace('__TABS__', tabs).replace('__DATA__', json.dumps(DATA, separators=(',', ':'))).replace('__ENGINE__', engine)
out = os.path.join(vdir, 'rp2.html')
open(out, 'w').write(page)
print(out, len(page))
