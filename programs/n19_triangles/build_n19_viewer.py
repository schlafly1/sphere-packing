#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Build docs/viewer/n19.html: a single self-contained page (works over file://) for the N = 19 packings.

Same engine and style as docs/viewer/rp2.html (programs/rp2_viewer/build_rp2_viewer.py): vertex data are
embedded, the page builds watertight .glb models in the browser and draws them with plain WebGL.
Download buttons point to models/<id>.glb and .stl from make_n19_glb.py; the morph tab offers the animated
models/n19_morph.glb and the current frame as a .glb.
Usage: build_n19_viewer.py [viewer_dir]
"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
vdir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'docs', 'viewer')
data = json.load(open(os.path.join(vdir, 'n19_data.json')))
engine = open(os.path.join(HERE, '..', 'rp2_viewer', 'engine_from_viewer.js')).read()

# --- the same engine patches as build_rp2_viewer.py: translucent pass, categories
engine = engine.replace(
    'if (lname.includes("unit_sphere")) category = "sphere";',
    'if (lname.includes("unit_sphere")) category = "sphere";\n        else if (lname.includes("c3_axis")) category = "contacts";')
a = engine.index('      for (const part of this.gpuParts) {')
b = engine.index('    }\n  }\n', a)
engine = engine[:a] + '''      for (const pass of [0, 1]) {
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
''' + engine[b:]
assert 'pass === 1' in engine
engine = engine.replace('if (!gl || this.canvas.offsetParent === null) return;', 'if (!gl) return;')
engine = engine.replace('materials.push(mat);', 'if (p.color[3] < 0.999) mat.alphaMode = "BLEND";\n      materials.push(mat);')

DATA = dict(models=[{k: m[k] for k in ('id', 'title', 'badge', 'lean', 'numerical', 'params', 'verification', 'draw', 'cols', 'glb')}
                    for m in data['models']],
            morph={k: data['morph'][k] for k in ('id', 'title', 'frames', 'thetas', 'cols', 'glb', 'verification', 'caption')},
            orbit_colors=data['orbit_colors'], gold=data['gold'])

page = r'''<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>19 Equilateral Triangles on the Sphere — Interactive 3D .glb Viewer</title>
  <style>
    .box code { white-space: normal; overflow-wrap: anywhere; }
    :root { --bg: #0f172a; --panel: #1e293b; --border: #334155; --text: #f8fafc; --muted: #94a3b8; --accent: #38bdf8; }
    * { box-sizing: border-box; margin: 0; padding: 0; }
    body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
           background: var(--bg); color: var(--text); min-height: 100vh; display: flex; flex-direction: column; }
    header { padding: 14px 22px; background: var(--panel); border-bottom: 1px solid var(--border); display: flex;
             flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 12px; }
    header h1 { font-size: 1.12rem; font-weight: 700; letter-spacing: -0.01em; }
    header p { font-size: 0.82rem; color: var(--muted); margin-top: 2px; max-width: 900px; }
    .controls { display: flex; flex-wrap: wrap; gap: 10px; align-items: center; font-size: 0.82rem; }
    .controls label { display: inline-flex; align-items: center; gap: 5px; cursor: pointer; color: #cbd5e1; user-select: none; }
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
    .theta-pill { position: absolute; top: 10px; left: 10px; font-size: 0.95rem; font-weight: 700; color: #f8fafc; background: rgba(15, 23, 42, 0.82);
                  border: 1px solid rgba(51, 65, 85, 0.85); padding: 4px 10px; border-radius: 7px; }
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
      <h1>19 Congruent Equilateral Triangles on the Sphere — Interactive 3D .glb Viewer</h1>
      <p>The icosahedron minus a face has vertex angle &theta; = 72&deg;. R. Schlafly's packing has &theta; = 72.0289&deg;, so the icosahedron minus a face is not optimal; Lean (<code>n19_exists</code>) proves &theta; &gt; 72&deg; for an exact rational copy. Gold: the triangle on the 3-fold axis (white rod); six colors: the six orbits of three. The empty face is at the bottom of the axis. Drag to orbit · Scroll to zoom · Works over <code>file://</code></p>
    </div>
    <div class="controls">
      <label><input type="checkbox" id="chk-autorotate" checked /> Auto-rotate</label>
      <label title="Spin about the 3-fold axis (vertical); off: the axis is tilted"><input type="checkbox" id="chk-c3" checked /> Spin about C3 axis</label>
      <label><input type="checkbox" id="chk-sphere" checked /> Translucent sphere</label>
      <label><input type="checkbox" id="chk-edges" checked /> Black borders</label>
      <label><input type="checkbox" id="chk-contacts" checked /> C3 axis</label>
      <button class="btn btn-secondary" id="btn-hole">View the hole</button>
      <button class="btn btn-secondary" id="btn-reset">Reset camera</button>
      <a class="btn btn-secondary" href="index.html" style="text-decoration:none">S&sup2; packings</a>
      <a class="btn btn-secondary" href="rp2.html" style="text-decoration:none">RP&sup2; packings</a>
      <a class="btn btn-secondary" href="viewers.html" style="text-decoration:none">All viewers</a>
    </div>
  </header>
  <div class="model-bar" id="model-bar"></div>
  <div class="main">
    <div class="card">
      <div class="canvas-wrap">
        <canvas id="canvas-0"></canvas>
        <div class="theta-pill" id="theta-pill"></div>
        <div class="overlay-bar">
          <span class="status-pill" id="status-0">Building watertight .glb…</span>
          <span>
            <a class="btn" id="dl-0" href="#" download>⬇ Download .glb</a>
            <a class="btn" id="dl-anim" href="#" download style="display:none">⬇ Animated .glb</a>
            <a class="btn" id="stl-0" href="#" title="Uncolored STL copy; GitHub's file view renders .stl files in 3D">STL (view on GitHub)</a>
          </span>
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
  <footer>Lean file: <code>lean/SphereTriangles/N19.lean</code> (no <code>sorry</code>; axioms propext, Classical.choice, Quot.sound). Models and checks: <code>programs/n19_triangles/make_n19_glb.py</code>; page: <code>build_n19_viewer.py</code>. Rendering engine from <code>sphere-triangles/viewer.html</code>, as in the RP&sup2; viewer.</footer>
  <script>
  const DATA = __DATA__;
__ENGINE__
  function hexRGBA(h, light) {
    const c = [1, 3, 5].map(k => parseInt(h.substr(k, 2), 16) / 255).map(x => x * (1 - light) + light);
    return [c[0], c[1], c[2], 1.0];
  }
  function cols(M) { return [0, 1, 2].map(k => [M[0][k], M[1][k], M[2][k]]); }
  // tilt (used when "Spin about C3 axis" is off): rotate by 70 deg about the x axis
  const TILT = (() => { const a = 70 * Math.PI / 180, c = Math.cos(a), s = Math.sin(a); return [[1, 0, 0], [0, c, -s], [0, s, c]]; })();
  function mv(M, v) { return [0, 1, 2].map(r => M[r][0] * v[0] + M[r][1] * v[1] + M[r][2] * v[2]); }
  function buildCylinder(r, h, n, M) {
    const pos = [], nor = [], idx = [];
    for (let k = 0; k < n; k++) { const a = 2 * Math.PI * k / n, x = r * Math.cos(a), y = r * Math.sin(a);
      pos.push(mv(M, [x, y, -h])); nor.push(mv(M, [x / r, y / r, 0])); }
    for (let k = 0; k < n; k++) { const a = 2 * Math.PI * k / n, x = r * Math.cos(a), y = r * Math.sin(a);
      pos.push(mv(M, [x, y, h])); nor.push(mv(M, [x / r, y / r, 0])); }
    pos.push(mv(M, [0, 0, -h])); nor.push(mv(M, [0, 0, -1])); pos.push(mv(M, [0, 0, h])); nor.push(mv(M, [0, 0, 1]));
    for (let k = 0; k < n; k++) { const k2 = (k + 1) % n;
      idx.push(k, k2, n + k2, k, n + k2, n + k, 2 * n, k2, k, 2 * n + 1, n + k, n + k2); }
    return { verts: new Float32Array(pos.flat()), norms: new Float32Array(nor.flat()), indices: new Uint32Array(idx) };
  }
  let SPHERE = null;
  function n19Parts(draw, colors, sub, tilt) {
    if (!SPHERE) SPHERE = buildUvSphere(0.988, 48, 96);
    const M = tilt ? TILT : [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    const parts = [{ name: "unit_sphere", category: "sphere", ...SPHERE, color: [0.86, 0.90, 0.96, 0.20], roughness: 0.75, metallic: 0.0 }];
    const borders = [];
    draw.forEach((T, i) => {
      const V = cols(T).map(v => mv(M, v));
      parts.push({ name: `T${i + 1}`, category: "triangle", ...buildSphericalTriangleMesh(V, 1.0030, 0.9965, sub),
                   color: hexRGBA(colors[i], 0), roughness: 0.38, metallic: 0.08 });
      borders.push(buildTriangleBorderLoop(V, 1.0030, 0.0085, 28, 12));
    });
    parts.push({ name: "triangle_edges", category: "edges", ...mergeMeshes(borders), color: [0.10, 0.12, 0.16, 1.0], roughness: 0.30, metallic: 0.15 });
    parts.push({ name: "c3_axis_contacts", category: "contacts", ...buildCylinder(0.006, 1.32, 24, M), color: [0.95, 0.95, 0.95, 1.0],
                 emissive: [0.15, 0.15, 0.15], roughness: 0.4, metallic: 0.0 });
    return parts;
  }
  const ENTRIES = DATA.models.map(m => ({ kind: "model", ...m })).concat([{ kind: "morph", ...DATA.morph }]);
  const viewer = new GLBViewer(document.getElementById("canvas-0"), document.getElementById("status-0"));
  viewer.resetCamera = function () { this.yaw = -0.62; this.pitch = 0.30; this.dist = 3.45; this.panX = 0; this.panY = 0; };
  viewer.resetCamera();
  let current = null, morph = { playing: true, t: 0, dir: 1, frame: -1 };
  const dl = document.getElementById("dl-0"), stl = document.getElementById("stl-0"), dlAnim = document.getElementById("dl-anim");
  const tilt = () => !document.getElementById("chk-c3").checked;

  function legendHTML() {
    let s = `<div class="legend"><span><i class="dot" style="background:${DATA.gold}"></i>on the C3 axis</span>`;
    DATA.orbit_colors.forEach((c, n) => { s += `<span><i class="dot" style="background:${c}"></i>orbit ${n + 1}</span>`; });
    return s + '</div>';
  }
  function fmt(x) { return typeof x === "number" ? (Math.abs(x) < 1e-3 && x !== 0 ? x.toExponential(1) : (+x.toFixed(10)).toString()) : JSON.stringify(x); }
  function sideHTML(e) {
    const v = e.verification || {};
    const badge = e.kind === "morph" ? '<span class="badge badge-loc">numerical path</span>'
      : (e.badge === "Lean" ? '<span class="badge badge-opt">Lean</span>' : '<span class="badge badge-loc">numerical · θ &gt; 72° Lean</span>');
    let s = `<h2>${e.title}</h2>${badge}`;
    if (e.kind === "morph") s += `<div class="box">${e.caption}</div>`;
    else {
      s += `<div class="box"><b>Lean-proved.</b> ${e.lean}</div><div class="box"><b>Numerical.</b> ${e.numerical}</div>`;
      s += '<div class="box"><b>Parameters.</b><br>' + Object.entries(e.params).map(([k, x]) => `${k}: <code>${fmt(x)}</code>`).join("<br>") + "</div>";
    }
    s += '<div class="box"><b>Numerical check (make_n19_glb.py).</b><br>' + Object.entries(v).map(([k, x]) => `${k}: <code>${fmt(x)}</code>`).join("<br>") + "</div>";
    return s + legendHTML();
  }
  function rebuild() {
    const e = current;
    if (e.kind === "model") {
      const buf = encodeGLB(n19Parts(e.draw, e.cols, 24, tilt()), { name: e.id });
      viewer.loadGLBBuffer(buf, e.glb);
      document.getElementById("theta-pill").textContent = `θ = ${(+e.params.theta_deg).toFixed(7)}°`;
    } else { const k = morph.frame; morph.frame = -1; setFrame(k < 0 ? 0 : k); }
  }
  function show(id) {
    const e = ENTRIES.find(x => x.id === id) || ENTRIES[0];
    current = e;
    document.querySelectorAll(".model-btn").forEach(b => b.classList.toggle("active", b.dataset.id === e.id));
    document.getElementById("side").innerHTML = sideHTML(e);
    document.getElementById("morph-bar").style.display = e.kind === "morph" ? "flex" : "none";
    dlAnim.style.display = e.kind === "morph" ? "" : "none";
    if (e.kind === "model") {
      dl.href = e.glb; dl.download = e.glb.split("/").pop(); dl.textContent = "⬇ Download .glb";
      stl.href = e.glb.replace(/\.glb$/, ".stl"); stl.style.display = "";
      rebuild();
    } else {
      dlAnim.href = e.glb; dlAnim.download = "n19_morph.glb";
      morph.frame = -1; morph.t = 0; morph.dir = 1;
      document.getElementById("morph-slider").max = e.frames.length - 1;
      stl.style.display = "none";
      setFrame(0);
    }
  }
  function setFrame(k) {
    const e = current;
    k = Math.max(0, Math.min(e.frames.length - 1, k));
    if (k === morph.frame) return;
    morph.frame = k;
    const buf = encodeGLB(n19Parts(e.frames[k], e.cols, 14, tilt()), { name: `${e.id}_frame${k}` });
    viewer.loadGLBBuffer(buf, `${e.id} · frame ${k + 1}/${e.frames.length}`);
    document.getElementById("morph-slider").value = k;
    document.getElementById("morph-label").textContent = `frame ${k + 1} / ${e.frames.length} · θ = ${e.thetas[k].toFixed(7)}°`;
    document.getElementById("theta-pill").textContent = `θ = ${e.thetas[k].toFixed(7)}°`;
    if (dl.href.startsWith("blob:")) URL.revokeObjectURL(dl.href);
    dl.href = URL.createObjectURL(new Blob([buf], { type: "model/gltf-binary" }));
    dl.download = `${e.id}_frame${k + 1}.glb`; dl.textContent = "⬇ Frame .glb";
  }
  function buildBar() {
    const bar = document.getElementById("model-bar");
    bar.innerHTML = "";
    for (const e of ENTRIES) {
      const b = document.createElement("button");
      b.className = "model-btn"; b.dataset.id = e.id; b.textContent = e.title;
      b.addEventListener("click", () => show(e.id));
      bar.appendChild(b);
    }
  }
  document.getElementById("btn-reset").addEventListener("click", () => viewer.resetCamera());
  document.getElementById("btn-hole").addEventListener("click", () => { viewer.pitch = -1.45; viewer.dist = 3.2; });
  document.getElementById("chk-c3").addEventListener("change", () => rebuild());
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
  buildBar();
  show(shot || params.get("model") || "n19_morph");
  if (shot && params.get("frame")) { morph.playing = false; setFrame(+params.get("frame")); }
  if (shot && params.get("pitch")) { viewer.pitch = +params.get("pitch"); }
  if (shot) { viewer.dist = 3.25; }

  let lastTime = performance.now();
  function animate(now) {
    const dt = Math.min(0.05, (now - lastTime) / 1000);
    lastTime = now;
    if (current && current.kind === "morph" && morph.playing) {
      morph.t += morph.dir * dt * 30;
      const n = current.frames.length - 1;
      if (morph.t >= n) { morph.t = n; morph.dir = -1; }
      if (morph.t <= 0) { morph.t = 0; morph.dir = 1; }
      setFrame(Math.round(morph.t));
    }
    const flags = {
      autoRotate: !shot && document.getElementById("chk-autorotate").checked,
      sphere: document.getElementById("chk-sphere").checked, graticule: false,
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
page = page.replace('__DATA__', json.dumps(DATA, separators=(',', ':'))).replace('__ENGINE__', engine)
out = os.path.join(vdir, 'n19.html')
open(out, 'w').write(page)
print(out, len(page))
