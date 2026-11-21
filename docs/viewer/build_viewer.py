#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Write self-contained packing viewers from coordinates already in the repository.

The HTML files embed every vertex. They do not fetch a model, a script, or a stylesheet.
"""
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent


def norm(v):
    n = math.sqrt(sum(x * x for x in v))
    return [x / n for x in v]


def tri(a, b, c):
    return [norm(a), norm(b), norm(c)]


def sq_verts(c, e1, e2, s, t):
    out = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            out.append(norm([t * c[i] + s * (s1 * e1[i] + s2 * e2[i]) for i in range(3)]))
    # order around the boundary: ++, +-, --, -+ in a cycle
    pp, pm, mp, mm = out[0], out[1], out[2], out[3]
    # out order is s1,s2 = (1,1),(1,-1),(-1,1),(-1,-1)
    return [pp, pm, mm, mp]


def n3_squares():
    s = math.sqrt(3) / 2
    t = 0.5
    r3 = math.sqrt(3)
    frames = [
        ([1, 0, 0], [0, 1, 0], [0, 0, 1]),
        ([-0.5, r3 / 2, 0], [-r3 / 2, -0.5, 0], [0, 0, 1]),
        ([-0.5, -r3 / 2, 0], [r3 / 2, -0.5, 0], [0, 0, 1]),
    ]
    return [sq_verts(c, e1, e2, s, t) for c, e1, e2 in frames]


def n4_squares():
    tau = (math.sqrt(5) - 1) / 2
    w = math.sqrt(tau)
    u = math.sqrt(2)
    a = tau / u
    b = w
    c = u * (2 - tau) / 2
    d = u * (2 - 3 * tau) / 2
    e = (2 - 3 * tau) / w
    sq0 = [[a, b, -a], [-d, -e, -c], [-c, -e, -d], [-a, b, a]]
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    faces = []
    for sg in signs:
        faces.append([norm([sg[k] * v[k] for k in range(3)]) for v in sq0])
    return faces


def tetra():
    raw = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    v = [norm(p) for p in raw]
    faces = []
    for i in range(4):
        rest = [v[j] for j in range(4) if j != i]
        # positive orientation toward the omitted vertex's opposite
        faces.append(rest)
    return faces


def class_I_II():
    # Coordinates from the N=2,3,4 manuscript: poles and the three base points at height -1/3.
    s2, s6 = math.sqrt(2), math.sqrt(6)
    B0 = [s2 / 3, -s6 / 3, -1 / 3]
    B1 = [s2 / 3, s6 / 3, -1 / 3]
    B2 = [-2 * s2 / 3, 0, -1 / 3]
    P = [0, 0, 1]
    M = [0, 0, -1]
    def flipz(v):
        return [v[0], v[1], -v[2]]
    cls1 = [tri(P, B0, B1), tri(P, B1, B2), tri(P, B2, B0)]
    cls2 = [tri(M, flipz(B1), flipz(B0)), tri(P, B1, B2), tri(P, B2, B0)]
    return cls1, cls2


def octants():
    e = {
        "x": [1, 0, 0],
        "y": [0, 1, 0],
        "z": [0, 0, 1],
    }
    faces = []
    for sx in (1, -1):
        for sy in (1, -1):
            for sz in (1, -1):
                a = [sx, 0, 0]
                b = [0, sy, 0]
                c = [0, 0, sz]
                if sx * sy * sz < 0:
                    b, c = c, b
                faces.append([a, b, c])
    return faces


def twist_octants():
    c, s = 3 / 5, 4 / 5
    faces = []
    base = octants()
    for face in base:
        if all(p[2] >= 0 for p in face):
            faces.append(face)
        else:
            turned = []
            for p in face:
                x, y, z = p
                turned.append([c * x - s * y, s * x + c * y, z])
            faces.append(turned)
    return faces


def load_json_faces(path, key_path):
    data = json.loads(path.read_text())
    cur = data
    for k in key_path:
        cur = cur[k]
    return cur


def packings():
    cls1, cls2 = class_I_II()
    n5 = json.loads((ROOT / "results/n5/n5_best.json").read_text())
    locs = n5["local_optima_configs"]
    n6 = json.loads((ROOT / "results/n6/n6_best.json").read_text())["vertices"]
    items = [
        ("n3-triangles-class-I", "N=3 triangles, Class I",
         "Lean: one of the two optimal classes at 120 degrees. Three faces of the regular tetrahedron.",
         cls1, "triangle"),
        ("n3-triangles-class-II", "N=3 triangles, Class II",
         "Lean: the other optimal class at 120 degrees. One triangle is the antipode of a tetrahedron face.",
         cls2, "triangle"),
        ("n4-triangles", "N=4 triangles, tetrahedron",
         "Lean: the unique optimal packing at 120 degrees, as a vertex set.",
         tetra(), "triangle"),
        ("n5-triangles", "N=5 triangles, K2,3",
         "Lean proves this packing is optimal at cos theta = -1/7 and unique up to O(3); the bound and uniqueness use native_decide.",
         locs[0]["vertices"], "triangle"),
        ("n5-triangles-local-a", "N=5 triangles, numerical local A",
         "A numerical local maximum near 97.628 degrees from results/n5/n5_best.json. Not a certified optimum.",
         locs[1]["vertices"], "triangle"),
        ("n5-triangles-local-b", "N=5 triangles, numerical local B",
         "A numerical local maximum near 97.625 degrees from results/n5/n5_best.json. Not a certified optimum.",
         locs[2]["vertices"], "triangle"),
        ("n6-triangles", "N=6 triangles, D3 candidate",
         "The local certificate in results/n6. Global optimality is open.",
         n6, "triangle"),
        ("n8-triangles-octahedron", "N=8 triangles, regular octahedron",
         "Lean: the corner-to-corner case of the twisted-octahedron classification. Edge cosine 0.",
         octants(), "triangle"),
        ("n8-triangles-twist", "N=8 triangles, twist cosine 3/5",
         "Lean: another optimal packing, the lower octants rotated by the angle with cosine 3/5. Not an orthogonal image of the regular octahedron.",
         twist_octants(), "triangle"),
        ("n3-squares", "N=3 squares, right prism",
         "Lean: the unique optimal packing, including the spin about each centre. Circumradius arccos(1/sqrt(7)).",
         n3_squares(), "square"),
        ("n4-squares", "N=4 squares, D2 candidate",
         "The exact packing at R* = arctan sqrt(1+sqrt(5)). The interval search gives an upper bound 0.01 above the floating-point value. Exact optimality is open.",
         n4_squares(), "square"),
    ]
    return [
        {"id": i, "title": t, "blurb": b, "faces": f, "kind": k}
        for i, t, b, f, k in items
    ]


PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>__TITLE__</title>
<style>
  :root { color-scheme: dark; }
  body { margin: 0; font: 15px/1.45 system-ui, sans-serif; background: #0f172a; color: #e2e8f0; }
  header { padding: 14px 18px 8px; }
  h1 { font-size: 1.15rem; margin: 0 0 6px; }
  p { margin: 0; color: #94a3b8; max-width: 70rem; }
  .bar { display: flex; flex-wrap: wrap; gap: 8px; padding: 10px 18px; align-items: center; }
  select, a.btn { background: #1e293b; color: #e2e8f0; border: 1px solid #334155; border-radius: 8px; padding: 6px 8px; }
  a.btn { text-decoration: none; }
  canvas { width: min(920px, 100vw); height: min(680px, 78vh); display: block; margin: 0 auto; touch-action: none; background: radial-gradient(circle at 50% 45%, #1e293b, #020617 72%); }
  footer { padding: 8px 18px 18px; color: #94a3b8; font-size: 0.85rem; }
</style>
</head>
<body>
<header>
  <h1 id="title">__TITLE__</h1>
  <p id="blurb"></p>
</header>
<div class="bar">
  <label>Packing <select id="pick"></select></label>
  <a class="btn" id="all" href="index.html">All packings</a>
  <a class="btn" id="rp2" href="rp2.html">RP&sup2; packings (animated)</a>
  <a class="btn" id="n19" href="n19.html">19 triangles (animated)</a>
  <a class="btn" id="viewers" href="viewers.html">All viewers</a>
</div>
<canvas id="c" width="920" height="680"></canvas>
<footer>Drag to rotate. Scroll to zoom. Vertices are embedded in this file. No model file is loaded.</footer>
<script>
const PACKINGS = __DATA__;
const ONLY = __ONLY__;
const canvas = document.getElementById("c");
const ctx = canvas.getContext("2d");
const pick = document.getElementById("pick");
const title = document.getElementById("title");
const blurb = document.getElementById("blurb");
const list = ONLY ? PACKINGS.filter(p => p.id === ONLY) : PACKINGS;
list.forEach(p => {
  const o = document.createElement("option");
  o.value = p.id; o.textContent = p.title; pick.appendChild(o);
});
let yaw = 0.6, pitch = 0.35, dist = 2.6;
function current() {
  const id = (location.hash || "").slice(1);
  return list.find(p => p.id === id) || list[0];
}
function show(p) {
  pick.value = p.id; title.textContent = p.title; blurb.textContent = p.blurb;
  if (!ONLY) history.replaceState(null, "", "#" + p.id);
}
pick.onchange = () => { location.hash = pick.value; draw(); };
let drag = null;
canvas.onpointerdown = e => { drag = {x: e.clientX, y: e.clientY, yaw, pitch}; canvas.setPointerCapture(e.pointerId); };
canvas.onpointermove = e => {
  if (!drag) return;
  yaw = drag.yaw + (e.clientX - drag.x) * 0.01;
  pitch = Math.max(-1.2, Math.min(1.2, drag.pitch + (e.clientY - drag.y) * 0.01));
  draw();
};
canvas.onpointerup = () => { drag = null; };
canvas.onwheel = e => { dist = Math.max(1.6, Math.min(6, dist * (e.deltaY > 0 ? 1.06 : 0.94))); e.preventDefault(); draw(); };
function rot(v) {
  const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
  let x = cy * v[0] + sy * v[2], z = -sy * v[0] + cy * v[2], y = v[1];
  return [x, cp * y - sp * z, sp * y + cp * z];
}
function proj(v) {
  const p = rot(v), z = p[2] + dist;
  const s = 0.46 * canvas.width / z;
  return [canvas.width / 2 + p[0] * s, canvas.height / 2 - p[1] * s, z];
}
function slerp(a, b, n) {
  const d = Math.max(-1, Math.min(1, a[0]*b[0] + a[1]*b[1] + a[2]*b[2]));
  const th = Math.acos(d), pts = [];
  for (let i = 0; i <= n; i++) {
    const t = i / n;
    let v;
    if (th < 1e-6) v = a.map((x, k) => (1 - t) * x + t * b[k]);
    else v = a.map((x, k) => (Math.sin((1 - t) * th) * x + Math.sin(t * th) * b[k]) / Math.sin(th));
    const nr = Math.hypot(v[0], v[1], v[2]);
    pts.push(v.map(x => x / nr));
  }
  return pts;
}
function draw() {
  const p = current(); show(p);
  ctx.clearRect(0, 0, canvas.width, canvas.height);
  ctx.strokeStyle = "#334155"; ctx.lineWidth = 1;
  for (const ring of [0, 1]) {
    ctx.beginPath();
    for (let i = 0; i <= 96; i++) {
      const t = 2 * Math.PI * i / 96;
      const v = ring ? [Math.cos(t), 0, Math.sin(t)] : [Math.cos(t), Math.sin(t), 0];
      const q = proj(v);
      i ? ctx.lineTo(q[0], q[1]) : ctx.moveTo(q[0], q[1]);
    }
    ctx.stroke();
  }
  const faces = p.faces.map(face => {
    const r = face.reduce((s, v) => s.map((x, i) => x + v[i]), [0, 0, 0]).map(x => x / face.length);
    const view = rot(r);
    return {face, depth: view[2]};
  }).sort((a, b) => a.depth - b.depth);
  const cols = ["#38bdf8", "#f59e0b", "#a3e635", "#f472b6", "#c4b5fd", "#fb7185", "#22d3ee", "#facc15"];
  faces.forEach((item, idx) => {
    const face = item.face;
    ctx.beginPath();
    let started = false;
    for (let i = 0; i < face.length; i++) {
      for (const v of slerp(face[i], face[(i + 1) % face.length], 18)) {
        const q = proj(v);
        if (!started) { ctx.moveTo(q[0], q[1]); started = true; } else ctx.lineTo(q[0], q[1]);
      }
    }
    ctx.closePath();
    ctx.fillStyle = cols[idx % cols.length] + "99";
    ctx.strokeStyle = "#f8fafc";
    ctx.lineWidth = 1.4;
    ctx.fill(); ctx.stroke();
  });
}
draw();
window.onhashchange = draw;
</script>
</body>
</html>
"""


def main():
    packs = packings()
    data = json.dumps(packs)
    index = PAGE.replace("__TITLE__", "Spherical triangle and square packings").replace("__DATA__", data).replace("__ONLY__", "null")
    (OUT / "index.html").write_text(index)
    for p in packs:
        one = [p]
        html = (
            PAGE.replace("__TITLE__", p["title"])
            .replace("__DATA__", json.dumps(one))
            .replace("__ONLY__", json.dumps(p["id"]))
        )
        (OUT / f"{p['id']}.html").write_text(html)
    print(f"wrote {1 + len(packs)} pages in {OUT}")


if __name__ == "__main__":
    main()
