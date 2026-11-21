// Copyright (c) 2026 Roger Schlafly. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
  function norm3(v) {
    const l = Math.hypot(v[0], v[1], v[2]) || 1e-15;
    return [v[0] / l, v[1] / l, v[2] / l];
  }
  function dot3(a, b) { return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]; }
  function cross3(a, b) {
    return [
      a[1]*b[2] - a[2]*b[1],
      a[2]*b[0] - a[0]*b[2],
      a[0]*b[1] - a[1]*b[0]
    ];
  }
  function add3(a, b) { return [a[0]+b[0], a[1]+b[1], a[2]+b[2]]; }
  function sub3(a, b) { return [a[0]-b[0], a[1]-b[1], a[2]-b[2]]; }
  function scale3(a, s) { return [a[0]*s, a[1]*s, a[2]*s]; }

  function slerpArc(u0, v0, nSteps) {
    const u = norm3(u0), v = norm3(v0);
    const d = Math.max(-1, Math.min(1, dot3(u, v)));
    const omega = Math.acos(d);
    const out = [];
    if (omega < 1e-12) {
      for (let i = 0; i <= nSteps; i++) out.push(u.slice());
      return out;
    }
    const sinO = Math.sin(omega);
    for (let i = 0; i <= nSteps; i++) {
      const t = i / nSteps;
      const a = Math.sin((1 - t) * omega) / sinO;
      const b = Math.sin(t * omega) / sinO;
      out.push(norm3([a*u[0] + b*v[0], a*u[1] + b*v[1], a*u[2] + b*v[2]]));
    }
    return out;
  }

  function buildUvSphere(radius = 0.988, nLat = 48, nLon = 96, center = [0, 0, 0]) {
    const verts = [
      center[0], center[1], center[2] + radius,
      center[0], center[1], center[2] - radius
    ];
    const norms = [
      0, 0, 1,
      0, 0, -1
    ];
    for (let i = 1; i < nLat; i++) {
      const th = Math.PI * i / nLat;
      const st = Math.sin(th), ct = Math.cos(th);
      for (let j = 0; j < nLon; j++) {
        const ph = 2 * Math.PI * j / nLon;
        const nx = st * Math.cos(ph), ny = st * Math.sin(ph), nz = ct;
        norms.push(nx, ny, nz);
        verts.push(center[0] + radius * nx, center[1] + radius * ny, center[2] + radius * nz);
      }
    }
    const ringIdx = (i, j) => 2 + (i - 1) * nLon + (j % nLon);
    const tris = [];
    for (let j = 0; j < nLon; j++) {
      tris.push(0, ringIdx(1, j), ringIdx(1, j + 1));
    }
    for (let i = 1; i < nLat - 1; i++) {
      for (let j = 0; j < nLon; j++) {
        const a = ringIdx(i, j), b = ringIdx(i + 1, j), c = ringIdx(i + 1, j + 1), d = ringIdx(i, j + 1);
        tris.push(a, b, c, a, c, d);
      }
    }
    for (let j = 0; j < nLon; j++) {
      tris.push(ringIdx(nLat - 1, j), 1, ringIdx(nLat - 1, j + 1));
    }
    return {
      verts: new Float32Array(verts),
      norms: new Float32Array(norms),
      indices: new Uint32Array(tris)
    };
  }

  function buildSphericalTriangleMesh(V, radius = 1.0030, rInner = 0.9965, subdiv = 24) {
    let v0 = norm3(V[0]), v1 = norm3(V[1]), v2 = norm3(V[2]);
    if (dot3(cross3(v0, v1), v2) < 0) { const tmp = v1; v1 = v2; v2 = tmp; }

    const unitPts = [];
    const idxMap = new Map();
    const key = (i, j) => `${i},${j}`;
    for (let i = 0; i <= subdiv; i++) {
      for (let j = 0; j <= subdiv - i; j++) {
        const k = subdiv - i - j;
        const w0 = k / subdiv, w1 = i / subdiv, w2 = j / subdiv;
        const p = norm3([
          w0*v0[0] + w1*v1[0] + w2*v2[0],
          w0*v0[1] + w1*v1[1] + w2*v2[1],
          w0*v0[2] + w1*v1[2] + w2*v2[2]
        ]);
        idxMap.set(key(i, j), unitPts.length);
        unitPts.push(p);
      }
    }
    const nCap = unitPts.length;
    const subTris = [];
    for (let i = 0; i < subdiv; i++) {
      for (let j = 0; j < subdiv - i; j++) {
        const a = idxMap.get(key(i, j));
        const b = idxMap.get(key(i + 1, j));
        const c = idxMap.get(key(i, j + 1));
        subTris.push([a, b, c]);
        if (i + j + 1 < subdiv) {
          const d = idxMap.get(key(i + 1, j + 1));
          subTris.push([b, d, c]);
        }
      }
    }

    const boundary = [];
    for (let i = 0; i < subdiv; i++) boundary.push(idxMap.get(key(i, 0)));
    for (let j = 0; j < subdiv; j++) boundary.push(idxMap.get(key(subdiv - j, j)));
    for (let k = 0; k < subdiv; k++) boundary.push(idxMap.get(key(0, subdiv - k)));

    const nB = boundary.length;
    const bNormals = new Array(nCap).fill([0, 0, 0]);
    for (let bi = 0; bi < nB; bi++) {
      const uPrev = unitPts[boundary[(bi - 1 + nB) % nB]];
      const uCurr = unitPts[boundary[bi]];
      const uNext = unitPts[boundary[(bi + 1) % nB]];
      const tau = norm3(sub3(uNext, uPrev));
      bNormals[boundary[bi]] = norm3(cross3(tau, uCurr));
    }

    const outerNorms = unitPts.map(p => p.slice());
    const innerNorms = unitPts.map(p => [-p[0], -p[1], -p[2]]);
    for (const bi of boundary) {
      const u = unitPts[bi], bn = bNormals[bi];
      outerNorms[bi] = norm3(add3(u, scale3(bn, 1.25)));
      innerNorms[bi] = norm3(add3([-u[0], -u[1], -u[2]], scale3(bn, 1.25)));
    }

    const verts = new Float32Array(nCap * 2 * 3);
    const norms = new Float32Array(nCap * 2 * 3);
    for (let i = 0; i < nCap; i++) {
      const u = unitPts[i];
      verts.set(scale3(u, radius), i * 3);
      verts.set(scale3(u, rInner), (nCap + i) * 3);
      norms.set(outerNorms[i], i * 3);
      norms.set(innerNorms[i], (nCap + i) * 3);
    }

    const tris = [];
    for (const [a, b, c] of subTris) {
      tris.push(a, b, c);
      tris.push(nCap + a, nCap + c, nCap + b);
    }
    for (let bi = 0; bi < nB; bi++) {
      const u = boundary[bi], v = boundary[(bi + 1) % nB];
      const uIn = nCap + u, vIn = nCap + v;
      tris.push(u, uIn, v, v, uIn, vIn);
    }
    return { verts, norms, indices: new Uint32Array(tris) };
  }

  function buildTriangleBorderLoop(V, sphereRadius = 1.0030, tubeRadius = 0.0085, nStepsEdge = 28, nRad = 12) {
    let v0 = norm3(V[0]), v1 = norm3(V[1]), v2 = norm3(V[2]);
    if (dot3(cross3(v0, v1), v2) < 0) { const tmp = v1; v1 = v2; v2 = tmp; }

    const arc01 = slerpArc(v0, v1, nStepsEdge).slice(0, -1);
    const arc12 = slerpArc(v1, v2, nStepsEdge).slice(0, -1);
    const arc20 = slerpArc(v2, v0, nStepsEdge).slice(0, -1);
    const pts = arc01.concat(arc12, arc20);
    const nLoop = pts.length;

    const verts = [], norms = [], tris = [];
    for (let i = 0; i < nLoop; i++) {
      const pPrev = pts[(i - 1 + nLoop) % nLoop];
      const p = pts[i];
      const pNext = pts[(i + 1) % nLoop];

      let tIn = sub3(p, pPrev);
      tIn = norm3(sub3(tIn, scale3(p, dot3(tIn, p))));
      let tOut = sub3(pNext, p);
      tOut = norm3(sub3(tOut, scale3(p, dot3(tOut, p))));

      const tau = norm3(add3(tIn, tOut));
      const nHat = p;
      const bHat = norm3(cross3(tau, nHat));
      const cosHalf = Math.max(dot3(tIn, tau), 0.5);
      const miterScale = 1.0 / cosHalf;
      const c = scale3(p, sphereRadius);

      for (let j = 0; j < nRad; j++) {
        const a = 2 * Math.PI * j / nRad;
        const ca = Math.cos(a), sa = Math.sin(a);
        const off = add3(scale3(nHat, ca), scale3(bHat, sa * miterScale));
        const nOut = norm3(add3(scale3(nHat, ca), scale3(bHat, sa / miterScale)));
        const pt = add3(c, scale3(off, tubeRadius));
        verts.push(pt[0], pt[1], pt[2]);
        norms.push(nOut[0], nOut[1], nOut[2]);
      }
    }
    for (let i = 0; i < nLoop; i++) {
      const iNext = (i + 1) % nLoop;
      const b0 = i * nRad, b1 = iNext * nRad;
      for (let j = 0; j < nRad; j++) {
        const jn = (j + 1) % nRad;
        const a = b0 + j, b = b1 + j, c = b1 + jn, d = b0 + jn;
        tris.push(a, d, b, b, d, c);
      }
    }
    return {
      verts: new Float32Array(verts),
      norms: new Float32Array(norms),
      indices: new Uint32Array(tris)
    };
  }

  function mergeMeshes(list) {
    let vLen = 0, iLen = 0;
    for (const m of list) { vLen += m.verts.length; iLen += m.indices.length; }
    const verts = new Float32Array(vLen);
    const norms = new Float32Array(vLen);
    const indices = new Uint32Array(iLen);
    let vOff = 0, iOff = 0, vertBase = 0;
    for (const m of list) {
      verts.set(m.verts, vOff);
      norms.set(m.norms, vOff);
      for (let k = 0; k < m.indices.length; k++) indices[iOff + k] = m.indices[k] + vertBase;
      vOff += m.verts.length;
      iOff += m.indices.length;
      vertBase += m.verts.length / 3;
    }
    return { verts, norms, indices };
  }

  function buildGraticuleTorus(axis = "eq", sphereRadius = 0.9945, tubeRadius = 0.0016, nSeg = 96, nRad = 8) {
    const verts = [], norms = [], tris = [];
    for (let i = 0; i < nSeg; i++) {
      const a = 2 * Math.PI * i / nSeg;
      const ca = Math.cos(a), sa = Math.sin(a);
      let p, tau;
      if (axis === "eq") { p = [ca, sa, 0]; tau = [-sa, ca, 0]; }
      else if (axis === "mer0") { p = [ca, 0, sa]; tau = [-sa, 0, ca]; }
      else { p = [0, ca, sa]; tau = [0, -sa, ca]; }
      const nHat = p;
      const bHat = norm3(cross3(tau, nHat));
      const c = scale3(p, sphereRadius);
      for (let j = 0; j < nRad; j++) {
        const r = 2 * Math.PI * j / nRad;
        const cr = Math.cos(r), sr = Math.sin(r);
        const nOut = add3(scale3(nHat, cr), scale3(bHat, sr));
        const pt = add3(c, scale3(nOut, tubeRadius));
        verts.push(pt[0], pt[1], pt[2]);
        norms.push(nOut[0], nOut[1], nOut[2]);
      }
    }
    for (let i = 0; i < nSeg; i++) {
      const iNext = (i + 1) % nSeg;
      const b0 = i * nRad, b1 = iNext * nRad;
      for (let j = 0; j < nRad; j++) {
        const jn = (j + 1) % nRad;
        const a = b0 + j, b = b1 + j, c = b1 + jn, d = b0 + jn;
        tris.push(a, d, b, b, d, c);
      }
    }
    return {
      verts: new Float32Array(verts),
      norms: new Float32Array(norms),
      indices: new Uint32Array(tris)
    };
  }

  function buildSceneParts(cfg) {
    const parts = [];
    const sph = buildUvSphere(0.988, 48, 96);
    parts.push({ name: "unit_sphere", category: "sphere", ...sph, color: [0.91, 0.93, 0.96, 1.0], roughness: 0.75, metallic: 0.04 });

    const grat = mergeMeshes([
      buildGraticuleTorus("eq", 0.9945, 0.0016),
      buildGraticuleTorus("mer0", 0.9945 - 2.4 * 0.0016, 0.0016),
      buildGraticuleTorus("mer90", 0.9945 - 4.8 * 0.0016, 0.0016)
    ]);
    parts.push({ name: "reference_graticule", category: "graticule", ...grat, color: [0.68, 0.72, 0.78, 1.0], roughness: 0.6, metallic: 0.05 });

    const borderLoops = [];
    const nTris = cfg.vertices.length;
    for (let i = 0; i < nTris; i++) {
      const triMesh = buildSphericalTriangleMesh(cfg.vertices[i], 1.0030, 0.9965, 24);
      parts.push({
        name: cfg.triangle_labels[i] || `T_${i}`,
        category: "triangle",
        ...triMesh,
        color: PALETTE_RGBA[i % PALETTE_RGBA.length],
        roughness: 0.38,
        metallic: 0.08
      });
      borderLoops.push(buildTriangleBorderLoop(cfg.vertices[i], 1.0030 + i * 0.00015, 0.0085, 28, 12));
    }

    const edgesMesh = mergeMeshes(borderLoops);
    parts.push({ name: "triangle_edges", category: "edges", ...edgesMesh, color: [0.10, 0.12, 0.16, 1.0], roughness: 0.30, metallic: 0.15 });

    if (cfg.incidences && cfg.incidences.length > 0) {
      const uniqCenters = [];
      const contactMeshes = [];
      for (const inc of cfg.incidences) {
        const c = scale3(norm3(inc.point), 1.0030);
        const isDup = uniqCenters.some(q => Math.hypot(c[0]-q[0], c[1]-q[1], c[2]-q[2]) < 1e-4);
        if (!isDup) {
          uniqCenters.push(c);
          contactMeshes.push(buildUvSphere(0.024, 14, 24, c));
        }
      }
      if (contactMeshes.length > 0) {
        const cMesh = mergeMeshes(contactMeshes);
        parts.push({
          name: "contact_incidences",
          category: "contacts",
          ...cMesh,
          color: [1.0, 0.84, 0.10, 1.0],
          emissive: [0.22, 0.16, 0.0],
          roughness: 0.22,
          metallic: 0.45
        });
      }
    }
    return parts;
  }

  function encodeGLB(parts, metadata) {
    const bufferViews = [], accessors = [], materials = [], meshes = [], nodes = [];
    const chunks = [];
    let byteOffset = 0;

    function pushBytes(typedArr, target) {
      const raw = new Uint8Array(typedArr.buffer, typedArr.byteOffset, typedArr.byteLength);
      const pad = (4 - (raw.byteLength % 4)) % 4;
      const chunk = new Uint8Array(raw.byteLength + pad);
      chunk.set(raw);
      chunks.push(chunk);
      const bv = { buffer: 0, byteOffset, byteLength: raw.byteLength };
      if (target) bv.target = target;
      const idx = bufferViews.length;
      bufferViews.push(bv);
      byteOffset += chunk.byteLength;
      return idx;
    }

    function minMaxVec3(arr) {
      const min = [Infinity, Infinity, Infinity], max = [-Infinity, -Infinity, -Infinity];
      for (let i = 0; i < arr.length; i += 3) {
        for (let k = 0; k < 3; k++) {
          const v = arr[i + k];
          if (v < min[k]) min[k] = v;
          if (v > max[k]) max[k] = v;
        }
      }
      return { min, max };
    }

    for (const p of parts) {
      const bvV = pushBytes(p.verts, 34962);
      const bvN = pushBytes(p.norms, 34962);
      const bvI = pushBytes(p.indices, 34963);
      const mmV = minMaxVec3(p.verts);
      const mmN = minMaxVec3(p.norms);
      let maxI = 0;
      for (let i = 0; i < p.indices.length; i++) if (p.indices[i] > maxI) maxI = p.indices[i];

      const accV = accessors.length;
      accessors.push({ bufferView: bvV, byteOffset: 0, componentType: 5126, count: p.verts.length / 3, type: "VEC3", min: mmV.min, max: mmV.max });
      const accN = accessors.length;
      accessors.push({ bufferView: bvN, byteOffset: 0, componentType: 5126, count: p.norms.length / 3, type: "VEC3", min: mmN.min, max: mmN.max });
      const accI = accessors.length;
      accessors.push({ bufferView: bvI, byteOffset: 0, componentType: 5125, count: p.indices.length, type: "SCALAR", min: [0], max: [maxI] });

      const matIdx = materials.length;
      const mat = {
        name: p.name + "_mat",
        pbrMetallicRoughness: {
          baseColorFactor: p.color,
          roughnessFactor: p.roughness ?? 0.45,
          metallicFactor: p.metallic ?? 0.1
        },
        doubleSided: false
      };
      if (p.emissive) mat.emissiveFactor = p.emissive;
      materials.push(mat);

      const meshIdx = meshes.length;
      meshes.push({
        name: p.name,
        primitives: [{ attributes: { POSITION: accV, NORMAL: accN }, indices: accI, material: matIdx, mode: 4 }]
      });
      nodes.push({ name: p.name, mesh: meshIdx });
    }

    const rootIdx = nodes.length;
    nodes.push({ name: metadata.name || "Packing", children: nodes.map((_, i) => i) });

    const gltf = {
      asset: { version: "2.0", generator: "sphere-triangles/viewer.html (watertight 2-manifold)" },
      scene: 0,
      scenes: [{ name: "Scene", nodes: [rootIdx] }],
      nodes, meshes, materials, accessors, bufferViews,
      buffers: [{ byteLength: byteOffset }]
    };

    const jsonEncoder = new TextEncoder();
    let jsonBytes = jsonEncoder.encode(JSON.stringify(gltf));
    const jsonPad = (4 - (jsonBytes.byteLength % 4)) % 4;
    if (jsonPad > 0) {
      const padded = new Uint8Array(jsonBytes.byteLength + jsonPad);
      padded.set(jsonBytes);
      for (let i = 0; i < jsonPad; i++) padded[jsonBytes.byteLength + i] = 0x20;
      jsonBytes = padded;
    }

    const totalLen = 12 + 8 + jsonBytes.byteLength + 8 + byteOffset;
    const out = new ArrayBuffer(totalLen);
    const dv = new DataView(out);
    const u8 = new Uint8Array(out);

    dv.setUint32(0, 0x46546C67, true);
    dv.setUint32(4, 2, true);
    dv.setUint32(8, totalLen, true);
    dv.setUint32(12, jsonBytes.byteLength, true);
    dv.setUint32(16, 0x4E4F534A, true);
    u8.set(jsonBytes, 20);

    const binHeaderOff = 20 + jsonBytes.byteLength;
    dv.setUint32(binHeaderOff, byteOffset, true);
    dv.setUint32(binHeaderOff + 4, 0x004E4942, true);
    let pos = binHeaderOff + 8;
    for (const c of chunks) { u8.set(c, pos); pos += c.byteLength; }
    return out;
  }

  function parseGLB(arrayBuffer) {
    const dv = new DataView(arrayBuffer);
    const magic = dv.getUint32(0, true);
    if (magic !== 0x46546C67) throw new Error("Not a valid .glb file");
    const jsonLen = dv.getUint32(12, true);
    const jsonStr = new TextDecoder().decode(new Uint8Array(arrayBuffer, 20, jsonLen));
    const gltf = JSON.parse(jsonStr);
    const binOff = 20 + jsonLen + 8;

    function getAccArray(accIdx) {
      const acc = gltf.accessors[accIdx];
      const bv = gltf.bufferViews[acc.bufferView];
      const offset = binOff + (bv.byteOffset || 0) + (acc.byteOffset || 0);
      const comps = acc.type === "VEC3" ? 3 : acc.type === "VEC2" ? 2 : 1;
      const len = acc.count * comps;
      if (acc.componentType === 5126) return new Float32Array(arrayBuffer, offset, len);
      if (acc.componentType === 5125) return new Uint32Array(arrayBuffer, offset, len);
      if (acc.componentType === 5123) {
        const u16 = new Uint16Array(arrayBuffer, offset, len);
        const u32 = new Uint32Array(len);
        for (let i = 0; i < len; i++) u32[i] = u16[i];
        return u32;
      }
      throw new Error("Unsupported componentType " + acc.componentType);
    }

    const parsedParts = [];
    for (const mesh of (gltf.meshes || [])) {
      for (const prim of (mesh.primitives || [])) {
        const verts = getAccArray(prim.attributes.POSITION);
        const norms = getAccArray(prim.attributes.NORMAL);
        const indices = getAccArray(prim.indices);
        const mat = gltf.materials && prim.material != null ? gltf.materials[prim.material] : {};
        const pbr = mat.pbrMetallicRoughness || {};
        parsedParts.push({
          name: mesh.name || "part",
          verts, norms, indices,
          color: pbr.baseColorFactor || [0.8, 0.8, 0.8, 1.0],
          roughness: pbr.roughnessFactor ?? 0.45,
          metallic: pbr.metallicFactor ?? 0.1,
          emissive: mat.emissiveFactor || [0, 0, 0]
        });
      }
    }
    return parsedParts;
  }

  const VS_SRC = `
    attribute vec3 aPos;
    attribute vec3 aNorm;
    uniform mat4 uProj;
    uniform mat4 uView;
    varying vec3 vNorm;
    varying vec3 vViewPos;
    void main() {
      vec4 viewPos = uView * vec4(aPos, 1.0);
      vViewPos = viewPos.xyz;
      vNorm = mat3(uView) * aNorm;
      gl_Position = uProj * viewPos;
    }
  `;

  const FS_SRC = `
    precision highp float;
    varying vec3 vNorm;
    varying vec3 vViewPos;
    uniform vec4 uColor;
    uniform vec3 uEmissive;
    uniform float uRoughness;
    uniform float uMetallic;
    void main() {
      vec3 N = normalize(vNorm);
      vec3 V = normalize(-vViewPos);

      vec3 L1 = normalize(vec3(0.55, 0.72, 0.68));
      vec3 L2 = normalize(vec3(-0.65, -0.35, 0.45));
      vec3 L3 = normalize(vec3(0.0, 0.85, -0.52));

      float diff1 = max(dot(N, L1), 0.0);
      float diff2 = max(dot(N, L2), 0.0);
      float diff3 = max(dot(N, L3), 0.0);

      vec3 H1 = normalize(L1 + V);
      float shininess = mix(96.0, 10.0, clamp(uRoughness, 0.05, 0.95));
      float spec1 = pow(max(dot(N, H1), 0.0), shininess) * mix(0.22, 0.65, 1.0 - uRoughness);

      float hemi = 0.5 * N.y + 0.5;
      vec3 ambient = mix(vec3(0.16, 0.19, 0.25), vec3(0.34, 0.38, 0.45), hemi);

      vec3 base = uColor.rgb;
      vec3 lit = base * (ambient + 0.78 * diff1 + 0.28 * diff2 + 0.18 * diff3)
               + mix(vec3(1.0), base, uMetallic) * spec1
               + uEmissive;

      float rim = pow(1.0 - max(dot(N, V), 0.0), 3.2) * 0.14;
      lit += rim * vec3(0.65, 0.78, 0.95);

      gl_FragColor = vec4(pow(clamp(lit, 0.0, 1.0), vec3(1.0 / 1.08)), uColor.a);
    }
  `;

  function mat4Perspective(fovRad, aspect, near, far) {
    const f = 1.0 / Math.tan(fovRad / 2);
    const nf = 1 / (near - far);
    return new Float32Array([
      f / aspect, 0, 0, 0,
      0, f, 0, 0,
      0, 0, (far + near) * nf, -1,
      0, 0, (2 * far * near) * nf, 0
    ]);
  }

  function mat4OrbitView(yaw, pitch, dist, panX, panY) {
    const cy = Math.cos(yaw), sy = Math.sin(yaw);
    const cp = Math.cos(pitch), sp = Math.sin(pitch);

    const r00 = -sy,       r01 = cy,       r02 = 0;
    const r10 = -sp * cy,  r11 = -sp * sy, r12 = cp;
    const r20 =  cp * cy,  r21 =  cp * sy, r22 = sp;

    return new Float32Array([
      r00, r10, r20, 0,
      r01, r11, r21, 0,
      r02, r12, r22, 0,
      panX, panY, -dist, 1
    ]);
  }

  class GLBViewer {
    constructor(canvas, statusEl) {
      this.canvas = canvas;
      this.statusEl = statusEl;
      const gl = canvas.getContext("webgl", { antialias: true, alpha: false });
      if (!gl) {
        statusEl.textContent = "WebGL not available";
        return;
      }
      this.gl = gl;
      this.extUint = gl.getExtension("OES_element_index_uint");

      const vs = this.compileShader(gl.VERTEX_SHADER, VS_SRC);
      const fs = this.compileShader(gl.FRAGMENT_SHADER, FS_SRC);
      const prog = gl.createProgram();
      gl.attachShader(prog, vs);
      gl.attachShader(prog, fs);
      gl.linkProgram(prog);
      this.prog = prog;

      this.loc = {
        aPos: gl.getAttribLocation(prog, "aPos"),
        aNorm: gl.getAttribLocation(prog, "aNorm"),
        uProj: gl.getUniformLocation(prog, "uProj"),
        uView: gl.getUniformLocation(prog, "uView"),
        uColor: gl.getUniformLocation(prog, "uColor"),
        uEmissive: gl.getUniformLocation(prog, "uEmissive"),
        uRoughness: gl.getUniformLocation(prog, "uRoughness"),
        uMetallic: gl.getUniformLocation(prog, "uMetallic")
      };

      this.gpuParts = [];
      this.resetCamera();
      this.dragging = false;
      this.dragButton = 0;
      this.lastX = 0;
      this.lastY = 0;
      this.lastInteractTime = 0;
      this.bindEvents();
    }

    resetCamera() {
      this.yaw = -0.62;
      this.pitch = 0.34;
      this.dist = 2.85;
      this.panX = 0.0;
      this.panY = 0.0;
    }

    compileShader(type, src) {
      const gl = this.gl;
      const s = gl.createShader(type);
      gl.shaderSource(s, src);
      gl.compileShader(s);
      return s;
    }

    loadGLBBuffer(arrayBuffer, label = "") {
      const gl = this.gl;
      const parts = parseGLB(arrayBuffer);
      for (const old of this.gpuParts) {
        gl.deleteBuffer(old.vbo);
        gl.deleteBuffer(old.nbo);
        gl.deleteBuffer(old.ibo);
      }
      this.gpuParts = [];
      let totalTris = 0;

      for (const p of parts) {
        const vbo = gl.createBuffer();
        gl.bindBuffer(gl.ARRAY_BUFFER, vbo);
        gl.bufferData(gl.ARRAY_BUFFER, p.verts, gl.STATIC_DRAW);

        const nbo = gl.createBuffer();
        gl.bindBuffer(gl.ARRAY_BUFFER, nbo);
        gl.bufferData(gl.ARRAY_BUFFER, p.norms, gl.STATIC_DRAW);

        const ibo = gl.createBuffer();
        gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, ibo);
        let indexType = gl.UNSIGNED_INT;
        if (!this.extUint) {
          gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint16Array(p.indices), gl.STATIC_DRAW);
          indexType = gl.UNSIGNED_SHORT;
        } else {
          gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, p.indices, gl.STATIC_DRAW);
        }

        const lname = (p.name || "").toLowerCase();
        let category = "triangle";
        if (lname.includes("unit_sphere")) category = "sphere";
        else if (lname.includes("graticule")) category = "graticule";
        else if (lname.includes("edge")) category = "edges";
        else if (lname.includes("contact")) category = "contacts";

        this.gpuParts.push({
          name: p.name,
          category,
          vbo, nbo, ibo,
          count: p.indices.length,
          indexType,
          color: p.color || [0.8, 0.8, 0.8, 1.0],
          emissive: p.emissive || [0, 0, 0],
          roughness: p.roughness ?? 0.45,
          metallic: p.metallic ?? 0.1
        });
        totalTris += p.indices.length / 3;
      }
      const kb = (arrayBuffer.byteLength / 1024).toFixed(1);
      this.statusEl.textContent = `${label} (${kb} KB · ${this.gpuParts.length} meshes · ${totalTris.toLocaleString()} tris)`;
    }

    bindEvents() {
      const c = this.canvas;
      c.addEventListener("contextmenu", e => e.preventDefault());
      c.addEventListener("pointerdown", e => {
        this.dragging = true;
        this.dragButton = e.button;
        this.lastX = e.clientX;
        this.lastY = e.clientY;
        this.lastInteractTime = performance.now();
        c.setPointerCapture(e.pointerId);
      });
      c.addEventListener("pointermove", e => {
        if (!this.dragging) return;
        const dx = e.clientX - this.lastX;
        const dy = e.clientY - this.lastY;
        this.lastX = e.clientX;
        this.lastY = e.clientY;
        this.lastInteractTime = performance.now();
        if (this.dragButton === 2 || e.shiftKey) {
          this.panX += dx * 0.003;
          this.panY -= dy * 0.003;
        } else {
          this.yaw += dx * 0.0075;
          this.pitch = Math.max(-1.52, Math.min(1.52, this.pitch + dy * 0.0075));
        }
      });
      const stopDrag = () => {
        if (this.dragging) {
          this.dragging = false;
          this.lastInteractTime = performance.now();
        }
      };
      c.addEventListener("pointerup", stopDrag);
      c.addEventListener("pointercancel", stopDrag);
      c.addEventListener("wheel", e => {
        e.preventDefault();
        this.lastInteractTime = performance.now();
        const factor = Math.exp(e.deltaY * 0.001);
        this.dist = Math.max(1.45, Math.min(7.0, this.dist * factor));
      }, { passive: false });
    }

    render(dt, flags) {
      const gl = this.gl;
      if (!gl || this.canvas.offsetParent === null) return;
      if (flags.autoRotate && !this.dragging && (performance.now() - this.lastInteractTime > 1200)) {
        this.yaw += dt * 0.22;
      }

      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = Math.max(1, Math.floor(this.canvas.clientWidth * dpr));
      const h = Math.max(1, Math.floor(this.canvas.clientHeight * dpr));
      if (this.canvas.width !== w || this.canvas.height !== h) {
        this.canvas.width = w;
        this.canvas.height = h;
      }

      gl.viewport(0, 0, w, h);
      gl.enable(gl.DEPTH_TEST);
      gl.depthFunc(gl.LEQUAL);
      gl.enable(gl.CULL_FACE);
      gl.cullFace(gl.BACK);
      gl.clearColor(0.06, 0.09, 0.15, 1.0);
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);

      gl.useProgram(this.prog);
      const proj = mat4Perspective(0.68, w / h, 0.1, 20.0);
      const view = mat4OrbitView(this.yaw, this.pitch, this.dist, this.panX, this.panY);
      gl.uniformMatrix4fv(this.loc.uProj, false, proj);
      gl.uniformMatrix4fv(this.loc.uView, false, view);

      gl.enableVertexAttribArray(this.loc.aPos);
      gl.enableVertexAttribArray(this.loc.aNorm);

      for (const part of this.gpuParts) {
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
  }

