#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""PNG contact sheet of docs/viewer/n19.html, rendered with headless Chrome (SwiftShader WebGL).
Usage: make_n19_preview.py [viewer_dir] [out.png]"""
import json, os, subprocess, sys, tempfile
from PIL import Image, ImageDraw, ImageFont
HERE = os.path.dirname(os.path.abspath(__file__))
vdir = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'docs', 'viewer'))
out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(vdir, 'n19_preview.png')
d = json.load(open(os.path.join(vdir, 'n19_data.json')))
th = d['morph']['thetas']
items = [('n19_schlafly', '', 'Schlafly packing, theta = 72.0289377 deg (C3; gold on the axis)'),
         ('n19_schlafly', '&pitch=-1.45', 'Schlafly packing, seen from the empty face'),
         ('n19_lean_exact', '', 'Exact Lean packing, theta = 72.0207499 deg'),
         ('n19_ico_minus_face', '&pitch=-1.45', 'Icosahedron minus a face (72 deg), from the hole')]
for f in (0, 60, 120):
    items.append(('n19_morph', f'&frame={f}&pitch=-1.45', f'Morph frame {f + 1}/121, theta = {th[f]:.5f} deg'))
tmp = tempfile.mkdtemp(); S = 420; tiles = []
for k, (mid, extra, title) in enumerate(items):
    png = os.path.join(tmp, f'{k:02d}.png')
    subprocess.run(['google-chrome', '--headless=new', '--no-sandbox', '--use-gl=angle', '--use-angle=swiftshader',
                    '--enable-unsafe-swiftshader', f'--window-size={S},{S}', '--virtual-time-budget=4000',
                    f'--screenshot={png}', f'file://{vdir}/n19.html#shot={mid}{extra}'],
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=120)
    tiles.append((Image.open(png).convert('RGB'), title))
cols = 4; rows = (len(tiles) + cols - 1) // cols; H = S + 44
sheet = Image.new('RGB', (cols * S, rows * H + 50), (15, 23, 42)); dr = ImageDraw.Draw(sheet)
try:
    font = ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf', 15)
    big = ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf', 20)
except OSError:
    font = big = ImageFont.load_default()
dr.text((12, 12), '19 equilateral triangles: the icosahedron minus a face (72 deg) is not optimal; Lean n19_exists proves theta > 72 deg',
        fill=(241, 245, 249), font=big)
for k, (im, title) in enumerate(tiles):
    x, y = (k % cols) * S, 50 + (k // cols) * H
    sheet.paste(im, (x, y))
    words, line, lines = title.split(), '', []
    for w in words:
        if dr.textlength(line + ' ' + w, font=font) > S - 16: lines.append(line); line = w
        else: line = (line + ' ' + w).strip()
    lines.append(line)
    for n, ln in enumerate(lines[:2]): dr.text((x + 8, y + S + 4 + 18 * n), ln, fill=(203, 213, 225), font=font)
sheet.save(out); print(out, sheet.size, len(tiles), 'tiles')
