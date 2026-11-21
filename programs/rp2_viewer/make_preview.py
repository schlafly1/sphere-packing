#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Render a PNG contact sheet of all models in docs/viewer/rp2.html with headless Chrome (SwiftShader WebGL).
Usage: make_preview.py [viewer_dir] [out.png]"""
import json, os, subprocess, sys, tempfile
from PIL import Image, ImageDraw, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
vdir = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'docs', 'viewer'))
out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(vdir, 'rp2_preview.png')
data = json.load(open(os.path.join(vdir, 'rp2_data.json')))
items = [(m['id'], m['title'], '') for m in data['models']]
for m in data['morphs']:
    for fr in (0, len(m['frames']) // 2, len(m['frames']) - 1):
        items.append((m['id'], m['title'].split(':')[0] + f' morph, frame {fr + 1}/{len(m["frames"])}', f'&frame={fr}'))
tmp = tempfile.mkdtemp()
S = 420
tiles = []
for k, (mid, title, extra) in enumerate(items):
    png = os.path.join(tmp, f'{k:02d}.png')
    url = f'file://{vdir}/rp2.html#shot={mid}{extra}'
    subprocess.run(['google-chrome', '--headless=new', '--no-sandbox', '--use-gl=angle', '--use-angle=swiftshader',
                    '--enable-unsafe-swiftshader', f'--window-size={S},{S}', '--virtual-time-budget=4000',
                    f'--screenshot={png}', url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=120)
    tiles.append((Image.open(png).convert('RGB'), title))
cols = 5
rows = (len(tiles) + cols - 1) // cols
H = S + 44
sheet = Image.new('RGB', (cols * S, rows * H + 50), (15, 23, 42))
d = ImageDraw.Draw(sheet)
try:
    font = ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf', 15)
    big = ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf', 20)
except OSError:
    font = big = ImageFont.load_default()
d.text((12, 12), 'RP2 packings by equilateral triangles: each RP2 triangle with its antipode (lighter); gold = shared RP2 vertex',
       fill=(241, 245, 249), font=big)
for k, (im, title) in enumerate(tiles):
    x, y = (k % cols) * S, 50 + (k // cols) * H
    sheet.paste(im, (x, y))
    words, line, lines = title.split(), '', []
    for w in words:
        if d.textlength(line + ' ' + w, font=font) > S - 16:
            lines.append(line); line = w
        else:
            line = (line + ' ' + w).strip()
    lines.append(line)
    for n, ln in enumerate(lines[:2]):
        d.text((x + 8, y + S + 4 + 18 * n), ln, fill=(203, 213, 225), font=font)
sheet.save(out)
print(out, sheet.size, len(tiles), 'tiles')
