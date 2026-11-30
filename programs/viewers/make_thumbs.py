# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Thumbnails for docs/viewer/viewers.html (docs/viewer/thumbs/*.jpg).

Screenshots each viewer with headless Chrome (SwiftShader WebGL), crops to 4:3, saves 480x360 JPEG.
rp2.html and n19.html reuse their existing preview PNGs.
Usage: python3 programs/viewers/make_thumbs.py
"""
import os, subprocess, tempfile
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
VDIR = os.path.abspath(os.path.join(HERE, '..', '..', 'docs', 'viewer'))
TDIR = os.path.join(VDIR, 'thumbs')
os.makedirs(TDIR, exist_ok=True)
CANVAS_2D = (130, 245, 790, 740)          # canvas region of the 2D per-N pages at 920x860
GL_PAGE = (120, 150, 880, 720)            # canvas region of pentagons-n3 / rp2-n5 at 1000x900
GRID = (0, 160, 1400, 1100)                 # top of s2-triangles-glb at 1400x1100

SHOTS = [(n, f'{n}.html', '920,860', CANVAS_2D) for n in [
    'index', 'n3-squares', 'n4-squares', 'n3-triangles-class-I', 'n3-triangles-class-II', 'n4-triangles',
    'n5-triangles', 'n5-triangles-local-a', 'n5-triangles-local-b', 'n6-triangles',
    'n8-triangles-octahedron', 'n8-triangles-twist']] + [
    ('s2-triangles-glb', 's2-triangles-glb.html#all', '1400,1100', GRID),
    ('s2-triangles-glb-n3', 's2-triangles-glb.html#n3', '1400,1100', GRID),
    ('s2-triangles-glb-n5', 's2-triangles-glb.html#n5', '1400,1100', GRID),
    ('pentagons-n3', 'pentagons-n3.html#model=0&yaw=-0.6&pitch=0.5', '1000,900', GL_PAGE),
    ('pentagons-n3-mixed', 'pentagons-n3.html#model=1&yaw=-0.6&pitch=0.5', '1000,900', GL_PAGE),
    ('rp2-n5', 'rp2-n5.html#yaw=-0.6&pitch=0.4', '1000,900', GL_PAGE),
    ('n5-hexagons', 'n5-hexagons.html#yaw=-0.6&pitch=0.45', '1000,900', GL_PAGE),
    ('n5-octagons', 'n5-octagons.html#model=0&yaw=-0.6&pitch=0.45', '1000,900', GL_PAGE),
    ('n5-octagons-233', 'n5-octagons.html#model=1&yaw=-0.6&pitch=0.45', '1000,900', GL_PAGE),
    ('n5-14gons', 'n5-14gons.html#model=0&yaw=-0.6&pitch=0.45', '1000,900', GL_PAGE),
    ('n5-14gons-455', 'n5-14gons.html#model=1&yaw=-0.6&pitch=0.45', '1000,900', GL_PAGE),
    ('n7-18gons', 'n7-18gons.html#yaw=-0.55&pitch=0.35', '1000,900', GL_PAGE),
]

def save(img, box, name):
    img = img.crop(box).convert('RGB')
    w, h = img.size
    W, H = max(w, h * 4 // 3), max(h, w * 3 // 4)   # pad (never crop further) to 4:3
    bg = Image.new('RGB', (W, H), (15, 23, 42)); bg.paste(img, ((W - w) // 2, (H - h) // 2))
    bg.resize((480, 360), Image.LANCZOS).save(os.path.join(TDIR, name + '.jpg'), quality=84)

tmp = tempfile.mkdtemp()
for name, url, win, box in SHOTS:
    out = os.path.join(tmp, name + '.png')
    subprocess.run(['google-chrome', '--headless=new', '--no-sandbox', '--use-gl=angle', '--use-angle=swiftshader',
                    '--enable-unsafe-swiftshader', f'--window-size={win}', '--virtual-time-budget=6000',
                    f'--screenshot={out}', 'file://' + os.path.join(VDIR, url)],
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=180, check=True)
    save(Image.open(out), box, name)
    print(name)
im = Image.open(os.path.join(VDIR, 'rp2_preview.png')); w, h = im.size
save(im, (0, 0, w, h), 'rp2')
im = Image.open(os.path.join(VDIR, 'n19_preview.png')); w, h = im.size
save(im, (0, 0, w, h), 'n19')
print('rp2 n19')
