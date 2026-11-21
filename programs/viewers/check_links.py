# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Check that every link in docs/viewer/viewers.html, and in every page it links to, resolves locally.

Checks href/src attributes and quoted "models/..." / "thumbs/..." strings in scripts. External http(s)
links are listed, not fetched. Also checks that #n3/#n5 targets exist as filter tabs.
Usage: python3 programs/viewers/check_links.py [docs/viewer]   (exit code 1 on any broken link)
"""
import os, re, sys
from urllib.parse import unquote

VDIR = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else
                       os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'docs', 'viewer'))
ATTR = re.compile(r'''(?:href|src)\s*=\s*["']([^"']+)["']''')
STR = re.compile(r'''["'`]((?:models|thumbs)/[A-Za-z0-9_.\-]+)["'`]''')
seen, todo, broken, external, n = set(), ['viewers.html'], [], set(), 0
while todo:
    page = todo.pop()
    if page in seen:
        continue
    seen.add(page)
    text = open(os.path.join(VDIR, page), encoding='utf-8').read()
    for m in list(ATTR.finditer(text)) + list(STR.finditer(text)):
        url = m.group(1)
        if url.startswith(('http://', 'https://')):
            external.add(url); continue
        if url.startswith(('#', 'javascript:', 'data:', 'mailto:')) or '${' in url or '+' in url:
            continue
        path, _, frag = url.partition('#')
        target = os.path.normpath(os.path.join(VDIR, os.path.dirname(page), unquote(path)))
        n += 1
        if not os.path.exists(target):
            broken.append(f'{page}: {url}'); continue
        if target.endswith('.html'):
            rel = os.path.relpath(target, VDIR)
            todo.append(rel)
            if frag and rel == 's2-triangles-glb.html' and f'data-filter="{frag}"' not in open(target).read():
                broken.append(f'{page}: {url} (no tab {frag})')
print(f'{len(seen)} pages, {n} local links checked, {len(broken)} broken, {len(external)} external')
for p in sorted(seen): print('  page', p)
for e in sorted(external): print('  external (not fetched)', e)
for b in broken: print('  BROKEN', b)
sys.exit(1 if broken else 0)
