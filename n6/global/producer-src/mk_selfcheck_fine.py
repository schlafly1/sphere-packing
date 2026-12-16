import os
s = open((os.environ['N6PROTO'] + '/producer/src/selfcheck.py')).read()
def rep(a, b):
    global s
    assert s.count(a) == 1, a; s = s.replace(a, b)
rep('"""Independent self-check of n6prod trees (no code shared with n6prod).', '"""Independent self-check of n6prod / n6prod_fine trees (no code shared with n6prod). selfcheck.py + the proposed fine leaf:\n   01110 + t-escape (wOf(NT) ones) + t: tab atom t on the refined table (--fine FILE.f64 N, dense N x N, real cells [k p/N, (k+1) p/N]).\n   --all-fine checks every fine leaf (other leaves sampled, --max-leaves-per-root); --cells-out writes the refined cells the fine leaves used.')
rep("            t = rd(wOf(m)); assert t < m; out.append(('tab', t, None, b)); continue",
    "            t = rd(wOf(m))\n            if t == (1 << wOf(m)) - 1 and t >= m:\n                t = rd(wOf(m)); assert t < m; out.append(('fine', t, None, b)); continue\n            assert t < m; out.append(('tab', t, None, b)); continue")
rep("    sub_ = L[np.ix_(list(ii), list(jj))]", "    sub_ = L[np.ix_(list(ii), list(jj))]\n    if L is FINEL and USED is not None:\n        ia = np.array(list(ii)); ja = np.array(list(jj)); R = FINEL[np.ix_(ia, ja)] > COARSE_UP[np.ix_(ia // SUBF, ja // SUBF)]\n        for a_, b_ in zip(*np.nonzero(R)): USED.add((int(ia[a_]), int(ja[b_])))")
rep("    if kind == 'tab': return check_tab(P, L, idx, env)", "    if kind == 'tab': return check_tab(P, L, idx, env)\n    if kind == 'fine': return check_tab(P, FINEL, idx, env)")
rep("    ap.add_argument('--seed', type=int, default=1);", "    ap.add_argument('--fine', nargs=2, default=None); ap.add_argument('--all-fine', action='store_true'); ap.add_argument('--cells-out', default=None)\n    ap.add_argument('--seed', type=int, default=1);")
rep("    RT = np.fromfile(A.roots", "    global FINEL, COARSE_UP, SUBF, USED\n    if A.fine:\n        n = int(A.fine[1]); FINEL = np.fromfile(A.fine[0], '<f8').reshape(n, n); FINEL = np.maximum(FINEL, ZLO_V); SUBF = n // L.shape[0]; COARSE_UP = np.maximum(L, ZLO_V)\n        USED = set() if A.cells_out else None\n    RT = np.fromfile(A.roots")
rep("            nl = int(f['plain']) + int(f['tab']) + int(f['fam'])\n            assert len(leaves) == nl, (k, len(leaves), nl)\n            sel = leaves if len(leaves) <= A.max_leaves_per_root else rnd.sample(leaves, A.max_leaves_per_root)",
    "            if 'plain' in f:\n                nl = int(f['plain']) + int(f['tab']) + int(f['fam']) + int(f.get('fine', 0))\n                assert len(leaves) == nl, (k, len(leaves), nl)\n                assert sum(1 for x in leaves if x[0] == 'fine') == int(f.get('fine', 0))\n            fl = [x for x in leaves if x[0] == 'fine'] if A.all_fine else []; ot = [x for x in leaves if x[0] != 'fine'] if A.all_fine else leaves\n            sel = fl + (ot if len(ot) <= A.max_leaves_per_root else rnd.sample(ot, A.max_leaves_per_root))")
rep("    tot['secs'] = round(time.time() - t0, 1)", "    tot['secs'] = round(time.time() - t0, 1)\n    if A.fine and A.cells_out: np.array(sorted(USED), dtype='<i4').reshape(-1, 2).tofile(A.cells_out); tot['fine_cells_used'] = len(USED)")
s = s.replace("def main():", "FINEL = None; COARSE_UP = None; SUBF = 4; USED = None\ndef main():", 1)
open((os.environ['N6PROTO'] + '/producer/src/selfcheck_fine.py'), 'w').write(s); print('ok')
