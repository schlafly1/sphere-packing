#!/usr/bin/env python3
"""negtest.py - negative tests for verify_tree2.py: corrupted contracted boxes / kinds / start box must be rejected."""
import sys, os, json, pickle, shutil, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import verify_tree2 as V
CERT = V.CERT; NEG = os.path.join(V.OUT, 'neg'); os.makedirs(NEG, exist_ok=True)
top = pickle.load(open(f'{CERT}/top.pkl', 'rb'))
z = np.zeros(15)
T0 = [t for t, (l, h) in enumerate(top['boxes']) if (l <= z).all() and (z <= h).all()]
print('tasks containing x=0:', T0, flush=True)
res = []
def load(t):
    Z = dict(np.load(f'{CERT}/t{t:05d}.npz')); info = pickle.load(open(f'{CERT}/t{t:05d}_info.pkl', 'rb')); return Z, info
def save(d, t, Z, info):
    os.makedirs(d, exist_ok=True)
    np.savez_compressed(f'{d}/t{t:05d}.npz', **Z); pickle.dump(info, open(f'{d}/t{t:05d}_info.pkl', 'wb'))
    shutil.copy(f'{CERT}/top.pkl', f'{d}/top.pkl')
def run(name, d, t, expect_reject=True, node=0):
    t0 = time.time(); r = V.run_task(t, cert=d, write=False, a0=0)
    if node >= V.CHUNK:
        r2 = V.run_task(t, cert=d, write=False, a0=(node // V.CHUNK) * V.CHUNK)
        r = dict(r, ok=r['ok'] and r2['ok'], fails=r['fails'] + r2['fails'])
    ok = (not r['ok']) == expect_reject
    res.append(dict(test=name, task=t, rejected=not r['ok'], fails=r['fails'][:3], as_expected=ok, seconds=round(time.time() - t0, 1)))
    print(res[-1], flush=True)
t = T0[0]
Z, info = load(t)
kinds = [V.KINDS[k] for k in Z['kind']]
cont0 = [k for k in range(len(kinds)) if (Z['lo'][k] <= z).all() and (z <= Z['hi'][k]).all()]
ps0 = [k for k in cont0 if kinds[k] == 'psatz']; sp0 = [k for k in cont0 if kinds[k] == 'split']
print('nodes containing 0:', len(cont0), 'psatz:', ps0[:5], 'split:', len(sp0), flush=True)
k0 = ps0[0]
# N1: psatz leaf containing x=0: move its contracted box off x=0 in c_1 (still inside H). Removed slab contains the antiprism.
Z1 = {a: b.copy() for a, b in Z.items()}
q = 2; Z1['clo'][k0][q] = 0.25 * Z1['chi'][k0][q] if Z1['chi'][k0][q] > 0 else Z1['clo'][k0][q]
if not (Z1['clo'][k0][q] > 0): Z1['chi'][k0][q] = 0.25 * Z1['clo'][k0][q]
save(f'{NEG}/n1', t, Z1, info); run('N1 psatz leaf at x=0: contracted box shifted off x=0 (removed slab contains the antiprism)', f'{NEG}/n1', t, node=k0)
# N2: same psatz leaf relabeled lp (claims infeasible) with a copied lp proof
lpk = [k for k in range(len(kinds)) if kinds[k] == 'lp']
Z2 = {a: b.copy() for a, b in Z.items()}; info2 = list(info)
Z2['kind'][k0] = V.KINDS.index('lp'); info2[k0] = info[lpk[0]] if lpk else ('lp', [], [])
save(f'{NEG}/n2', t, Z2, info2); run('N2 psatz leaf at x=0 relabeled as an lp leaf', f'{NEG}/n2', t, node=k0)
# N3: an lp leaf relabeled psatz although it is outside H
far = [k for k in lpk if not V.in_H(Z['clo'][k], Z['chi'][k])]
Z3 = {a: b.copy() for a, b in Z.items()}; info3 = list(info)
if far:
    Z3['kind'][far[0]] = V.KINDS.index('psatz'); info3[far[0]] = None
    save(f'{NEG}/n3', t, Z3, info3); run('N3 lp leaf outside H relabeled psatz', f'{NEG}/n3', t, node=far[0])
# N4: split ancestor containing x=0: contracted box moved off x=0 (direct per-node check; structure also breaks)
st = {}
ks = sp0[len(sp0) // 2]
clo = Z['clo'][ks].copy(); chi = Z['chi'][ks].copy(); q = int(np.argmax(chi - clo)); clo[q] = 0.5 * chi[q] if chi[q] > 0 else clo[q]
ok, note = V.verify_node(Z['lo'][ks], Z['hi'][ks], clo, chi, 'split', info[ks], st)
res.append(dict(test='N4 split node containing x=0 with contracted box moved off x=0 (verify_node)', node=int(ks), rejected=not ok, note=note, as_expected=not ok)); print(res[-1], flush=True)
# N5: whole task: same corruption applied to the split node (children left as recorded)
Z5 = {a: b.copy() for a, b in Z.items()}; Z5['clo'][ks] = clo
save(f'{NEG}/n5', t, Z5, info); run('N5 task with the N4 corruption', f'{NEG}/n5', t, node=int(ks))
# N6: a split node away from x=0: contracted box shrunk by 30% of its widest side; own FBBT must not cover it
far_sp = [k for k in range(len(kinds)) if kinds[k] == 'split' and k not in sp0]
st = {}
ks2 = far_sp[len(far_sp) // 3] if far_sp else None
if ks2 is not None:
    clo = Z['clo'][ks2].copy(); chi = Z['chi'][ks2].copy(); q = int(np.argmax(chi - clo)); clo[q] = clo[q] + 0.3 * (chi[q] - clo[q])
    ok, note = V.verify_node(Z['lo'][ks2], Z['hi'][ks2], clo, chi, 'split', info[ks2], st, allow_fallback=False)
    res.append(dict(test='N6 split node away from x=0, contracted box shrunk 30% (no fallback): own FBBT must not justify it', node=int(ks2), rejected=not ok, note=note, as_expected=not ok)); print(res[-1], flush=True)
    st = {}
    ok2, note2 = V.verify_node(Z['lo'][ks2], Z['hi'][ks2], clo, chi, 'split', info[ks2], st, allow_fallback=True)
    res.append(dict(test='N6b same, with fresh-bisection fallback (informative: the slab may be truly infeasible)', node=int(ks2), rejected=not ok2, note=note2, stats={k: v for k, v in st.items() if k.startswith('sliver') or k == 'fresh_boxes'}, as_expected=None)); print(res[-1], flush=True)
# N7: start box c-range shrunk inside the stage-1 hull (task partition no longer covers the collar)
d7 = f'{NEG}/n7'; os.makedirs(d7, exist_ok=True)
tp = pickle.load(open(f'{CERT}/top.pkl', 'rb')); lo, hi = tp['start']; lo = lo.copy(); lo[14] = lo[14] * 0.9; tp['start'] = (lo, hi)
pickle.dump(tp, open(f'{d7}/top.pkl', 'wb')); shutil.copy(f'{CERT}/stage1.npz', f'{d7}/stage1.npz')
V.CERT = d7; r7 = V.stage1_main(2); V.CERT = CERT
res.append(dict(test='N7 start box c5 range shrunk by 10% (inside the stage-1 hull)', rejected=not r7['ok'], hull_inside=r7['hull_inside_start_box'], top_replay=r7['top_replay_matches'], as_expected=not r7['ok'])); print(res[-1], flush=True)
# N8: start box a,b bound reduced to float(radians(2.5)) (1 ulp below the true 2.5 deg)
d8 = f'{NEG}/n8'; os.makedirs(d8, exist_ok=True)
tp = pickle.load(open(f'{CERT}/top.pkl', 'rb')); lo, hi = tp['start']; lo = lo.copy(); hi = hi.copy()
import math
for k in range(1, 6):
    for u in range(2): lo[3*k-3+u] = -math.radians(2.5); hi[3*k-3+u] = math.radians(2.5)
tp['start'] = (lo, hi); pickle.dump(tp, open(f'{d8}/top.pkl', 'wb')); shutil.copy(f'{CERT}/stage1.npz', f'{d8}/stage1.npz')
V.CERT = d8; r8 = V.stage1_main(2); V.CERT = CERT
res.append(dict(test='N8 start box |a|,|b| bound = float(radians(2.5)), 1 ulp below 2.5 deg', rejected=not r8['ok'], ab_ge=r8['start_ab_ge_2.5deg'], as_expected=not r8['ok'])); print(res[-1], flush=True)
json.dump(res, open(os.path.join(V.OUT, 'negtest.json'), 'w'), indent=1, default=str)
print('NEG DONE', all(x['as_expected'] in (True, None) for x in res), flush=True)
