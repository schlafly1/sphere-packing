#!/usr/bin/env python3
"""Assemble the per-unit n5check results into the full tree and check its shape.

usage: assemble.py UNITS_JSON_DIR OUT_DIR [OUT_DIR ...]
  UNITS_JSON_DIR: the rfar unit metadata (work_top/out/*.json, defines the 36,415 units)
  OUT_DIR:        n5check outputs (<unit>.json, one JSON line each), from all hosts
Checks: every unit has an accepted result (ok=true, no fails); the roots r0 (std frame) and r1 (south) have the
rfar root halves as boxes (split at t4); every delegation record P id matches the child's header box exactly
(same doubles, hence the same fixed-point box under `conv`); every non-root unit is delegated exactly once and
everything is reachable from the roots (a tree).
"""
import sys, os, json, glob
CPP_LO = ['0x1.6d6d4823d9f25p+0', '0x0p+0', '0x1.6d6d4823d9f25p+0', '0x0p+0', '0x1.6d6d4823d9f25p+0', '0x0p+0', '0x1.6d6d4823d9f25p+0', '0x0p+0']
CPP_HI = ['0x1.921fb54442d20p+0', '0x1.0c152382d736ap+0', '0x1.36c4633b4c553p+1', '0x1.921fb54442d20p+2', '0x1.36c4633b4c553p+1', '0x1.921fb54442d20p+2', '0x1.921fb54442d20p+1', '0x1.921fb54442d20p+2']
T4SPLIT = '0x1.0c152382d7365p+1'
F = float.fromhex
def vals(strs): return [F(s) for s in strs]

def main():
    meta = sys.argv[1]; outs = sys.argv[2:]
    want = {os.path.basename(f)[:-5] for f in glob.glob(os.path.join(meta, '*.json'))}
    res = {}; bad = []; dup = 0
    for d in outs:
        for f in glob.glob(os.path.join(d, '*.json')):
            try: j = json.loads(open(f).readline())
            except Exception: bad.append((os.path.basename(f), 'unreadable')); continue
            u = j.get('uid')
            if u in res:
                dup += 1
                if res[u].get('ok') and not j.get('ok'): continue
            res[u] = j
    missing = sorted(want - set(res)); extra = sorted(set(res) - want)
    notok = sorted(u for u in want & set(res) if not (res[u].get('ok') is True and not res[u].get('fails')))
    errs = []
    # roots
    r0 = vals(CPP_LO + CPP_HI); r0[8 + 6] = F(T4SPLIT)
    r1 = vals(CPP_LO + CPP_HI); r1[6] = F(T4SPLIT)
    for u, exp, s in (('r0', r0, False), ('r1', r1, True)):
        if u not in res: errs.append(f'root {u} missing'); continue
        if vals(res[u]['box'].split()) != exp: errs.append(f'root {u} box mismatch')
        if res[u]['south'] != s: errs.append(f'root {u} frame mismatch')
    # delegations
    parent = {}
    for u, j in res.items():
        for rec in j.get('deleg', []):
            t = rec.split(); cid, cbox = t[0], t[1:]
            if cid in parent: errs.append(f'{cid} delegated twice ({parent[cid]}, {u})'); continue
            parent[cid] = u
            if cid not in res: errs.append(f'{cid} (from {u}) has no result'); continue
            if vals(res[cid]['box'].split()) != vals(cbox): errs.append(f'{cid} box != P box in {u}')
    for u in res:
        if u not in ('r0', 'r1') and u not in parent: errs.append(f'{u} not delegated by any unit')
    # reachability
    kids = {}
    for c, p in parent.items(): kids.setdefault(p, []).append(c)
    seen = set(); st = [u for u in ('r0', 'r1') if u in res]
    while st:
        u = st.pop()
        if u in seen: errs.append(f'cycle at {u}'); continue
        seen.add(u); st += kids.get(u, [])
    unreached = sorted(set(res) - seen)
    nodes = sum(j.get('nodes', 0) for j in res.values()); pieces = sum(j.get('pieces', 0) for j in res.values())
    rep = {'units_expected': len(want), 'results': len(res), 'duplicates': dup, 'missing': len(missing),
           'not_ok': len(notok), 'extra': len(extra), 'unreached': len(unreached), 'shape_errors': len(errs),
           'nodes': nodes, 'pieces': pieces, 'fix_leaves': sum(j.get('fix_leaves', 0) for j in res.values()),
           'pushdowns': sum(j.get('pushdowns', 0) for j in res.values()), 'cpu_sec': round(sum(j.get('sec', 0) for j in res.values())),
           'examples': {'missing': missing[:5], 'not_ok': notok[:5], 'errors': errs[:10], 'unreached': unreached[:5]}}
    print(json.dumps(rep, indent=1))
    return 0 if not (missing or notok or errs or unreached) else 1

if __name__ == '__main__': sys.exit(main())
