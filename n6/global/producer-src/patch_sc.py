import os

p=(os.environ['N6PROTO'] + '/producer/src/selfcheck.py')
s=open(p).read()
def rep(old,new):
    global s
    assert s.count(old)==1,(old[:60],s.count(old)); s=s.replace(old,new)
rep("L = np.frombuffer(bytes.fromhex(b''.join(lines[k:k + n0]).decode()), dtype='>f8')","assert all(x.startswith(b'L ') for x in lines[k:k + n0]) and lines[k + n0:] == [b''], 'rows must start with \"L \"'\n    L = np.frombuffer(bytes.fromhex(b''.join(x[2:] for x in lines[k:k + n0]).decode()), dtype='>f8')")
rep("TABL = None\n","TABL = None; ZLO_V = None; AUTO_OK = False\n")
rep("        if c == (0, 1): raise ValueError('centred leaf')",
"""        if c == (0, 1):
            if not AUTO_OK: raise ValueError('centred leaf')
            out.append(('auto', None, None, b)); continue     # proposal: 001 = first plain-then-tab atom that passes""")
rep("            if s == 3: i_ = rd(wOf(TABL.shape[0])); j_ = rd(wOf(TABL.shape[1])); p = float(TABL[i_, j_])",
    "            if s == 3: t_ = rd(wOf(len(P.tables))); assert t_ == 0; i_ = rd(wOf(TABL.shape[0])); j_ = rd(wOf(TABL.shape[1])); p = float(TABL[i_, j_])")
# c == (0,1) is bits 0,1? grammar: 0 0 1 = centred: c=(0,1) after the leading 0 -> check
rep("""    sub_ = L[np.ix_(list(ii), list(jj))]
    return bool(W.hi <= mp.mpf(float(sub_.min())))""","""    sub_ = L[np.ix_(list(ii), list(jj))]
    # draft 2 (E3), literally: every cell in range has W.hi <= zlo, or (zlo < L and W.hi <= L)
    if W.hi <= mp.mpf(ZLO_V): return True
    m = float(sub_.min())
    return bool(ZLO_V < m and W.hi <= mp.mpf(m))""")
rep("""    if kind == 'tab': return check_tab(P, L, idx, env)""","""    if kind == 'tab': return check_tab(P, L, idx, env)
    if kind == 'auto':
        return any(goal(a, eval_tape(a['tp'], env)[a['out']]) for a in P.atoms) or any(check_tab(P, L, t, env) for t in range(len(P.tabs)))""")
rep("    global TABL\n","    global TABL, ZLO_V, AUTO_OK\n")
rep("TABL = L\n","TABL = L; ZLO_V = b2f(hdr['zlo'][0][0]); AUTO_OK = A.auto\n")
rep("ap.add_argument('--seed', type=int, default=1);","ap.add_argument('--seed', type=int, default=1); ap.add_argument('--auto', action='store_true'); ap.add_argument('--depths', default=None);")
rep("            leaves = decode(hexs, box, int(f['depth']), P, A.enc)","            leaves = decode(hexs, box, int(f['depth']), P, A.enc)")
open(p,'w').write(s); print('ok')
