# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Emit lean/SphereTriangles/N19Local.lean from lean_data.json (made by gen_lean_local.py)."""
import json, sys
d=json.load(open('lean_data.json'))
out=sys.argv[1]
def P(p): return '[' + ', '.join('(%d, %d)'%(a,b) for a,b in p) + ']'
def PVs(v): return '(%s, %s, %s)'%(P(v[0]),P(v[1]),P(v[2]))
VL=',\n  '.join(PVs(v) for tri in d['VI'] for v in tri)
keys=sorted((tuple(map(int,k.split(','))) for k in d['NI']))
NL=',\n  '.join(PVs(d['NI']['%d,%d'%k]) for k in keys)
# check pair order matches pairIdx
idx=lambda i,j: i*19-i*(i+1)//2+(j-i-1)
assert [idx(i,j) for i,j in keys]==list(range(171))
def zz(c): return '(%d, %d)'%tuple(c)
ivZ=',\n    '.join('(%s, %s, %s)'%tuple(zz(c) for c in v) for v in d['ivZ'])
def rv(c):
    a,b=c
    if b==0: return str(a)
    if a==0: return 'gp' if b==1 else '-gp'
    raise ValueError
icoV=', '.join('![%s]'%', '.join(rv(c) for c in v) for v in d['ivZ'])
faces=', '.join('![%d, %d, %d]'%tuple(f) for f in d['faces19'])
tmpl=open('N19Local.lean.tmpl').read()
s=(tmpl.replace('@@VL@@',VL).replace('@@NL@@',NL).replace('@@IVZ@@',ivZ).replace('@@ICOV@@',icoV)
   .replace('@@FACES@@',faces).replace('@@PL@@',str(d['PL'])).replace('@@PH@@',str(d['PH']))
   .replace('@@DD@@',str(d['D'])).replace('@@QQ@@',str(d['Q'])).replace('@@M@@',str(d['M'])))
open(out,'w').write(s); print('wrote',out,len(s.splitlines()),'lines')
