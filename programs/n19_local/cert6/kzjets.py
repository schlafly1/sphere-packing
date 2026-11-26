# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Exact region jets and point jets for all 63 constraints (mirror of Lean `jet`).
import pickle, json, sys, time
import mpmath as mp
import kz
mp.mp.dps = 135
S = kz.S
U1Z = 282855496711863651359103; USZ = 282855496711863651363865   # uLow, uStar at 1e24
pt = pickle.load(open('kzpt.pkl', 'rb'))
z = pt['z']
M = [int(mp.nint(z[g]*S)) for g in range(55)]
def regbox(c):
    B = [(U1Z*10**36, USZ*10**36)]
    for i in (c[0], c[2]):
        for mm in range(3):
            if i == 0: B.append((0, 0))
            else:
                ce = kz.WHAT[i][mm] * 10**15
                rad = 12 * 10**50
                B.append((ce - rad, ce + rad))
    return B
def ptbox(c):
    return [((M[g], M[g]) if g is not None else (0, 0)) for g in kz.locmap(c)]
t0 = time.time()
reg = []; pnt = []
for n, c in enumerate(kz.CONS):
    e = kz.consEx(*c)
    reg.append(kz.jet(7, regbox(c), e)); pnt.append(kz.jet(7, ptbox(c), e))
print('jets done', time.time()-t0, flush=True)
pickle.dump({'M': M, 'reg': reg, 'pnt': pnt, 'regbox': [regbox(c) for c in kz.CONS]}, open('kzjets.pkl', 'wb'))
w = [(a[1]-a[0]) for a in reg[0][1]]
print('reg s widths cons0', [float(x)/S for x in w])
print('reg s cons0', [float(a[0])/S for a in reg[0][1]])
print('reg v cons0', float(reg[0][0][0])/S, float(reg[0][0][1])/S, ' pnt v', float(pnt[0][0][0])/S, float(pnt[0][0][1])/S)
