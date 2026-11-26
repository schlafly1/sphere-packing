# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Growth certificate data (exact mirror of Kz.gchk).
import pickle, sys, time
import numpy as np
import kz
from kzbranch import branch_ids, bname, S, D
JJ = pickle.load(open('kzjets.pkl', 'rb'))
ZI = (0, 0)
def dvD(a): return (a[0] // D, -((-a[1]) // D))
def scI(c, x): return (c*x[0], c*x[1]) if c >= 0 else (c*x[1], c*x[0])
def mabs(a): return max(abs(a[0]), abs(a[1]))
def G55():
    G = [None]*55
    for k in range(63):
        for t, g in enumerate(kz.locmap(kz.CONS[k])):
            if g is not None: G[g] = JJ['regbox'][k][t]
    return G
RG = G55()

def make(bits, eta, rz=10**10, frac=0.5, verbose=True):
    kb = pickle.load(open(f'kzb_{bname(bits)}.pkl', 'rb'))
    ks = kb['ks']; Mmu = kb['Mmu']; n_ = len(ks)
    gls = [[(g if g is not None else 1000) for g in kz.locmap(kz.CONS[k])] for k in ks]
    JL = [JJ['reg'][k] for k in ks]
    def regB(n, t): return RG[gls[n][t]] if gls[n][t] < 55 else ZI
    ell = []; sg = []
    for n in range(n_):
        e = ZI
        for t in range(7):
            e = kz.iadd(e, kz.imul(JL[n][1][t], kz.isub(regB(n, t), regB(n, t))))
        ell.append(e)
        sg.append(kz.iadd((Mmu[n]-rz, Mmu[n]+rz), scI(eta[n], dvD(e))))
    Q = [[ZI]*55 for _ in range(55)]   # Q[c][d]
    for n in range(n_):
        J = JL[n]
        for t in range(7):
            if gls[n][t] >= 55: continue
            for t2 in range(7):
                d = gls[n][t2]
                if d >= 55: continue
                w = kz.iadd(scI(eta[n], kz.imul(dvD(J[1][t]), dvD(J[1][t2]))), kz.imul(sg[n], dvD(J[2][t2][t])))
                c = gls[n][t]
                Q[c][d] = kz.iadd(Q[c][d], w)
    Qm = np.array([[(Q[c][d][0]+Q[c][d][1])/2/S for d in range(55)] for c in range(55)])
    Qs = (Qm + Qm.T)/2
    ev = np.linalg.eigvalsh(Qs)
    mu = ev[0]*frac
    A = Qs - mu*np.eye(55)
    # LDL^T via Cholesky
    Lc = np.linalg.cholesky(A)
    dd = np.diag(Lc)**2; Lu = Lc / np.diag(Lc)
    SL = 10**20
    Lr = [[int(round(Lu[c, k]*SL)) for k in range(c+1)] for c in range(55)]
    dz = [max(0, int(round(dd[k]*SL))) for k in range(55)]
    muz = int(mu*S)
    def dot3(a, b, c): return sum(x*y*z for x, y, z in zip(a, b, c))
    E = [[None]*55 for _ in range(55)]
    for c in range(55):
        for d in range(55):
            v = dot3(Lr[c], dz, Lr[d]) + (muz if c == d else 0)
            E[c][d] = mabs((Q[c][d][0]-v, Q[c][d][1]-v))
    row = [sum(E[c][d] for d in range(55)) for c in range(55)]
    col = [sum(E[d][c] for d in range(55)) for c in range(55)]
    need = max(row[c]+col[c] for c in range(55))
    mupz = muz - (need+1)//2 - 1
    sgmin = min(s[0] for s in sg)
    ok = mupz > 0 and sgmin >= 0
    if verbose:
        print(bits, 'eig min/max', ev[0], ev[-1], 'mu', mu, "mu'", mupz/S, 'need/2S', need/2/S, 'sigma min', sgmin/S, 'ok', ok, flush=True)
    return dict(eta=eta, Lr=Lr, dz=dz, muz=muz, mupz=mupz, ok=ok)

if __name__ == '__main__':
    bits = tuple(int(c) for c in sys.argv[1])
    for e in [1, 10, 100, 1000]:
        make(bits, [e]*54)
