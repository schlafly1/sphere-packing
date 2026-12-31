#!/usr/bin/env python3
# Plan the b5 certificate in the (gamma I + k d d^T) form (float check of margins).
import pickle, json, itertools, os, numpy as np
# Input directory with frames.pkl and psatz_g0.1.json; override with N6_LOCAL25.
L25 = os.environ.get('N6_LOCAL25', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n6', 'local', 'local25')) + '/'
F = pickle.load(open(L25 + 'frames.pkl', 'rb'))
def fl(s):
    t = s.split('+/-')[0].strip('[] ')
    return float(t) if t else 0.0
J = np.array([[fl(x) for x in r] for r in F['J']]); H = np.array([[[fl(x) for x in r] for r in Hm] for Hm in F['H']])
NM, NV = 18, 15
C = np.zeros((NM, NV, NV, NV))
for m in range(NM):
    for k, v in F['C'][m].items(): C[m][k] = fl(v)
act = F['act']; sin_a = fl(F['sin_a'])
P = json.load(open(L25 + 'psatz_g0.1.json')); lam = np.array([fl(x) for x in P['lam']])
Z = np.load(L25 + 'psatz_mult_g0.1.npz')
K0 = np.round(Z['K0'] * 1e6) / 1e6
d = np.round(Z['d'] * 1e6) / 1e6
nd = d @ d; dh = d / np.sqrt(nd); Pp = np.eye(NV) - np.outer(dh, dh)
w = np.array([2.5000001, 2.5000001, 2.5] * 5) * np.pi / 180
Q = -0.5 * np.einsum('m,mij->ij', lam, H) + K0.T @ J; Qs = 0.5 * (Q + Q.T)
Cj = [None] * NV
for j in range(NV):
    M = np.einsum('m,mab->ab', lam, C[:, :, :, j]) / 6 + np.einsum('m,mab->ab', K0[:, j], H) / 2
    Cj[j] = 0.5 * (M + M.T)
kw = np.abs(K0) @ w
print('min lam - kw', (lam - kw).min())
def parts(T):
    cdd = dh @ T @ dh; v = np.linalg.norm(Pp @ T @ dh)
    PTP = Pp @ T @ Pp; ev = np.linalg.eigvalsh(PTP); nu = np.max(np.abs(ev))
    return abs(cdd), v, nu
objs = []   # (weight, cdd, v, nu)
for j in range(NV): objs.append((w[j],) + parts(Cj[j]))
for m in range(NM):
    for j in act[m]:
        objs.append((kw[m] * w[j] / 6,) + parts(C[m, :, :, j]))
# remainder objects
rem = []
for m in range(NM):
    ell = sum(w[r] for r in act[m]); om = (lam[m] + kw[m]) * sin_a / 24 * ell ** 2
    L1d = sum(abs(dh[r]) for r in act[m])
    bp = 0
    for sg in itertools.product((-1, 1), repeat=len(act[m])):
        s = np.zeros(NV); s[act[m]] = sg; bp = max(bp, np.linalg.norm(Pp @ s))
    rem.append((om, L1d, bp))
qdd = dh @ Qs @ dh; vde = np.linalg.norm(Pp @ Qs @ dh)
ev = np.linalg.eigvalsh(Pp @ Qs @ Pp + np.outer(dh, dh)); muQ = ev.min()
A = qdd - sum(o[0] * o[1] for o in objs) - sum(r[0] * r[1] ** 2 for r in rem)
Bx = sum(o[0] * o[2] for o in objs) + sum(r[0] * r[1] * r[2] for r in rem)
Cc = muQ - sum(o[0] * o[3] for o in objs) - sum(r[0] * r[2] ** 2 for r in rem)
print('qdd', qdd, 'vde', vde, 'muQ', muQ, 'A', A, 'Bcross', Bx, 'C', Cc, 'det', A * Cc - (Bx + vde) ** 2)
rho = np.sqrt(A / Cc)
Gam = 0.0; Kd = 0.0   # subtract Gam*I + Kd*dh dh^T  (normalized dh)
for (om, cdd, v, nu) in objs:
    a = cdd + v * rho; g = nu + v / rho
    Gam += om * g; Kd += om * (a - g)
for (om, L1d, bp) in rem:
    a = L1d ** 2 + L1d * bp * rho; g = bp ** 2 + L1d * bp / rho
    Gam += om * g; Kd += om * (a - g)
M = Qs - Gam * np.eye(NV) - Kd * np.outer(dh, dh)
print('rho', rho, 'Gam', Gam, 'Kd', Kd, 'min eig final', np.linalg.eigvalsh(M).min())

# relaxations
def run(relax_bp, relax_nu):
    def parts2(T):
        cdd = dh @ T @ dh
        v = np.linalg.norm(T @ dh) if relax_nu else np.linalg.norm(Pp @ T @ dh)
        nu = np.linalg.norm(T) if relax_nu else np.max(np.abs(np.linalg.eigvalsh(Pp @ T @ Pp)))
        return abs(cdd), v, nu
    ob = [(w[j],) + parts2(Cj[j]) for j in range(NV)]
    for m in range(NM):
        for j in act[m]: ob.append((kw[m] * w[j] / 6,) + parts2(C[m, :, :, j]))
    rm = [(r[0], r[1], (np.sqrt(len(act[m])) if relax_bp else r[2])) for m, r in enumerate(rem)]
    A = qdd - sum(o[0] * o[1] for o in ob) - sum(r[0] * r[1] ** 2 for r in rm)
    Bx = sum(o[0] * o[2] for o in ob) + sum(r[0] * r[1] * r[2] for r in rm)
    Cc = muQ - sum(o[0] * o[3] for o in ob) - sum(r[0] * r[2] ** 2 for r in rm)
    print('relax', relax_bp, relax_nu, 'A', A, 'B', Bx, 'C', Cc, 'det', A * Cc - (Bx + vde) ** 2)
run(True, False); run(False, True); run(True, True)
