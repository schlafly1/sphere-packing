# Gauge normalization for 4 squares (realfp foursq gauge): returns all gauge coordinate vectors of a configuration.
import os as _os
HERE = _os.path.dirname(_os.path.abspath(__file__)); TOP = _os.path.dirname(HERE); REPO = _os.path.dirname(TOP)
import numpy as np, itertools
def Rz(a): c, s = np.cos(a), np.sin(a); return np.array([[c,-s,0],[s,c,0],[0,0,1.]])
def Ry(a): c, s = np.cos(a), np.sin(a); return np.array([[c,0,s],[0,1.,0],[-s,0,c]])
Q = np.pi/2
def frame_of(Vq):
    c = Vq.sum(0); c /= np.linalg.norm(c); t = Vq[0] - (Vq[0] @ c)*c; e1 = t/np.linalg.norm(t)
    return np.stack([e1, np.cross(c, e1), c], 1)
def spin_mod(p): return p % Q
def coords(sqs, tol=1e-9):
    """sqs: list of 4 vertex arrays (4x3). Returns list of 9-vectors in the gauge domain."""
    out = []
    C = [s.sum(0)/np.linalg.norm(s.sum(0)) for s in sqs]
    D = np.array([[np.arccos(np.clip(C[i] @ C[j], -1, 1)) for j in range(4)] for i in range(4)])
    dmin = min(D[i, j] for i in range(4) for j in range(4) if i != j)
    for refl in (0, 1):
        S = np.diag([1, -1 if refl else 1, 1.])
        for perm in itertools.permutations(range(4)):
            i0, i1, i2, i3 = perm
            if D[i0, i1] > dmin + tol: continue
            sq = [(S @ sqs[k].T).T for k in perm]
            c0 = sq[0].sum(0); c0 /= np.linalg.norm(c0); c1 = sq[1].sum(0); c1 /= np.linalg.norm(c1)
            # rotation M taking c0 -> e_z, c1 -> (sin t1, 0, cos t1)
            ez = c0; ex = c1 - (c1 @ ez)*ez; ex /= np.linalg.norm(ex); ey = np.cross(ez, ex)
            M = np.stack([ex, ey, ez], 0)
            F = [M @ frame_of(s) for s in sq]
            # (det check: frames from vertex sets are rotations; M is a rotation)
            p0 = spin_mod(np.arctan2(F[0][1, 0], F[0][0, 0]))
            t1 = np.arccos(np.clip(F[1][2, 2], -1, 1)); A1 = Ry(t1).T @ F[1]; p1 = spin_mod(np.arctan2(A1[1, 0], A1[0, 0]))
            x = [t1, p0, p1]
            for k in (2, 3):
                c = F[k][:, 2]; t = np.arccos(np.clip(c[2], -1, 1)); f = np.arctan2(c[1], c[0]) % (2*np.pi)
                A = (Rz(f) @ Ry(t)).T @ F[k]; p = spin_mod(np.arctan2(A[1, 0], A[0, 0])); x += [t, f, p]
            if x[4] > np.pi + tol: continue           # mirror gauge: phi2 in [0, pi]
            out.append(np.array(x))
    # dedupe
    U = []
    for x in out:
        if not any(np.abs(x - u).max() < 1e-9 for u in U): U.append(x)
    return U
def squares_from_coords(x, R):
    F = [Rz(x[1]), Ry(x[0]) @ Rz(x[2]), Rz(x[4]) @ Ry(x[3]) @ Rz(x[5]), Rz(x[7]) @ Ry(x[6]) @ Rz(x[8])]
    k = np.arange(4)*np.pi/2; loc = np.stack([np.sin(R)*np.cos(k), np.sin(R)*np.sin(k), np.cos(R)*np.ones(4)], 1)
    return [loc @ f.T for f in F]
if __name__ == '__main__':
    from cand import V, RS
    U = coords(V); print('candidate gauge images:', len(U))
    for u in U:
        S = squares_from_coords(u, RS); print(np.round(u, 6), 'reconstruct err', max(min(np.abs(S[q][:, None] - W[None]).sum(2).min(1).max() for W in [ (np.diag([1,1,1.]) @ V[k].T).T for k in range(4)]) for q in range(4)))
    np.savetxt(_os.path.join(TOP, 'cand_images.txt'), np.array(U), fmt='%.17g')
