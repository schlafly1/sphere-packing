# Exact D2 candidate for N=4 (float), from programs/squares/n4_exact.py docstring.
import numpy as np
tau = (np.sqrt(5)-1)/2; s2 = np.sqrt(2)
a = tau/s2; b = np.sqrt(tau); c = s2*(2-tau)/2; d = s2*(2-3*tau)/2; e = (2-3*tau)/np.sqrt(tau)
V0 = np.array([[a,b,-a],[-d,-e,-c],[-c,-e,-d],[-a,b,a]])
Ds = [np.eye(3), np.diag([1.,-1,-1]), np.diag([-1.,1,-1]), np.diag([-1.,-1,1])]
V = [V0 @ D.T for D in Ds]           # V[q][k]: vertex k of square q (unit vectors), cyclic order
RS = np.arctan(np.sqrt(1+np.sqrt(5)))
def normals(Vq):
    # inward edge normals n_k = v_k x v_{k+1}, oriented so that the centre is inside
    c = Vq.sum(0); out = []
    for k in range(4):
        n = np.cross(Vq[k], Vq[(k+1)%4]); n = n/np.linalg.norm(n)
        if n @ c < 0: n = -n
        out.append(n)
    return np.array(out)
if __name__ == '__main__':
    for q in range(4):
        cq = V[q].sum(0); cq /= np.linalg.norm(cq)
        print(q, 'R from vertices', [float(np.arccos(V[q][k] @ cq)) for k in range(4)], 'RS', RS)
    N = [normals(V[q]) for q in range(4)]
    for i in range(4):
        for j in range(4):
            if i == j: continue
            for p in range(4):
                m = N[j] @ V[i][p]
                if (np.abs(m) < 1e-9).any(): print('vertex', i, p, 'in', j, 'margins', np.round(m, 6))
