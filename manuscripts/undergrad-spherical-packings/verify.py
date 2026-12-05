import numpy as np
from sphgeom import *
from configs import *
D = np.degrees
def tri_stats(T):
    T = [np.array([unit(v) for v in t]) for t in T]
    cosa = [T[i][j] @ T[i][(j + 1) % 3] for i in range(len(T)) for j in range(3)]
    # vertex angle
    def ang(A, B, C):
        u = unit(B - (B @ A) * A); w = unit(C - (C @ A) * A); return np.arccos(np.clip(u @ w, -1, 1))
    th = [ang(t[j], t[(j + 1) % 3], t[(j + 2) % 3]) for t in T for j in range(3)]
    return min(cosa), max(cosa), D(min(th)), D(max(th))
for name, P in [('classI', classI), ('classII', classII), ('tetra4', tetra4), ('n5', n5), ('n19', n19), ('ico19', ico19)]:
    s = tri_stats(P); ov = overlap_check(P, 400000)
    print(f"{name:8s} cos a in [{s[0]:.10f},{s[1]:.10f}] theta in [{s[2]:.10f},{s[3]:.10f}] maxcount={ov[0]} density~{ov[1]:.4f}")
print('theory density N3', 3*np.pi/(4*np.pi), 'N5', 5*(3*np.arccos(-1/7)-np.pi)/(4*np.pi), 'N19', 19*(3*np.radians(72.0289377397)-np.pi)/(4*np.pi))
print('cos theta n5 target -1/7 ->', D(np.arccos(-1/7)))
# Class II contact length: arccos(7/9)
print('arccos(7/9)=', D(np.arccos(7/9)))
# Tammes bounds for triangles: theta <= 2 arccos(sqrt3/2 cos r_N)
for N, psi in [(3, 120), (4, D(np.arccos(-1/3))), (5, 90), (6, 90), (12, D(np.arccos(1/np.sqrt(5))))]:
    r = np.radians(psi) / 2
    print('N', N, 'psi', psi, 'r', D(r), 'tammes tri bound', D(2 * np.arccos(s3 / 2 * np.cos(r))), 'area bound', 60 + 240 / N)
print('N=8 antiprism', D(np.arccos((2*np.sqrt(2)-1)/7)))
# right triangle relations check for triangle theta=120: cos a = g/(1-g)
g = -0.5; print('cos a at 120:', g / (1 - g), 'cosR^2', (1 + g) / (3 * (1 - g)))
# three d-gon formula
for d in range(3, 9):
    m = d // 2; tR = np.sqrt(1 - 2 * np.cos(2 * np.pi * m / d)) / np.cos(np.pi / d)
    R = np.arctan(tR); r = np.arctan(np.cos(np.pi / d) * tR); th = 2 * np.arccos(np.sin(np.pi / d) * np.cos(r))
    print('d', d, 'R*', D(R), 'r', D(r), 'area/pi', (d * th - (d - 2) * np.pi) / np.pi)
