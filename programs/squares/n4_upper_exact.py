# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact check that the N=4 candidate is a packing at R* = arctan(sqrt(1+sqrt5)) (so R_opt >= R*).
Arithmetic in K = Q(sqrt2, sqrt tau) (n4_exact.K); a nonzero element's sign is read from a 200-bit interval enclosure
(rigorous once the element is exactly nonzero).  Checks, per square: 4 vertices on the unit sphere, all at angular
distance R* from the centre (cos = cos R* = tau*sqrt(tau)), equal consecutive sides, equal diagonals (so a regular
spherical square); per pair: a great circle n.x = 0 with n.v <= 0 at all vertices of i and >= 0 at all vertices of j.
Since R* < pi/2 each square is the spherical convex hull of its vertices, so it lies in the closed hemisphere, and the
interiors of the 4 squares are pairwise disjoint.  usage: python n4_upper_exact.py"""
import sys
from mpmath import iv
import n4_exact as E
iv.prec = 200
def sgn(x):
    if x.is_zero(): return 0
    I = x.iv(); assert I.a > 0 or I.b < 0, 'sign undecided'; return 1 if I.a > 0 else -1
V = E.candidate(); C = E.centres(V); ok = True
for q in range(4):
    v = V[q]; c = C[q]
    ok &= all((E.dot(x, x) - 1).is_zero() for x in v) and (E.dot(c, c) - 1).is_zero()
    ok &= all((E.dot(c, x) - E.COSR).is_zero() for x in v)
    s = [E.dot(v[k], v[(k+1) % 4]) for k in range(4)]; ok &= all((t - s[0]).is_zero() for t in s)
    ok &= (E.dot(v[0], v[2]) - E.dot(v[1], v[3])).is_zero()
print('squares regular, circumradius R* exactly:', ok)
cs = E.contacts(V); sep = True
for (i, j), (n, act) in zip(E.P, cs):
    a = [sgn(E.dot(n, x)) for x in V[i]]; b = [sgn(E.dot(n, x)) for x in V[j]]
    good = max(a) <= 0 and min(b) >= 0; sep &= good
    print(f'pair {i}{j}: signs i {a} j {b} -> {"separated" if good else "FAIL"} ({len(act)} active vertices)')
ok &= sep; print('cosR*^2 = sqrt5-2 check:', float(E.COSR*E.COSR))
print('PACKING AT R* VERIFIED (exact)' if ok else 'FAILED'); sys.exit(0 if ok else 1)
