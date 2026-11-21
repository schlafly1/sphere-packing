# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, json, sys
from fractions import Fraction as F
sys.path.insert(0,'.')
from model import U, faces, K, phi
from n19geom import cones_disjoint
d=json.load(open('family_exact.json'))
W=np.array([[float(F(x)) for x in w] for w in d['W']]); g=float(F(d['g']))
G=[np.array([[float(F(a))+float(F(b))*phi for a,b in row] for row in M]) for M in d['G']]
p0=U[faces[0][0]]; a=np.cross(np.ones(3),p0)
Sig=np.array([[0,0,1],[1,0,0],[0,1,0.]])
def cay(r):
    q=r@r; Kx=np.array([[0,-r[2],r[1]],[r[2],0,-r[0]],[-r[1],r[0],0]]); return np.eye(3)+(2*Kx+2*Kx@Kx)/(1+q)
def tris(t):
    p=cay(t*g*a)@p0; return np.array([np.stack([cay(t*W[i])@G[i]@np.linalg.matrix_power(Sig,k)@p for k in range(3)],1)/np.sqrt(K) for i in range(19)])
for t in (1/300,1/100,1/30):
    T=tris(t); c=T[0][:,0]@T[0][:,1]
    m=cones_disjoint(T); print('t=%.4g theta=%.7f deg  SAT min margin %.3e (independent float check)'%(t,np.degrees(np.arccos(c/(1+c))),m.min()))
print('\nper-triangle motion (rad per unit t): spin about own center / tilt (center drift)')
for i in range(19):
    c=U[list(faces[i])].sum(0); c/=np.linalg.norm(c); om=2*W[i]
    print(i, 'spin %+.3f  drift %.3f  drift dir (toward hole = -) %+.3f'%(om@c, np.linalg.norm(np.cross(om,c)), (np.cross(om,c)@(-np.ones(3)/3**.5))/max(1e-12,np.linalg.norm(np.cross(om,c)))))
print('growth: d theta/dt at 0 (deg):', end=' ')
h=1e-7; f=lambda t:(lambda T:np.degrees(np.arccos((T[0][:,0]@T[0][:,1])/(1+T[0][:,0]@T[0][:,1]))))(tris(t)); print((f(h)-f(0))/h)
