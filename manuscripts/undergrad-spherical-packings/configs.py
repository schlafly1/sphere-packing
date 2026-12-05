"""Configurations used in the article, from the sphere-packing repo (see comments)."""
import json, numpy as np
from sphgeom import unit, regular_polygon

s2, s3, s6 = np.sqrt(2), np.sqrt(3), np.sqrt(6)
# N=3 triangles: announcement.tex, Definition "The two maximal packings for N=3".
Pp, Pm = np.array([0, 0, 1.0]), np.array([0, 0, -1.0])
B0 = np.array([s2 / 3, -s6 / 3, -1 / 3]); B1 = np.array([s2 / 3, s6 / 3, -1 / 3]); B2 = np.array([-2 * s2 / 3, 0, -1 / 3])
flip = lambda v: v * np.array([1, 1, -1])
classI = [np.array([Pp, B0, B1]), np.array([Pp, B1, B2]), np.array([Pp, B2, B0])]
classII = [np.array([Pm, flip(B1), flip(B0)]), classI[1], classI[2]]
tetra4 = classI + [np.array([B0, B1, B2])]

# N=5 triangles: programs/n5/n5_exact_verify.py (C3h / K_{2,3}, theta = arccos(-1/7)).
h = 0.5
north = [np.array([s3 / 2 * c, s3 / 2 * s, h]) for c, s in [(s3 / 2, h), (-s3 / 2, h), (0, -1)]]
south = [v * np.array([1, 1, -1]) for v in north]
E0 = [np.array([h, s3 / 2, 0]), np.array([h, -s3 / 4, 0.75]), np.array([h, -s3 / 4, -0.75])]
def Rz(k):
    t = 2 * np.pi * k / 3; return np.array([[np.cos(t), -np.sin(t), 0], [np.sin(t), np.cos(t), 0], [0, 0, 1]])
n5 = [np.array(north), np.array(south)] + [np.array([Rz(k) @ v for v in E0]) for k in range(3)]

# N=19: docs/viewer/n19_data.json (draw coordinates of the numerical Schlafly packing and of the
# icosahedron minus a face; each 3x3 entry has the vertices as columns)..
_d = json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '../../docs/viewer/n19_data.json')))
_m = {m['id']: m for m in _d['models']}
n19 = [np.array(t).T for t in _m['n19_schlafly']['draw']]
ico19 = [np.array(t).T for t in _m['n19_ico_minus_face']['draw']]
