# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import pickle, numpy as np, mpmath as mp, kz, itertools
S = kz.S; D = 10**90
pt = pickle.load(open('kzpt.pkl','rb')); J = pickle.load(open('kzjets.pkl','rb'))
bits = (0,)*6
ks, lam = pt['br'][bits]
N = 55 + len(ks)
mu = [float(l*D) for l in lam]
print('mu range', min(mu), max(mu))
# midpoint Jacobian (float) and width matrix
A = np.zeros((N,N)); W = np.zeros((N,N))
def mid(a): return (a[0]+a[1])/2/S
def wid(a): return (a[1]-a[0])/2/S
for n, k in enumerate(ks):
    gl = kz.locmap(kz.CONS[k]); jr = J['reg'][k]
    for t in range(7):
        if gl[t] is None: continue
        # constraint row 55+n, var col
        A[55+n, gl[t]] += mid(jr[1][t])/D; W[55+n, gl[t]] += wid(jr[1][t])/D
        A[gl[t], 55+n] += mid(jr[1][t])/D; W[gl[t], 55+n] += wid(jr[1][t])/D
        for t2 in range(7):
            if gl[t2] is None: continue
            u = jr[2][t][t2]
            A[gl[t], gl[t2]] += mu[n]*2*mid(u)/D; W[gl[t], gl[t2]] += abs(mu[n])*2*wid(u)/D
C = np.linalg.inv(A)
print('cond', np.linalg.cond(A), '|C|inf', np.abs(C).sum(1).max())
K = np.abs(C) @ W
print('kappa est (width part)', K.sum(1).max())
