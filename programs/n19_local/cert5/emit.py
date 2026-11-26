# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import json
import sys; sys.set_int_max_str_digits(0)
def zz(z): return 2 * z if z >= 0 else -2 * z - 1
def blob(zs):
    us = [zz(z) for z in zs]; K = max(len(str(u)) for u in us) + 1; W = 10 ** K
    n = 0
    for u in reversed(us): n = n * W + u
    return K, n
def tmlit(T):
    terms, b = T
    return '([%s], %d)' % (', '.join('(%s, %d)' % ('[' + ', '.join(map(str, m)) + ']', c) for m, c in terms), b)
def decz(zs):
    K, n = blob(zs); return 'decZ (10 ^ %d) %d %d' % (K, len(zs), n)
