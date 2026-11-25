# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Data block for N19Opt/Statement.lean: integer quaternions Q_i, ball center what (Cayley, 45 digits), uLow."""
import json
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
getcontext().prec = 200
D = json.load(open('../cert2/data2.json')); X = json.load(open('../cert2/xtilde.json'))
xh0 = Fraction(Decimal(X['x'][0])).limit_denominator(10**70)        # the certificate's center u
def dec(f, nd, mode):
    q = Decimal(f.numerator) / Decimal(f.denominator)
    return q.quantize(Decimal(1).scaleb(-nd), rounding=mode)
# the certificate point u1 = uhat - 1e-22, rounded down to 24 digits
uLow = dec(xh0 - Fraction(1, 10**22), 24, ROUND_FLOOR)
assert xh0 - Fraction(11, 10**23) < Fraction(uLow) <= xh0 - Fraction(1, 10**22)
W = []
for i in range(1, 19):
    W.append([Decimal(X['x'][1 + 3 * (i - 1) + c]).quantize(Decimal(1).scaleb(-45)) for c in range(3)])
def lit(d):
    s = format(d, 'f'); return '(%s : ℝ)' % s if not s.startswith('-') else '(-%s : ℝ)' % s[1:]
out = {}
out['quats'] = "def quat : Fin 19 → Fin 4 → ℤ := ![\n" + ",\n".join("  ![%s]" % ", ".join(str(x) for x in q) for q in D['quats']) + "]"
out['what'] = ("def whatZ : Fin 19 → Fin 3 → ℤ := ![![0, 0, 0],\n" + ",\n".join("  ![%s]" % ", ".join(str(int(x.scaleb(45))) for x in w) for w in W) + "]\n\n"
  "/-- Center of the neighborhood: Cayley coordinates of `P*` relative to `quat`, 45 digits. -/\n"
  "def what (i : Fin 19) : Vec3 := fun m => (whatZ i m : ℝ) / 10 ^ 45")
out['uLow'] = '(%d : ℝ) / 10 ^ 24' % int(uLow.scaleb(24))
out['uLowZ'] = int(uLow.scaleb(24))
out['whatZ'] = [[0, 0, 0]] + [[int(x.scaleb(45)) for x in w] for w in W]
json.dump(out, open('statement_data.json', 'w'), indent=1)
print('uLow', out['uLow'])
