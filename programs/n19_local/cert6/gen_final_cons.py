# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import kz
# Fills the placeholder proof of `cons_of_tight` in Kz/Final.lean with the generated proof lines.
C=kz.CONS
def H(k): J,E,I,A=C[k]; return f"H {k} (by norm_num) {J} {E} {I} {A} rfl"
lines=["  exact {"]
f=[f"    ve{k} := {H(k)}" for k in range(45)]
for d,(nm,alts) in enumerate(kz.DISJ):
    a=alts[0]
    if len(a)==2: f.append(f"    {nm} := Or.inl ⟨{H(a[0])}, {H(a[1])}⟩")
    else: f.append(f"    {nm} := Or.inl ({H(a[0])})")
lines.append(",\n".join(f)+" }")
p='../../../lean/N19Opt/Kz/Final.lean'
s=open(p).read(); s=s.replace("  sorry\n","\n".join(lines)+"\n"); open(p,'w').write(s); print("ok")
