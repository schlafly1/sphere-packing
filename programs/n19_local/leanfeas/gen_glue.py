# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Generate N19Opt/Glue.lean (BoxFacts, Constraints, the glue theorem) and check every emitted BoxFacts
inequality with arb intervals on the box |w - xhat|_inf <= R, u = uLow.
usage: gen_glue.py R   (R as a fraction string, e.g. 3/20000)"""
import json, sys
from fractions import Fraction
from decimal import Decimal
sys.path.insert(0, '../cert2')
from flint import arb, fmpq, ctx
from model2 import Cert, NV, cross, dot, det3
ctx.prec = 300
R = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(1, 10**4)
D = json.load(open('../cert2/data2.json')); X0 = json.load(open('../cert2/xtilde.json')); SD = json.load(open('statement_data.json'))
C = Cert(D)
def toq(s): f = Fraction(Decimal(s)).limit_denominator(10**70); return arb(fmpq(f.numerator, f.denominator))
def aq(f): return arb(fmpq(f.numerator, f.denominator))
xs = [toq(s) for s in X0['x']]
uLow = Fraction(SD['uLowZ'], 10**24)
uU = arb(aq(uLow))
xU = [uU] + [arb(xs[k].mid(), aq(R)) for k in range(1, NV)]
XU = C.verts(xU); XS = C.verts(xs)
def nrm(Xv, j, e): return cross(Xv[j][(e + 1) % 3], Xv[j][(e + 2) % 3])
def hvec(pts):
    s = [sum(float(XS[t][k][r].mid()) for (t, k) in pts) for r in range(3)]
    m = max(abs(x) for x in s); return [Fraction(round(x / m * 10**6), 10**6) for x in s]
def lit(f): d = Decimal(f.numerator) / Decimal(f.denominator); s = format(d.normalize(), 'f'); return '(%s : ℝ)' % s
fields = []; cfields = []; glue = []; defs = []; mins = []
PF = []; HV = []
def fact(name, typ, val, neg=False, pf=None):
    PF.append((name, pf))
    ok = (val < 0) if neg else (val > 0)
    assert ok, (name, val)
    mins.append(float((-val if neg else val).lower()))
    fields.append('  %s : %s' % (name, typ))
V = lambda i, a: '(vert u w %d %d)' % (i, a)
N = lambda j, e: '(nrmD (vert u w %d) %d)' % (j, e)
dets = lambda i, j: '(det_vert_pos u hu w %d) (det_vert_pos u hu w %d) (hd %d %d (by decide))' % (i, j, i, j)
# vertex-on-edge
for n, (i, a, j, e, sg) in enumerate(D['ve']):
    assert sg == -1
    alts = []
    for jj in range(3):
        if jj == e: continue
        fact('ve%d_%d' % (n, jj), '0 < dot %s %s' % (N(j, jj), V(i, a)), dot(nrm(XU, j, jj), XU[i][a]), pf='pos_of_mem (mem_dot (mem_cross (mv %d %d) (mv %d %d)) (mv %d %d)) (by decide +kernel)' % (j, (jj+1)%3, j, (jj+2)%3, i, a)); alts.append('exact hb.ve%d_%d' % (n, jj))
    cfields.append('  ve%d : dot %s %s ≤ 0' % (n, N(j, e), V(i, a)))
    glue.append('  ve%d := ve_of_disjoint (vert u w %d) (vert u w %d) %s %d %d\n    (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | %s)' % (n, i, j, dets(i, j), a, e, ' | '.join(alts)))
# shared edges
for k, t in enumerate(D['shared']):
    i, j = t['i'], t['j']; ei = 3 - sum(t['ai']); ej = 3 - sum(t['bj'])
    A0, A1 = (ei + 1) % 3, (ei + 2) % 3; B0, B1 = (ej + 1) % 3, (ej + 2) % 3
    assert sorted([A0, A1]) == sorted(t['ai']) and sorted([B0, B1]) == sorted(t['bj'])
    MA = [XU[i][A0][r] + XU[i][A1][r] for r in range(3)]; MB = [XU[j][B0][r] + XU[j][B1][r] for r in range(3)]
    altA = []; altB = []
    for jj in range(3):
        if jj != ej:
            fact('sh%d_ma%d' % (k, jj), '0 < dot %s (lin 1 %s 1 %s)' % (N(j, jj), V(i, A0), V(i, A1)), dot(nrm(XU, j, jj), MA), pf='pos_of_mem (mem_dot (mem_cross (mv %d %d) (mv %d %d)) (mem_lin (mv %d %d) (mv %d %d))) (by decide +kernel)' % (j, (jj+1)%3, j, (jj+2)%3, i, A0, i, A1)); altA.append('exact hb.sh%d_ma%d' % (k, jj))
        if jj != ei:
            fact('sh%d_mb%d' % (k, jj), '0 < dot %s (lin 1 %s 1 %s)' % (N(i, jj), V(j, B0), V(j, B1)), dot(nrm(XU, i, jj), MB), pf='pos_of_mem (mem_dot (mem_cross (mv %d %d) (mv %d %d)) (mem_lin (mv %d %d) (mv %d %d))) (by decide +kernel)' % (i, (jj+1)%3, i, (jj+2)%3, j, B0, j, B1)); altB.append('exact hb.sh%d_mb%d' % (k, jj))
    h = hvec([(i, A0), (i, A1)]); HV.append(('hsh%d' % k, h)); defs.append('/-- Hemisphere direction for shared edge %d. -/\ndef hsh%d : Vec3 := ![%s]' % (k, k, ', '.join(lit(x) for x in h)))
    ha = [aq(x) for x in h]
    for q, (tt, vv) in enumerate([(i, A0), (i, A1), (j, B0), (j, B1)]):
        fact('sh%d_h%d' % (k, q), '0 < dot hsh%d %s' % (k, V(tt, vv)), dot(ha, XU[tt][vv]), pf='pos_of_mem (mem_dot mem_hsh%d (mv %d %d)) (by decide +kernel)' % (k, tt, vv))
    alpha = '(dot %s %s ≤ 0 ∧ dot %s %s ≤ 0)' % (N(j, ej), V(i, A0), N(j, ej), V(i, A1))
    beta = '(dot %s %s ≤ 0 ∧ dot %s %s ≤ 0)' % (N(i, ei), V(j, B0), N(i, ei), V(j, B1))
    cfields.append('  sh%d : %s ∨\n    %s' % (k, alpha, beta))
    glue.append('  sh%d := shared_of_disjoint (vert u w %d) (vert u w %d) %s %d %d hsh%d\n    (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | %s)\n    (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | %s)\n    hb.sh%d_h0 hb.sh%d_h1 hb.sh%d_h2 hb.sh%d_h3'
                % (k, i, j, dets(i, j), ei, ej, k, ' | '.join(altA), ' | '.join(altB), k, k, k, k))
# vertex-to-vertex
for k, o in enumerate(D['disj']):
    (Qa, va, Pa, ea, sa), (Qb, vb, Pb, eb, sb) = o
    assert Qa == Pb and Pa == Qb and sa == -1 and sb == -1
    endsA = [(ea + 1) % 3, (ea + 2) % 3]; endsB = [(eb + 1) % 3, (eb + 2) % 3]
    assert vb in endsA and va in endsB
    a1 = [x for x in endsA if x != vb][0]; b1 = [x for x in endsB if x != va][0]
    fact('vv%d_c1' % k, 'dot %s %s < 0' % (N(Pa, ea), V(Qa, b1)), dot(nrm(XU, Pa, ea), XU[Qa][b1]), neg=True, pf='neg_of_mem (mem_dot (mem_cross (mv %d %d) (mv %d %d)) (mv %d %d)) (by decide +kernel)' % (Pa, (ea+1)%3, Pa, (ea+2)%3, Qa, b1))
    fact('vv%d_c2' % k, 'dot %s %s < 0' % (N(Qa, eb), V(Pa, a1)), dot(nrm(XU, Qa, eb), XU[Pa][a1]), neg=True, pf='neg_of_mem (mem_dot (mem_cross (mv %d %d) (mv %d %d)) (mv %d %d)) (by decide +kernel)' % (Qa, (eb+1)%3, Qa, (eb+2)%3, Pa, a1))
    h = hvec([(Pa, vb)]); HV.append(('hvv%d' % k, h)); defs.append('/-- Hemisphere direction for vertex-to-vertex pair %d. -/\ndef hvv%d : Vec3 := ![%s]' % (k, k, ', '.join(lit(x) for x in h)))
    ha = [aq(x) for x in h]
    for q, (tt, vv) in enumerate([(Pa, endsA[0]), (Pa, endsA[1]), (Qa, endsB[0]), (Qa, endsB[1])]):
        fact('vv%d_h%d' % (k, q), '0 < dot hvv%d %s' % (k, V(tt, vv)), dot(ha, XU[tt][vv]), pf='pos_of_mem (mem_dot mem_hvv%d (mv %d %d)) (by decide +kernel)' % (k, tt, vv))
    cfields.append('  vv%d : dot %s %s ≤ 0 ∨ dot %s %s ≤ 0' % (k, N(Pa, ea), V(Qa, va), N(Qa, eb), V(Pa, vb)))
    HP = ('mul_neg_of_pos_of_neg h0 hb.vv%d_c1' if va == endsB[0] else 'mul_neg_of_neg_of_pos hb.vv%d_c1 h0') % k
    HQ = ('mul_neg_of_pos_of_neg h1 hb.vv%d_c2' if vb == endsA[0] else 'mul_neg_of_neg_of_pos hb.vv%d_c2 h1') % k
    glue.append('  vv%d := by\n    by_contra hne\n    push Not at hne\n    obtain ⟨h0, h1⟩ := hne\n    exact cross_false (vert u w %d) (vert u w %d) %s %d %d hvv%d\n      (%s) (%s)\n      hb.vv%d_h0 hb.vv%d_h1 hb.vv%d_h2 hb.vv%d_h3'
                % (k, Pa, Qa, dets(Pa, Qa), ea, eb, k, HP, HQ, k, k, k, k))
print('R =', float(R), 'facts', len(fields), 'all strict on the box; min lower bound %.3e' % min(mins))
L = """/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Glue for the N = 19 local optimality: on the slab, disjointness plus the strict box facts
  (`BoxFacts`, checked by interval arithmetic in `gen_glue.py`) imply the outer-approximation
  constraints (`Constraints`: 45 vertex-on-edge inequalities, 3 shared-edge alternatives α ∨ β,
  3 vertex-to-vertex alternatives).  Expanding the six disjunctions gives the 64 branches of the
  analytic certificate (`cert2/explicit2.py`).

  Generated by `leanfeas/gen_glue.py` (box radius R = %s).
-/
module

public import N19Opt.Directions
public meta import N19Opt.Directions

@[expose] public section

namespace SphereTriangles
namespace N19Opt

noncomputable section

%s

/-- Strict sign facts on the box (all certified by interval arithmetic, `gen_glue.py`). -/
structure BoxFacts (u : ℝ) (w : Fin 19 → Vec3) : Prop where
%s

/-- The outer-approximation constraints (the union of the 64 branch sets). -/
structure Constraints (u : ℝ) (w : Fin 19 → Vec3) : Prop where
%s

/-- **Glue.** Disjointness and the box facts imply the constraints. -/
theorem constraints_of_disjoint (u : ℝ) (w : Fin 19 → Vec3) (hu : -1 / 3 < u)
    (hb : BoxFacts u w) (hd : ConfigDisjoint u w) : Constraints u w where
%s

/-- Interval-arithmetic content (`BoxCheck.lean`): the box facts hold at `u = uLow`. -/
def BoxCert : Prop :=
  ∀ w : Fin 19 → Vec3, InNbhd w → BoxFacts uLow w

/-- Analytic-certificate content (`BranchCert.lean`): no point of the ball satisfies the
    constraints at `u = uLow`. -/
def BranchCert : Prop :=
  ∀ w : Fin 19 → Vec3, InNbhd w → Constraints uLow w → False

theorem point_of_certs (hb : BoxCert) (hc : BranchCert) : PointCert := by
  intro w hw hd
  have hu : -1 / 3 < uLow := by unfold uLow; norm_num
  exact hc w hw (constraints_of_disjoint uLow w hu (hb w hw) hd)

/-- **Main reduction.** The two numerical certificates imply the local maximum statement. -/
theorem localMax_of_certs (hb : BoxCert) (hc : BranchCert) : LocalMax :=
  localMax_of_point (point_of_certs hb hc)

end

end N19Opt
end SphereTriangles
""" % (str(R), '\n\n'.join(defs), '\n'.join(fields), '\n'.join(cfields), '\n'.join(glue))
open('../../../lean/N19Opt/Glue.lean', 'w').write(L)
json.dump(dict(R=str(R), facts=len(fields), min_lower=min(mins)), open('glue_check_%s.json' % str(R).replace('/', 'o'), 'w'))

assert (R * 10**60).denominator == 1
_k = next(k for k in range(40) if (R * 10 ** k).denominator == 1); RLD = (int(R * 10 ** _k), _k)
assert all(p is not None for _, p in PF), [n for n, p in PF if p is None]
B = """/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  `BoxCert` in Lean: every box fact holds at `u = uLow` on the ball `InNbhd w`,
  by fixed-point integer interval arithmetic (`N19Opt.Interval`) evaluated in the kernel
  (`decide +kernel`, evaluation in the kernel only).  Generated by `leanfeas/gen_glue.py`.
-/
module

public import N19Opt.Glue
public meta import N19Opt.Glue
public import N19Opt.Interval
public meta import N19Opt.Interval

@[expose] public section

namespace SphereTriangles
namespace N19Opt
open Iv

noncomputable section

/-- Point interval for `u = uLow` (scale `10⁶⁰`). -/
def UI : I := ⟨%(uLowZ)d * 10 ^ 36, %(uLowZ)d * 10 ^ 36⟩

/-- Box interval for `w i m`: `what i m ± R` (scale `10⁶⁰`). -/
def WI (i : Fin 19) (m : Fin 3) : I := ⟨whatZ i m * 10 ^ 15 - %(RS)d, whatZ i m * 10 ^ 15 + %(RS)d⟩

/-- Interval enclosure of `vert u w i k`. -/
def vertI (i : Fin 19) (k : Fin 3) : IV3 :=
  qapplyI (constZ 1) (WI i 0) (WI i 1) (WI i 2)
    (qapplyI (constZ (quat i 0)) (constZ (quat i 1)) (constZ (quat i 2)) (constZ (quat i 3))
      (refvI UI k))

lemma mem_u : mem uLow UI := by
  have e : (((%(uLowZ)d * 10 ^ 36 : ℤ) : ℝ)) = uLow * S := by unfold uLow S; push_cast; ring
  exact ⟨e.le, e.ge⟩

lemma w_close (w : Fin 19 → Vec3) (hw : InNbhd w) (i : Fin 19) (m : Fin 3) :
    |w i m - what i m| ≤ %(RL)s := by
  obtain ⟨-, hs⟩ := hw
  have hT : ∀ j ∈ (Finset.univ : Finset (Fin 19)), 0 ≤ ((w j 0 - what j 0) ^ 2 +
      (w j 1 - what j 1) ^ 2 + (w j 2 - what j 2) ^ 2) := fun j _ => by positivity
  have h1 := Finset.single_le_sum hT (Finset.mem_univ i)
  have h2 : (w i m - what i m) ^ 2 ≤
      (w i 0 - what i 0) ^ 2 + (w i 1 - what i 1) ^ 2 + (w i 2 - what i 2) ^ 2 := by
    have := sq_nonneg (w i 0 - what i 0); have := sq_nonneg (w i 1 - what i 1)
    have := sq_nonneg (w i 2 - what i 2)
    fin_cases m <;> simp <;> linarith
  have h3 : Rsq ≤ (%(RL)s) ^ 2 := by unfold Rsq; norm_num
  have h4 : (w i m - what i m) ^ 2 ≤ (%(RL)s) ^ 2 := by linarith
  exact abs_le.2 (abs_le_of_sq_le_sq' h4 (by norm_num))

lemma mem_w (w : Fin 19 → Vec3) (hw : InNbhd w) (i : Fin 19) (m : Fin 3) : mem (w i m) (WI i m) := by
  obtain ⟨hl, hr⟩ := abs_le.1 (w_close w hw i m)
  have e₁ : ((whatZ i m * 10 ^ 15 - %(RS)d : ℤ) : ℝ) = (what i m - %(RL)s) * S := by
    unfold what S; push_cast; ring
  have e₂ : ((whatZ i m * 10 ^ 15 + %(RS)d : ℤ) : ℝ) = (what i m + %(RL)s) * S := by
    unfold what S; push_cast; ring
  refine ⟨?_, ?_⟩
  · show ((whatZ i m * 10 ^ 15 - %(RS)d : ℤ) : ℝ) ≤ w i m * S
    rw [e₁]; exact mul_le_mul_of_nonneg_right (by linarith) S_pos.le
  · show w i m * S ≤ ((whatZ i m * 10 ^ 15 + %(RS)d : ℤ) : ℝ)
    rw [e₂]; exact mul_le_mul_of_nonneg_right (by linarith) S_pos.le

lemma mem_one : mem (1 : ℝ) (constZ 1) := by
  have h := mem_constZ 1; simp only [Int.cast_one] at h; exact h

lemma mem_vert (u : ℝ) (w : Fin 19 → Vec3) (hu : mem u UI) (hw : InNbhd w) (i : Fin 19) (k : Fin 3) :
    memV (vert u w i k) (vertI i k) :=
  mem_qapply mem_one (mem_w w hw i 0) (mem_w w hw i 1) (mem_w w hw i 2)
    (mem_qapply (mem_constZ _) (mem_constZ _) (mem_constZ _) (mem_constZ _) (mem_refv hu k))

%(hdefs)s

set_option maxRecDepth 100000 in
/-- **The box facts hold at `u = uLow`** (kernel interval arithmetic). -/
theorem boxCert : BoxCert := by
  intro w hw
  have mv := mem_vert uLow w mem_u hw
  exact {
%(fields)s }

/-- **Main reduction, box part done.** The analytic branch certificate implies the local maximum. -/
theorem localMax_of_branchCert (hc : BranchCert) : LocalMax := localMax_of_certs boxCert hc

end

end N19Opt
end SphereTriangles
"""
hdefs = []
for nm, h in HV:
    ints = [int(x * 10**60) for x in h]
    assert all(Fraction(z, 10**60) == x for z, x in zip(ints, h))
    hdefs.append("def %sI : IV3 := ![⟨%d, %d⟩, ⟨%d, %d⟩, ⟨%d, %d⟩]\n\nlemma mem_%s : memV %s %sI := by\n  intro m; fin_cases m <;> simp only [mem, %s, %sI, S] <;> norm_num"
                 % (nm, ints[0], ints[0], ints[1], ints[1], ints[2], ints[2], nm, nm, nm, nm, nm))
open('../../../lean/N19Opt/BoxCheck.lean', 'w').write(B % dict(RS=int(R * 10**60), RL='%d / 10 ^ %d' % RLD, uLowZ=SD['uLowZ'], hdefs='\n\n'.join(hdefs),
    fields=',\n'.join('    %s := %s' % (n, p) for n, p in PF)))
print('wrote BoxCheck.lean with', len(PF), 'kernel interval checks')
