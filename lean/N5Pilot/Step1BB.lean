/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.ML3
/-!
# Step 1, finite part: corner checks and bisection certificates (kernel `decide`)

Per triangle, `t = (ta, tb, tc)` are the half-angle tangents, `w = 1 + ta tb tc`, and the Cayley coordinates are
`z0 = N0/w = (ta - tb tc)/w`, `z1 = N1/w = (tb + ta tc)/w`, `z2 = N2/w = (tc - ta tb)/w`.
S: `ta` = spin (|a_S| ≤ 19°), `tb, tc` = centres. E: `ta, tb` = centres, `tc` = spin (|c_m| ≤ 13.5°).
v2 box. Bounds (names kept from v1): `U13 ≥ tan(9.5°)` (|a_S| ≤ 19°), `U6 ≥ tan(3°)`, `U7 ≥ tan(6.75°)` (|c_m| ≤ 13.5°), `L ≤ tan(1.325°)`.
-/
namespace N5Pilot.Step1
open N5Pilot.ML3

def U13 : ℚ := 1681173 / 10000000
def U6 : ℚ := 262159 / 5000000
def U7 : ℚ := 118633 / 1000000
def L : ℚ := 28907 / 1250000
def coreS : ℚ := 203 / 10000
def coreE : ℚ := 209 / 10000

def ONE : ML := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def W : ML := ⟨1, 0, 0, 0, 0, 0, 0, 1⟩
def N0 : ML := ⟨0, 1, 0, 0, 0, 0, -1, 0⟩
def N1 : ML := ⟨0, 0, 1, 0, 0, 1, 0, 0⟩
def N2 : ML := ⟨0, 0, 0, 1, -1, 0, 0, 0⟩
/-- `p f + q g` -/
def lc (p : ℚ) (f : ML) (q : ℚ) (g : ML) : ML :=
  ⟨p * f.c0 + q * g.c0, p * f.ca + q * g.ca, p * f.cb + q * g.cb, p * f.cc + q * g.cc,
   p * f.cab + q * g.cab, p * f.cac + q * g.cac, p * f.cbc + q * g.cbc, p * f.cabc + q * g.cabc⟩

lemma lc_ev (p : ℚ) (f : ML) (q : ℚ) (g : ML) (a b c : ℝ) :
    (lc p f q g).evR a b c = p * f.evR a b c + q * g.evR a b c := by
  simp only [lc, ML.evR]; push_cast; ring

def boxS : Bx := ⟨-U13, U13, -U6, U6, -U6, U6⟩
def boxE : Bx := ⟨-U6, U6, -U6, U6, -U7, U7⟩

/-! ### outer bounds and `w ≥ 1/2` (one box each) -/
theorem wS : cornersOK (lc 1 W (-1/2) ONE) boxS = true := by decide +kernel
theorem wE : cornersOK (lc 1 W (-1/2) ONE) boxE = true := by decide +kernel
theorem oS0 : cornersOK (lc (1710/10000) W (-1) N0) boxS && cornersOK (lc (1710/10000) W 1 N0) boxS = true := by decide +kernel
theorem oS1 : cornersOK (lc (613/10000) W (-1) N1) boxS && cornersOK (lc (613/10000) W 1 N1) boxS = true := by decide +kernel
theorem oS2 : cornersOK (lc (614/10000) W (-1) N2) boxS && cornersOK (lc (614/10000) W 1 N2) boxS = true := by decide +kernel
theorem oE0 : cornersOK (lc (588/10000) W (-1) N0) boxE && cornersOK (lc (588/10000) W 1 N0) boxE = true := by decide +kernel
theorem oE1 : cornersOK (lc (587/10000) W (-1) N1) boxE && cornersOK (lc (587/10000) W 1 N1) boxE = true := by decide +kernel
theorem oE2 : cornersOK (lc (1215/10000) W (-1) N2) boxE && cornersOK (lc (1215/10000) W 1 N2) boxE = true := by decide +kernel

/-! ### inner core: a centre tangent `≥ L` in absolute value forces a centre Cayley coordinate `≥ CORE` -/
def fsS : List ML := [lc (-coreS) W 1 N1, lc (-coreS) W (-1) N1, lc (-coreS) W 1 N2, lc (-coreS) W (-1) N2]
def fsE : List ML := [lc (-coreE) W 1 N0, lc (-coreE) W (-1) N0, lc (-coreE) W 1 N1, lc (-coreE) W (-1) N1]
theorem cS_bp : bb 24 fsS ⟨-U13, U13, L, U6, -U6, U6⟩ = true := by decide +kernel
theorem cS_bm : bb 24 fsS ⟨-U13, U13, -U6, -L, -U6, U6⟩ = true := by decide +kernel
theorem cS_cp : bb 24 fsS ⟨-U13, U13, -U6, U6, L, U6⟩ = true := by decide +kernel
theorem cS_cm : bb 24 fsS ⟨-U13, U13, -U6, U6, -U6, -L⟩ = true := by decide +kernel
theorem cE_ap : bb 24 fsE ⟨L, U6, -U6, U6, -U7, U7⟩ = true := by decide +kernel
theorem cE_am : bb 24 fsE ⟨-U6, -L, -U6, U6, -U7, U7⟩ = true := by decide +kernel
theorem cE_bp : bb 24 fsE ⟨-U6, U6, L, U6, -U7, U7⟩ = true := by decide +kernel
theorem cE_bm : bb 24 fsE ⟨-U6, U6, -U6, -L, -U7, U7⟩ = true := by decide +kernel

end N5Pilot.Step1
