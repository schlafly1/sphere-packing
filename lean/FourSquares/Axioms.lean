/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Axiom report for the four-squares reduction.  Building this module prints the axioms of the
  main declarations; each should list only `propext`, `Classical.choice`, and `Quot.sound`.
-/
module

public import FourSquares.Main
public meta import FourSquares.Main
public import FourSquares.RealfpMain
public meta import FourSquares.RealfpMain

#print axioms FourSquares.CTree.cover
#print axioms FourSquares.PassCertified.excluded
#print axioms FourSquares.IsPacking4.shrink
#print axioms FourSquares.no_packing_at_RT
#print axioms FourSquares.circumradius_lt_RT
#print axioms FourSquares.circumradius_lt_R0_add
#print axioms FourSquares.minpair_nonpos
#print axioms FourSquares.mid_nonpos
#print axioms FourSquares.vert_nonpos
#print axioms FourSquares.not_admissible_of_atomCover
#print axioms FourSquares.no_packing_at_RT_realfp
#print axioms FourSquares.circumradius_lt_RT_realfp
#print axioms FourSquares.circumradius_lt_R0_add_realfp
