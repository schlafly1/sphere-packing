import Mathlib
open Real
#check @taylor_mean_remainder_lagrange
#check @taylorWithinEval
#check @taylor_within_apply
#check @iteratedDerivWithin_eq_iteratedDeriv
#check @iteratedDeriv_succ
#check @contDiff_of_differentiable_iteratedDeriv
#check @Fintype.sum_pow
#check @Fin.consEquiv
#check @Fin.consEquiv_apply
#check @hasDerivAt_pi
#check @iteratedDerivWithin_succ
example : HasDerivAt (fun s : ℝ => (!![s, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 := by
  sorry
