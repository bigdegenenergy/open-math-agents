import OMAStatements.S_mo_437374

open OMA.S_mo_437374 MvPolynomial

namespace OMA.P_mo_437374

lemma pderiv_three (i : Fin 3) : pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := by
  rw [show (3 : MvPolynomial (Fin 3) ℝ) = 1 + 1 + 1 by norm_num]
  simp only [map_add, pderiv_one, add_zero]

end OMA.P_mo_437374

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  dsimp only
  rw [Fin.sum_univ_three]
  simp (disch := decide) only [pow_succ, pow_zero, map_add, map_sub, map_neg,
    pderiv_C, pderiv_mul, OMA.P_mo_437374.pderiv_three,
    pderiv_X, Pi.single_apply, if_pos, if_neg,
    zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, neg_zero, sub_zero,
    zero_sub]
  ring
