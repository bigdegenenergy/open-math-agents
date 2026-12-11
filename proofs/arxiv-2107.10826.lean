import OMAStatements.S_arxiv_2107_10826

open OMA.S_arxiv_2107_10826

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_10826.main := by
  intro V G _ _ Q _ F f A B hAB hA _ hBA hout
  unfold frozenCoeff
  constructor
  · rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    simp [mutate, zpow_neg]
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hjA : j ≠ A := fun h => hA (h ▸ hj)
    have hmut : mutate Q A B j = Q A j + Q B j := by
      simp [mutate, Ne.symm hAB, hjA, hBA, max_eq_left (hout j hj), add_comm]
    rw [hmut, zpow_add]
