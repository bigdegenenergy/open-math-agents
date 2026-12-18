import OMAStatements.S_mo_130105

open OMA.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hj, hagree⟩
  have hsum : (∑ i : Fin n, x i) - (∑ i : Fin n, y i) = x j - y j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun i _ hij => sub_eq_zero.mpr (hagree i hij))
  rcases hj with hj | hj <;> omega
