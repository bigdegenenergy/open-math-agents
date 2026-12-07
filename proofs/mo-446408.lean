import OMAStatements.S_mo_446408

open OMA.S_mo_446408

theorem OMA.solution : type_of% @OMA.S_mo_446408.main := by
  intro n V _ _ e d h A B
  have key : ∀ i j, (A i j / 2) • (e i * d j - d j * e i) =
      A i j • (e i * d j) - (if i = j then (A i j / 2) • (1 : Module.End ℂ V) else 0) := by
    intro i j
    have hij := h i j
    have hd : d j * e i = (if i = j then 1 else 0) - e i * d j := by
      rw [← hij]; abel
    rw [hd]
    split_ifs <;> module
  simp_rw [key, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have ht : (∑ i, (A i i / 2) • (1 : Module.End ℂ V)) = (A.trace / 2) • 1 := by
    rw [← Finset.sum_smul, Matrix.trace, Finset.sum_div]
    rfl
  rw [ht]
  abel
