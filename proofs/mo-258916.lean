import OMAStatements.S_mo_258916

open OMA.S_mo_258916

theorem OMA.solution : type_of% @OMA.S_mo_258916.main := by
  intro E _ c
  constructor
  · intro x
    abel
  · intro x y
    rw [dist_comm x y, dist_eq_norm, dist_eq_norm]
    congr 1
    abel
