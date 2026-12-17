import OMAStatements.S_mo_355093

open OMA.S_mo_355093

namespace OMA.P_mo_355093

theorem degree_eq_four : ∀ t : Fin 16, t ≠ 0 → componentDegree t = 4 := by
  decide

end OMA.P_mo_355093

theorem OMA.solution : type_of% @OMA.S_mo_355093.main := by
  refine ⟨⟨1, by decide, OMA.P_mo_355093.degree_eq_four 1 (by decide)⟩, ?_⟩
  rintro d ⟨t, ht, rfl⟩
  exact (OMA.P_mo_355093.degree_eq_four t ht).ge
