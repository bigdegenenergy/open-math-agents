import OMAStatements.S_mo_501691

open OMA.S_mo_501691

theorem OMA.solution : type_of% @OMA.S_mo_501691.main := by
  intro A _ _ _ x hx
  exact ⟨summable_geometric_of_norm_lt_one hx, isUnit_one_sub_of_norm_lt_one hx,
    mul_neg_geom_series x hx, geom_series_mul_neg x hx⟩
