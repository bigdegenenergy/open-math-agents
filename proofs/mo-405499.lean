import OMAStatements.S_mo_405499

open OMA.S_mo_405499

theorem OMA.solution : type_of% @OMA.S_mo_405499.main := by
  intro f hf h
  exact hf.comp (continuous_id.add continuous_const)
