import OMAStatements.S_mo_261883

open OMA.S_mo_261883

theorem OMA.solution : type_of% @OMA.S_mo_261883.main := by
  intro X inst u a φ hφ hu
  exact hu.comp hφ.tendsto_atTop
