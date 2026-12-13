import OMAStatements.S_mo_322175

open OMA.S_mo_322175

theorem OMA.solution : type_of% @OMA.S_mo_322175.main := by
  intro G _ _ p _ P Q hQ hN
  exact hQ.sylow_mem_fixedPoints_iff.mp (Q.sylow_mem_fixedPoints_iff.mpr hN)
