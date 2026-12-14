import OMAStatements.S_mo_487375

open OMA.S_mo_487375

theorem OMA.solution : type_of% @OMA.S_mo_487375.main := by
  intro K V _ _ _ r g σ x
  refine PiTensorProduct.induction_on x ?_ ?_
  · intro a f
    simp only [map_smul, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
  · intro y z hy hz
    simp only [map_add, hy, hz]
