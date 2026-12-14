import OMAStatements.S_mo_420930

open OMA.S_mo_420930

theorem OMA.solution : type_of% @OMA.S_mo_420930.main := by
  intro k A B _ _ _ _ _ W
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [W.symm_apply_apply, mul_assoc]
  · intro x
    simp only [W.symm_apply_apply, one_mul, mul_one, W.apply_symm_apply, and_self]
  · intro x y z
    simp only [LinearEquiv.map_add, mul_add, add_mul, and_self]
  · intro c x y
    simp only [LinearEquiv.map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, and_self]
  · intro a b
    simp only [W.symm_apply_apply]
