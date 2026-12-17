import OMAStatements.S_mo_305009

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_305009.main := by
  intro A _
  let S := StarAlgebra.elemental ℂ (1 : A)
  refine ⟨S.toNonUnitalStarSubalgebra, StarAlgebra.elemental.isClosed ℂ (1 : A), ?_, ?_⟩
  · intro x hx y hy
    exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : S) (⟨y, hy⟩ : S))
  · refine ⟨pure (1 : A), Filter.IsApproximateUnit.pure_one A, ?_⟩
    exact mem_pure.mpr S.one_mem_toNonUnitalStarSubalgebra
