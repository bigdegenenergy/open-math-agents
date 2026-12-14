import OMAStatements.S_mo_395336

open OMA.S_mo_395336
open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_395336.main := by
  constructor
  · intro C _ _ _
    refine ⟨⟨inferInstance⟩, ?_⟩
    intro M N
    constructor
    · exact ⟨inferInstance, rfl⟩
    · letI : BraidedCategory C := reverseBraiding C
      exact ⟨inferInstance, rfl⟩
  · intro C _ _ _
    constructor
    · exact ⟨inferInstance, ⟨inferInstance⟩⟩
    · intro M N
      rw [SymmetricCategory.reverseBraiding_eq C]
