import OMAStatements.S_mo_374779

open OMA.S_mo_374779

theorem OMA.solution : type_of% @OMA.S_mo_374779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β
    constructor
    · rintro ⟨⟨f⟩, ⟨g⟩⟩
      exact Function.Embedding.antisymm f g
    · rintro ⟨e⟩
      exact ⟨⟨e.toEmbedding⟩, ⟨e.symm.toEmbedding⟩⟩
  · intro α
    refine ⟨⟨⟨Set.singleton, Set.singleton_injective⟩⟩, ⟨?_⟩⟩
    intro e
    exact Function.cantor_surjective e e.surjective
  · intro α h
    exact h.2.false (Equiv.refl α)
  · intro α β hαβ hβα
    obtain ⟨f⟩ := hαβ.1
    obtain ⟨g⟩ := hβα.1
    obtain ⟨e⟩ := Function.Embedding.antisymm f g
    exact hαβ.2.false e
