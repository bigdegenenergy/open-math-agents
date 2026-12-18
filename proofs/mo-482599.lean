import OMAStatements.S_mo_482599

open OMA.S_mo_482599

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482599.main) := by
  intro h
  have plane : IsProjPlane (Set.univ : Set Empty) (∅ : Set (Set Empty)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro L hL
      exact hL.elim
    · intro x
      exact x.elim
    · intro L hL
      exact hL.elim
    · intro L hL
      exact hL.elim
    · simp
  have characteristic : HasCharacteristic (Set.univ : Set Empty) (∅ : Set (Set Empty)) 2 := by
    intro Q hQ
    have hEmpty : Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x => x.elim
    simpa [hEmpty] using hQ.2.1
  obtain ⟨D, hD, φ, _⟩ := h Empty ∅ plane 2 Nat.prime_two characteristic
  letI : DivisionRing D := hD
  exact (φ.symm (Classical.choice inferInstance)).elim
