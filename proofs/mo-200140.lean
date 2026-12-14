import OMAStatements.S_mo_200140

open OMA.S_mo_200140

theorem OMA.solution : type_of% @OMA.S_mo_200140.main := by
  constructor
  · intro A K _ _ _ _ _ _ B hB hIntegral
    apply hB
    apply le_antisymm _ bot_le
    intro x hx
    have hi : IsIntegral A x :=
      (hIntegral.isIntegral (⟨x, hx⟩ : B)).map B.val
    change x ∈ Set.range (algebraMap A K)
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hi
  · intro A B _ _ _ P hP hmap hFlat
    apply (Module.FaithfullyFlat.iff_flat_and_proper_ideal A B).mp hFlat |>.2 P hP
    rw [Ideal.smul_top_eq_map, hmap]
    rfl
