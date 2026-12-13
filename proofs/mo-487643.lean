import OMAStatements.S_mo_487643

open OMA.S_mo_487643

theorem OMA.solution : type_of% @OMA.S_mo_487643.main := by
  intro p hp
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Nat.card_units, GaloisField.card p 2 (by decide)]
  · let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2)
      (GaloisField.finrank p (n := 2) (by decide))
    exact ⟨Units.map (Algebra.leftMulMatrix b).toMonoidHom',
      Units.map_injective (Algebra.leftMulMatrix_injective b)⟩
