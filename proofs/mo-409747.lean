import OMAStatements.S_mo_409747

open OMA.S_mo_409747

theorem OMA.solution : type_of% @OMA.S_mo_409747.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q r
    apply Prod.ext
    · dsimp [fmul]
      ring
    · apply Prod.ext
      · dsimp [fmul]
        ring
      · dsimp [fmul]
        ring
  · intro p q
    apply Prod.ext
    · dsimp [fmul]
      ring
    · apply Prod.ext
      · dsimp [fmul]
        ring
      · dsimp [fmul]
        ring
  · decide
  · decide
  · decide
