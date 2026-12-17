import OMAStatements.S_mo_116080

open OMA.S_mo_116080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro h
  obtain ⟨A, B, C, D, hh⟩ := h 2 (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hh
  obtain ⟨⟨-, -, -, -, hB0, hB1, -, -, hC0, -, hC2, -, -, -, -, -⟩, ⟨-, -, -, -, hBC, -, -⟩⟩ := hh
  have key := congrArg (fun f : Module.End ℂ V => f (e 0) 3) hBC
  simp only [Module.End.mul_apply] at key
  rw [hC0, hB0, map_smul, map_smul, hB1, hC2] at key
  simp [e] at key
  norm_num at key
