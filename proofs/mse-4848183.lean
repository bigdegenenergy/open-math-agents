import OMAStatements.S_mse_4848183

open OMA.S_mse_4848183

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z
  · exact ⟨0, 0, by decide +kernel⟩
  · exact ⟨2, 0, by decide +kernel⟩
  · exact ⟨10, 1 / 2, by decide +kernel⟩
  · exact ⟨0, 1 / 4, by decide +kernel⟩
  · exact ⟨2, 1 / 2, by decide +kernel⟩
  · exact ⟨10, 1 / 4, by decide +kernel⟩
  · exact ⟨0, 1 / 2, by decide +kernel⟩
  · exact ⟨2, 1, by decide +kernel⟩
  · exact ⟨10, 0, by decide +kernel⟩
  · exact ⟨6, 1, by decide +kernel⟩
  · exact ⟨11, 1 / 2, by decide +kernel⟩
  · exact ⟨8, 0, by decide +kernel⟩
  · exact ⟨6, 1 / 2, by decide +kernel⟩
  · exact ⟨3, 1 / 2, by decide +kernel⟩
  · exact ⟨8, 1 / 2, by decide +kernel⟩
  · exact ⟨6, 0, by decide +kernel⟩
  · exact ⟨1, 1 / 2, by decide +kernel⟩
  · exact ⟨8, 1, by decide +kernel⟩
  · exact ⟨9, 1, by decide +kernel⟩
  · exact ⟨4, 0, by decide +kernel⟩
  · exact ⟨1, 1, by decide +kernel⟩
  · exact ⟨5, 0, by decide +kernel⟩
  · exact ⟨3, 1, by decide +kernel⟩
  · exact ⟨5, 1, by decide +kernel⟩
  · exact ⟨11, 1, by decide +kernel⟩
  · exact ⟨4, 1, by decide +kernel⟩
  · exact ⟨7, 1, by decide +kernel⟩
