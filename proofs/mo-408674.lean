import OMAStatements.S_mo_408674

open OMA.S_mo_408674

theorem OMA.solution : type_of% @OMA.S_mo_408674.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z t
    simp [Q]
  · intro l a h
    have hp : P l 0 0 1 a = 0 := by
      simpa [P, add_comm] using h
    simp [Sing, Q, Qx, Qy, Qz, Qt, hp]
  · intro l b h
    have hp : P l b 1 1 1 = 2 * b := by
      unfold P
      linear_combination (b + 3) * h
    have hd : 8 * l * (b + 1 + 1 + 1) = -2 := by
      linear_combination 2 * h
    unfold Sing Q Qx Qy Qz Qt
    rw [hp, hd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination b * h
    · linear_combination h
    · linear_combination b * h
    · linear_combination b * h
    · linear_combination b * h
