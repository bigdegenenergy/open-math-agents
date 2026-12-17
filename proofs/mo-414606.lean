import OMAStatements.S_mo_414606

open OMA.S_mo_414606

namespace OMA.P_mo_414606

private def quot : List (List ℕ) := [[2], [1], [1]]

private def ones : ℕ → ℤ := fun _ => 1

private theorem schurProduct : (quot.map (schurValue 2 ones)).prod = 12 := by
  decide

private theorem ribbonExpansion :
    ((partitions (degree quot)).map fun content =>
      (ribbonCount quot content : ℤ) * schurValue 2 ones content).sum = 11 := by
  have shapes : partitions (degree quot) = [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]] := by
    decide
  have vanishes₁ : schurValue 2 ones [1, 1, 1, 1] = 0 := by decide
  have vanishes₂ : schurValue 2 ones [2, 1, 1] = 0 := by decide
  have count₂₂ : ribbonCount quot [2, 2] = 0 := by decide +kernel
  have count₃₁ : ribbonCount quot [3, 1] = 2 := by decide +kernel
  have count₄ : ribbonCount quot [4] = 1 := by decide +kernel
  have value₃₁ : schurValue 2 ones [3, 1] = 3 := by decide
  have value₄ : schurValue 2 ones [4] = 5 := by decide
  rw [shapes]
  simp [vanishes₁, vanishes₂, count₂₂, count₃₁, count₄, value₃₁, value₄]
  <;> decide

end OMA.P_mo_414606

open OMA.P_mo_414606 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414606.main) := by
  intro h
  have equality := h quot (by decide) (by decide) 2 ones
  rw [schurProduct, ribbonExpansion] at equality
  norm_num at equality
