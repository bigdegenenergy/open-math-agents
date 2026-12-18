import OMAStatements.S_mse_3089560

open OMA.S_mse_3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold label
    split <;> omega
  · intro i j hi hj h
    by_cases ei : i % 2 = 0 <;> by_cases ej : j % 2 = 0 <;>
      simp only [label, ei, ej, if_true, if_false] at h <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · refine ⟨2 * v, h, ?_⟩
      have he : (2 * v) % 2 = 0 := by omega
      simp only [label, if_pos he]
      omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      have ho : (2 * (n - v) + 1) % 2 ≠ 0 := by omega
      simp only [label, if_neg ho]
      omega
  · intro i hi
    by_cases he : i % 2 = 0
    · have ho : (i + 1) % 2 ≠ 0 := by omega
      have h : (label n (i + 1) : ℤ) - label n i = ((n - i : ℕ) : ℤ) := by
        simp only [label, if_pos he, if_neg ho]
        omega
      rw [h]
      simp
    · have ho : (i + 1) % 2 = 0 := by omega
      have h : (label n (i + 1) : ℤ) - label n i = -((n - i : ℕ) : ℤ) := by
        simp only [label, if_neg he, if_pos ho]
        omega
      rw [h]
      simp
