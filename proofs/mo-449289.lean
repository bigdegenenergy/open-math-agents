import OMAStatements.S_mo_449289

open OMA.S_mo_449289

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hlo hhi
    interval_cases n <;> decide +kernel
  · intro n hlo hhi
    interval_cases n <;> decide +kernel
  · intro n hlo hf
    have hhi : n ≤ 3 := by
      by_contra! hn
      have hsq : 4 * 4 ≤ n * n := Nat.mul_le_mul hn hn
      rw [f, pow_two] at hf
      omega
    interval_cases n <;> decide +kernel
