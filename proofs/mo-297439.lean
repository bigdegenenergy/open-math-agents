import OMAStatements.S_mo_297439

open OMA.S_mo_297439

theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  have h : Complex.normSq (z * star w) = Complex.normSq z * Complex.normSq w := by
    rw [Complex.normSq_mul]
    change Complex.normSq z * Complex.normSq ((starRingEnd ℂ) w) = _
    rw [Complex.normSq_conj]
  rw [Complex.normSq_apply] at h
  linear_combination 4 * h
