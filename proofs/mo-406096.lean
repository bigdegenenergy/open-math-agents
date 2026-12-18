import OMAStatements.S_mo_406096

open OMA.S_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hden : 0 < p + 1 := by positivity
  have hsum : 1 + p⁻¹ ≤ abundance p k := by
    have hsubset : Finset.range 2 ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (p⁻¹)^j)
      hsubset (by intros; positivity)
    simpa [abundance, Finset.sum_range_succ] using h
  have hinv : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
  have hbase : 1 ≤ abundance p k * (p / (p + 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hden]
    rw [one_mul]
    calc
      p + 1 = (1 + p⁻¹) * p := by rw [add_mul, one_mul, hinv]
      _ ≤ abundance p k * p := mul_le_mul_of_nonneg_right hsum hp.le
  constructor
  · intro m n hmn
    unfold bound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hmn) (by positivity)
  · simp [bound]
