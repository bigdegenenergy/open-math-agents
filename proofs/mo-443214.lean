import OMAStatements.S_mo_443214

open OMA.S_mo_443214

theorem OMA.solution : type_of% @OMA.S_mo_443214.main := by
  intro A _ ν _ hOne hMul hMax
  have hNegOne : ν (-1) = 1 := by
    apply (mul_self_inj zero_le zero_le).mp
    rw [← hMul]
    simpa using hOne
  have hNeg (a : A) : ν (-a) = ν a := by
    rw [← neg_one_mul a, hMul, hNegOne, one_mul]
  have hLarge (a b : A) (h : ν b < ν a) : ν a ≤ ν (a + b) := by
    have hRecover := hMax (a + b) (-b)
    rw [add_assoc, add_neg_cancel, add_zero, hNeg] at hRecover
    by_contra! hSmall
    exact (max_lt hSmall h).not_ge hRecover
  refine ⟨fun a b => (hMax a b).trans (max_le ?_ ?_), hNeg, ?_⟩
  · exact le_add_of_nonneg_right zero_le
  · exact le_add_of_nonneg_left zero_le
  · intro a b h
    rcases lt_or_gt_of_ne h with hab | hba
    · rw [max_eq_right hab.le]
      exact le_antisymm ((hMax a b).trans_eq (max_eq_right hab.le))
        (by simpa only [add_comm b a] using hLarge b a hab)
    · rw [max_eq_left hba.le]
      exact le_antisymm ((hMax a b).trans_eq (max_eq_left hba.le)) (hLarge a b hba)
