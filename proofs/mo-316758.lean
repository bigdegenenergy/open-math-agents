import OMAStatements.S_mo_316758

open OMA.S_mo_316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B _ _ hA hB i
  rw [Polynomial.coeff_mul]
  have hnonneg (p : ℕ × ℕ) : 0 ≤ A.coeff p.1 * B.coeff p.2 :=
    mul_nonneg (hA p.1) (hB p.2)
  refine ⟨Finset.sum_nonneg (fun p _ => hnonneg p), ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg (fun p _ => hnonneg p)]
  constructor
  · rintro ⟨⟨j, k⟩, hmem, hpos⟩
    exact ⟨j, k, Finset.HasAntidiagonal.mem_antidiagonal.mp hmem,
      pos_of_mul_pos_left hpos (hB k), pos_of_mul_pos_right hpos (hA j)⟩
  · rintro ⟨j, k, hsum, hj, hk⟩
    exact ⟨(j, k), Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum, mul_pos hj hk⟩
