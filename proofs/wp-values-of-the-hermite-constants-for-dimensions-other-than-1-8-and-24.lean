import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : |basisMatrix.det| = 2 := by
    rw [basisMatrix, Matrix.det_fin_three]
    decide +kernel
  refine ⟨hdet, ?_, by norm_num [latticeNorm], ?_⟩
  · intro u v w h
    have hnonneg : 0 ≤ latticeNorm u v w := by
      unfold latticeNorm
      positivity
    have hne : latticeNorm u v w ≠ 0 := by
      intro hz
      unfold latticeNorm at hz
      have huv : (u + v)^2 = 0 := by
        nlinarith [sq_nonneg (u + v), sq_nonneg (u + w), sq_nonneg (v + w)]
      have huw : (u + w)^2 = 0 := by
        nlinarith [sq_nonneg (u + v), sq_nonneg (u + w), sq_nonneg (v + w)]
      have hvw : (v + w)^2 = 0 := by
        nlinarith [sq_nonneg (u + v), sq_nonneg (u + w), sq_nonneg (v + w)]
      have huv' : u + v = 0 := by simpa using huv
      have huw' : u + w = 0 := by simpa using huw
      have hvw' : v + w = 0 := by simpa using hvw
      omega
    have heven : latticeNorm u v w = 2 * (u^2 + v^2 + w^2 + u*v + u*w + v*w) := by
      unfold latticeNorm
      ring
    omega
  · rw [hdet, Int.cast_ofNat]
    have hpos : 0 < (2 : ℝ) := by norm_num
    apply (div_eq_iff (Real.rpow_pos_of_pos hpos _).ne').2
    rw [← Real.rpow_add hpos, show (1/3 : ℝ) + 2/3 = 1 by norm_num, Real.rpow_one]
