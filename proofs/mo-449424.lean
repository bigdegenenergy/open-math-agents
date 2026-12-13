import OMAStatements.S_mo_449424

open OMA.S_mo_449424

theorem OMA.solution : type_of% @OMA.S_mo_449424.main := by
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y a b
    refine ⟨?_, ?_, ?_⟩
    · unfold crossRatio
      congr 1 <;> ac_rfl
    · unfold crossRatio
      rw [dist_comm x a, dist_comm y b, dist_comm x b, dist_comm y a]
      congr 1 <;> ac_rfl
    · simp only [crossRatio, inv_div]
  · intro x y a b z hxb hyb
    have hnz : dist y b * dist x b ≠ 0 :=
      mul_ne_zero (dist_ne_zero.mpr hyb) (dist_ne_zero.mpr hxb)
    unfold crossRatio
    rw [div_mul_div_comm]
    calc
      _ = (dist x a * dist y z) * (dist y b * dist x b) /
          ((dist x z * dist y a) * (dist y b * dist x b)) := by
            congr 1 <;> ac_rfl
      _ = _ := mul_div_mul_right _ _ hnz
  · intro f c hc hf x y a b
    simp only [crossRatio, hf]
    calc
      _ = (dist x a * dist y b) * (c * c) /
          ((dist x b * dist y a) * (c * c)) := by
            congr 1 <;> ac_rfl
      _ = _ := mul_div_mul_right _ _ (mul_ne_zero hc.ne' hc.ne')
