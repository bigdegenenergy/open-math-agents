import OMAStatements.S_mo_333531

open OMA.S_mo_333531

theorem OMA.solution : type_of% @OMA.S_mo_333531.main := by
  constructor
  · intro E _ _ x
    refine ⟨?_, ?_⟩
    · simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    · constructor
      · intro h
        have hinner : innerSL ℝ x = 0 :=
          (smul_eq_zero.mp h).resolve_left (by norm_num)
        have hself := congrArg (fun f : E →L[ℝ] ℝ => f x) hinner
        exact (inner_self_eq_zero (𝕜 := ℝ)).mp
          (by simpa only [innerSL_apply_apply, ContinuousLinearMap.zero_apply] using hself)
      · rintro rfl
        simp
  · intro M E _ _ _ _ μ μ' p hμ
    refine ⟨?_, ?_⟩
    · simpa only [two_smul] using hμ.norm_sq
    · intro hp
      rw [hμ.norm_sq.fderiv, hp]
      simp
