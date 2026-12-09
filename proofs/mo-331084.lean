import OMAStatements.S_mo_331084

open OMA.S_mo_331084

theorem OMA.solution : type_of% @OMA.S_mo_331084.main := by
  have hno : ∀ x ∈ jCoset, x ^ 2 ≠ 1 := by
    intro x hx he
    change x.re = 0 ∧ x.imI = 0 ∧ (x.imJ ≠ 0 ∨ x.imK ≠ 0) at hx
    have hr := congrArg (fun q : Quaternion ℝ => q.re) he
    change (x ^ 2).re = (1 : Quaternion ℝ).re at hr
    rw [pow_two, Quaternion.re_mul, Quaternion.re_one, hx.1, hx.2.1] at hr
    nlinarith [sq_nonneg x.imJ, sq_nonneg x.imK]
  refine ⟨?_, ?_, hno, ?_⟩
  · change (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ ((1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0)
    norm_num
  · rw [pow_two]
    apply Quaternion.ext <;>
      norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, Quaternion.re_one, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one]
  · rintro ⟨s, hs⟩
    apply hno _ hs
    have hg : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
    have hu : (s (Multiplicative.ofAdd 1)) ^ 2 = 1 := by
      rw [← map_pow, hg, map_one]
    exact congrArg (fun u : (Quaternion ℝ)ˣ => (u : Quaternion ℝ)) hu
