import OMAStatements.S_mo_343816
import Mathlib

open OMA.S_mo_343816

theorem OMA.solution : type_of% @OMA.S_mo_343816.main := by
  refine ⟨⟨(0, 0, 0), ?_⟩, ?_, ?_⟩
  · norm_num [solidCone]
  · rw [convex_iff_add_mem]
    intro p hp q hq a b ha hb hab
    change 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) at hp
    change 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 - Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2) at hq
    change 0 ≤ a * p.2.2 + b * q.2.2 ∧
      a * p.2.2 + b * q.2.2 ≤
        1 - Real.sqrt ((a * p.1 + b * q.1) ^ 2 + (a * p.2.1 + b * q.2.1) ^ 2)
    refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1), ?_⟩
    have ht := norm_add_le (a • (⟨p.1, p.2.1⟩ : ℂ)) (b • (⟨q.1, q.2.1⟩ : ℂ))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb] at ht
    simp only [Complex.norm_eq_sqrt_sq_add_sq, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] at ht
    have hp' := mul_le_mul_of_nonneg_left hp.2 ha
    have hq' := mul_le_mul_of_nonneg_left hq.2 hb
    linarith
  · have hz : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := by fun_prop
    have hr : Continuous (fun p : ℝ × ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)) :=
      Real.continuous_sqrt.comp (by fun_prop)
    have hc : IsClosed solidCone :=
      (isClosed_le continuous_const hz).inter (isClosed_le hz (continuous_const.sub hr))
    have hbox : IsCompact
        (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    refine hbox.of_isClosed_subset hc ?_
    intro p hp
    change 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) at hp
    let r := Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrsq : r ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := Real.sq_sqrt (by positivity)
    have hr1 : r ≤ 1 := by linarith [hp.1, hp.2]
    have hsq : r ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 1 + r by positivity)]
    change (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2.1 ∧ p.2.1 ≤ 1) ∧
      (0 ≤ p.2.2 ∧ p.2.2 ≤ 1)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hp.1, ?_⟩
    · nlinarith [sq_nonneg (p.1 + 1), sq_nonneg p.2.1]
    · nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2.1]
    · nlinarith [sq_nonneg (p.2.1 + 1), sq_nonneg p.1]
    · nlinarith [sq_nonneg (p.2.1 - 1), sq_nonneg p.1]
    · linarith [hp.2]
