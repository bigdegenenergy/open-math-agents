import OMAStatements.S_mo_185406
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

-- Credit: @bigdegenenergy

namespace OMA.P_mo_185406

open Real

lemma key (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (n : ℕ) (hn : 0 < n) :
    OMA.S_mo_185406.coeff g n =
      (deriv g π * cos (n * π) - deriv g 0) / (n : ℝ) ^ 2
        - (∫ x in (0 : ℝ)..π, deriv (deriv g) x * cos (n * x)) / (n : ℝ) ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have h1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hd2 : Differentiable ℝ (deriv g) := h1.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv g)) := h1.continuous_deriv (by norm_num)
  have hc0 : Continuous g := hd1.continuous
  set F : ℝ → ℝ := fun x => g x * sin (n * x) / n + deriv g x * cos (n * x) / (n : ℝ) ^ 2
  have hF : ∀ x, HasDerivAt F (g x * cos (n * x) + deriv (deriv g) x * cos (n * x) / (n : ℝ) ^ 2) x := by
    intro x
    have hlin : HasDerivAt (fun x : ℝ => (n : ℝ) * x) ((n : ℝ) * 1) x :=
      (hasDerivAt_id x).const_mul (n : ℝ)
    have hs := hlin.sin
    have hc := hlin.cos
    have := (((hd1 x).hasDerivAt.mul hs).div_const (n : ℝ)).add
      (((hd2 x).hasDerivAt.mul hc).div_const ((n : ℝ) ^ 2))
    refine this.congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun x => g x * cos (n * x) + deriv (deriv g) x * cos (n * x) / (n : ℝ) ^ 2)
      MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hint
  rw [intervalIntegral.integral_add, intervalIntegral.integral_div] at hFTC
  · unfold OMA.S_mo_185406.coeff
    have hs1 : sin (n * π) = 0 := Real.sin_nat_mul_pi n
    simp only [F, hs1, mul_zero, zero_div, zero_add, MulZeroClass.mul_zero, Real.sin_zero,
      Real.cos_zero, mul_one] at hFTC
    rw [eq_sub_iff_add_eq] at *
    linear_combination hFTC
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

lemma coeff_id (n : ℕ) (hn : 0 < n) :
    OMA.S_mo_185406.coeff (fun x => x) n = (cos (n * π) - 1) / (n : ℝ) ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set F : ℝ → ℝ := fun x => x * sin (n * x) / n + cos (n * x) / (n : ℝ) ^ 2
  have hF : ∀ x, HasDerivAt F (x * cos (n * x)) x := by
    intro x
    have hlin : HasDerivAt (fun x : ℝ => (n : ℝ) * x) ((n : ℝ) * 1) x :=
      (hasDerivAt_id x).const_mul (n : ℝ)
    have hs := hlin.sin
    have hc := hlin.cos
    have := (((hasDerivAt_id x).mul hs).div_const (n : ℝ)).add (hc.div_const ((n : ℝ) ^ 2))
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x * cos (n * x)) MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hint
  unfold OMA.S_mo_185406.coeff
  rw [hFTC]
  have hs1 : sin (n * π) = 0 := Real.sin_nat_mul_pi n
  simp only [F, hs1, mul_zero, zero_div, zero_add, Real.cos_zero]
  ring

end OMA.P_mo_185406

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_185406.main := by
  rintro ⟨g, hg, hc⟩
  have h1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hc2 : Continuous (deriv (deriv g)) := h1.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_bound_of_continuousOn
    hc2.continuousOn
  set K : ℝ := |deriv g π| + |deriv g 0| + M * π
  set n : ℕ := 2 * ⌈K⌉₊ + 1 with hndef
  have hn : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcos : cos (n * π) = -1 := by
    rw [Real.cos_nat_mul_pi, hndef, pow_succ, pow_mul]; norm_num
  have h := hc n hn
  rw [OMA.P_mo_185406.key g hg n hn, OMA.P_mo_185406.coeff_id n hn, hcos] at h
  set I := ∫ x in (0 : ℝ)..π, deriv (deriv g) x * cos (n * x)
  have hI : ‖I‖ ≤ M * |π - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le Real.pi_pos.le] at hx
    have := hM x ⟨hx.1.le, hx.2⟩
    rw [norm_mul]
    have hc1 : ‖cos (n * x)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
    have h0 : 0 ≤ ‖deriv (deriv g) x‖ := norm_nonneg _
    nlinarith [norm_nonneg (cos (n * x))]
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hI
  have heq : deriv g π * (-1) - deriv g 0 - I = (n : ℝ) * (-1 - 1) := by
    field_simp at h
    linear_combination h
  have hK : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have hncast : (n : ℝ) = 2 * (⌈K⌉₊ : ℝ) + 1 := by rw [hndef]; push_cast; ring
  have hKdef : K = |deriv g π| + |deriv g 0| + M * π := rfl
  have := le_abs_self I
  have := le_abs_self (deriv g π)
  have := le_abs_self (deriv g 0)
  have := neg_abs_le I
  have hc0 : (0 : ℝ) ≤ (⌈K⌉₊ : ℝ) := Nat.cast_nonneg _
  linarith
