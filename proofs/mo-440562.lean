import OMAStatements.S_mo_440562

open MeasureTheory
open OMA.S_mo_440562

namespace OMA.P_mo_440562

theorem gaussianKL_eq (m₁ m₂ v : ℝ) (hv : 0 < v) :
    gaussianKL m₁ m₂ v = (m₁ - m₂) ^ 2 / (2 * v) := by
  let a : ℝ := 1 / (2 * v)
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi * v)
  let d : ℝ := m₁ - m₂
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let f : ℝ → ℝ := fun x => Real.exp (-a * x ^ 2)
  let g : ℝ → ℝ := fun x => x * f x
  have hf : Integrable f := integrable_exp_neg_mul_sq ha
  have hg : Integrable g := integrable_mul_exp_neg_mul_sq ha
  have hodd (x : ℝ) : g (-x) = -g x := by
    simp [g, f, neg_sq, neg_mul]
  have hg_zero : (∫ x, g x) = 0 := by
    have h := integral_neg_eq_self g (volume : Measure ℝ)
    simp_rw [hodd] at h
    rw [integral_neg] at h
    linarith
  have hnorm : c * (∫ x, f x) = 1 := by
    change c * (∫ x : ℝ, Real.exp (-a * x ^ 2)) = 1
    rw [integral_gaussian]
    have harg : Real.pi / a = 2 * Real.pi * v := by
      simp only [a, one_div, div_inv_eq_mul]
      ring
    rw [harg]
    unfold c
    rw [one_div, inv_mul_cancel₀ (by positivity)]
  have hdensity (x m : ℝ) :
      gaussPDF m v x = c * Real.exp (-a * (x - m) ^ 2) := by
    unfold gaussPDF c a
    congr 2
    ring
  calc
    gaussianKL m₁ m₂ v =
        ∫ x : ℝ, gaussPDF m₁ v (x + m₁) *
          Real.log (gaussPDF m₁ v (x + m₁) / gaussPDF m₂ v (x + m₁)) :=
      (integral_add_right_eq_self
        (fun x => gaussPDF m₁ v x * Real.log (gaussPDF m₁ v x / gaussPDF m₂ v x))
        m₁ (μ := volume)).symm
    _ = ∫ x : ℝ, (c * (2 * a * d)) * g x + (c * (a * d ^ 2)) * f x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hdensity, mul_div_mul_left _ _ hc.ne', ← Real.exp_sub, Real.log_exp,
        add_sub_cancel_right]
      rw [show x + m₁ - m₂ = x + d by dsimp [d]; ring]
      change c * f x * (-a * x ^ 2 - -a * (x + d) ^ 2) =
        (c * (2 * a * d)) * (x * f x) + (c * (a * d ^ 2)) * f x
      ring
    _ = (m₁ - m₂) ^ 2 / (2 * v) := by
      rw [integral_add (hg.const_mul _) (hf.const_mul _), integral_const_mul,
        integral_const_mul, hg_zero, mul_zero, zero_add]
      calc
        c * (a * d ^ 2) * (∫ x, f x) = (a * d ^ 2) * (c * (∫ x, f x)) := by ring
        _ = (m₁ - m₂) ^ 2 / (2 * v) := by rw [hnorm, mul_one]; unfold a d; ring

end OMA.P_mo_440562

theorem OMA.solution : type_of% @OMA.S_mo_440562.main := by
  constructor
  · exact OMA.P_mo_440562.gaussianKL_eq
  · intro N x b₁ b₂ σ dt hdt hσ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hk := hσ k
    rw [OMA.P_mo_440562.gaussianKL_eq _ _ _ (by positivity)]
    field_simp
    <;> ring
