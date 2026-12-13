import OMAStatements.S_mo_325047
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set OMA.S_mo_325047

namespace OMA.P_mo_325047

theorem flux_derivative (p : ℝ) (f₁ f₂ : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : HasDerivAt f₁ (f₂ r) r) :
    HasDerivAt (fun t : ℝ => t ^ p * f₁ t)
      (2 * r ^ p * ((1 / 2 : ℝ) * f₂ r + p / (2 * r) * f₁ r)) r := by
  have hp := Real.hasDerivAt_rpow_const (x := r) (p := p) (Or.inl hr.ne')
  have h : 2 * r ^ p * ((1 / 2 : ℝ) * f₂ r + p / (2 * r) * f₁ r) =
      p * r ^ (p - 1) * f₁ r + r ^ p * f₂ r := by
    rw [Real.rpow_sub_one hr.ne']
    field_simp [hr.ne'] <;> ring
  rw [h]
  exact hp.mul hf

end OMA.P_mo_325047

open OMA.P_mo_325047

theorem OMA.solution : type_of% @OMA.S_mo_325047.main := by
  intro ν
  refine ⟨flux_derivative (1 + 2 * ν), ?_, ?_⟩
  · intro r hr
    have he : -2 * ν - 2 = (-2 * ν - 1) - 1 := by ring
    refine ⟨Real.hasDerivAt_rpow_const (Or.inl hr.ne'), ?_, ?_⟩
    · rw [he]
      simpa only [mul_assoc] using
        (Real.hasDerivAt_rpow_const (x := r) (p := -2 * ν - 1)
          (Or.inl hr.ne')).const_mul (-2 * ν)
    · rw [he, Real.rpow_sub_one hr.ne']
      field_simp [hr.ne']
      <;> ring
  · intro ε R f₁ f₂ g g₁ hε hle hf₁ hf₂ hg hg₁ hdf hdg
    rw [← uIcc_of_le hle] at hf₁ hf₂ hg hg₁
    let p : ℝ := 1 + 2 * ν
    let w : ℝ → ℝ := fun r => r ^ p
    let u : ℝ → ℝ := fun r => w r * f₁ r
    let L : ℝ → ℝ := fun r => (1 / 2 : ℝ) * f₂ r + p / (2 * r) * f₁ r
    let u₁ : ℝ → ℝ := fun r => 2 * w r * L r
    have hpos : ∀ r ∈ uIcc ε R, 0 < r := by
      rw [uIcc_of_le hle]
      exact fun r hr => hε.trans_le hr.1
    have hw : ContinuousOn w (uIcc ε R) :=
      fun r hr => (Real.continuousAt_rpow_const r p (Or.inl (hpos r hr).ne')).continuousWithinAt
    have hu : ContinuousOn u (uIcc ε R) := hw.mul hf₁
    have hden : ContinuousOn (fun r : ℝ => 2 * r) (uIcc ε R) :=
      continuousOn_const.mul continuousOn_id
    have hL : ContinuousOn L (uIcc ε R) :=
      (continuousOn_const.mul hf₂).add
        ((continuousOn_const.div hden (fun r hr => mul_ne_zero two_ne_zero (hpos r hr).ne')).mul hf₁)
    have hu₁ : ContinuousOn u₁ (uIcc ε R) := (continuousOn_const.mul hw).mul hL
    have hdu : ∀ r ∈ Ioo (min ε R) (max ε R), HasDerivAt u (u₁ r) r := by
      rw [min_eq_left hle, max_eq_right hle]
      exact fun r hr => flux_derivative p f₁ f₂ r (hε.trans hr.1) (hdf r hr)
    have hdg' : ∀ r ∈ Ioo (min ε R) (max ε R), HasDerivAt g (g₁ r) r := by
      simpa only [min_eq_left hle, max_eq_right hle] using hdg
    have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      hu hg hdu hdg' hu₁.intervalIntegrable hg₁.intervalIntegrable
    have hadd : (∫ r in ε..R, u₁ r * g r + u r * g₁ r) =
        (∫ r in ε..R, u₁ r * g r) + ∫ r in ε..R, u r * g₁ r :=
      intervalIntegral.integral_add (hu₁.mul hg).intervalIntegrable
        (hu.mul hg₁).intervalIntegrable
    rw [hadd] at hparts
    change (∫ r in ε..R, L r * g r * (2 * w r)) =
      u R * g R - u ε * g ε - ∫ r in ε..R, u r * g₁ r
    rw [show (∫ r in ε..R, L r * g r * (2 * w r)) = ∫ r in ε..R, u₁ r * g r by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp [u₁]
      ring]
    exact eq_sub_iff_add_eq.mpr hparts
