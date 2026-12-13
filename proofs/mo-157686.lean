import OMAStatements.S_mo_157686
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open OMA.S_mo_157686
open MeasureTheory Set

namespace OMA.P_mo_157686

lemma singular : ¬ IntegrableOn (fun x : ℝ => Real.exp (-x) / x) (Ioi 0) := by
  intro h
  have hsmall := h.mono_set (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hx => hx.1)
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 1) := by
    apply (hsmall.const_mul (Real.exp 1)).mono' measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hle : 1 ≤ Real.exp (1 + -x) := by
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hx.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx.1.le), ← one_div,
      ← mul_div_assoc, ← Real.exp_add]
    exact div_le_div_of_nonneg_right hle hx.1.le
  have hp : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) := by
    simpa only [Real.rpow_neg_one] using hinv
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hp)

noncomputable def moment (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * (a * Real.exp (-a * x))

lemma integral_moment (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), moment a n x) = (n.factorial : ℝ) / a ^ n := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (n : ℝ) + 1 by positivity) ha
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ,
    Real.rpow_natCast] at h
  simp only [Real.rpow_natCast] at h
  calc
    (∫ x in Ioi (0 : ℝ), moment a n x) =
        a * (∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(a * x))) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ (fun x => ?_)
      simp only [moment, neg_mul]
      ring
    _ = (n.factorial : ℝ) / a ^ n := by
      rw [h, pow_succ, div_pow, one_pow]
      field_simp

lemma integrable_moment (a : ℝ) (ha : 0 < a) (n : ℕ) :
    IntegrableOn (moment a n) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_moment a ha]
  positivity

lemma centered (a : ℝ) (x : ℝ) :
    (x - 1 / a) ^ 2 * (a * Real.exp (-a * x)) =
      moment a 2 x - (2 * (1 / a)) * moment a 1 x + (1 / a) ^ 2 * moment a 0 x := by
  simp only [moment, pow_zero, pow_one, one_mul]
  ring

end OMA.P_mo_157686

open OMA.P_mo_157686

theorem OMA.solution : type_of% @OMA.S_mo_157686.main := by
  refine ⟨singular, fun a ha => ?_⟩
  have h0 : IntegrableOn (fun x => moment a 0 x) (Ioi 0) := integrable_moment a ha 0
  have h1 : IntegrableOn (fun x => moment a 1 x) (Ioi 0) := integrable_moment a ha 1
  have h2 := integrable_moment a ha 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [moment] using h0
  · simpa [moment] using integral_moment a ha 0
  · simpa [moment] using h1
  · simpa [moment] using integral_moment a ha 1
  · simp_rw [centered]
    exact (h2.sub (h1.const_mul _)).add (h0.const_mul _)
  · simp_rw [centered]
    have hfirst : IntegrableOn (fun x => (2 * (1 / a)) * moment a 1 x) (Ioi 0) :=
      h1.const_mul _
    have hlast : IntegrableOn (fun x => (1 / a) ^ 2 * moment a 0 x) (Ioi 0) :=
      h0.const_mul _
    have hdiff : IntegrableOn
        (fun x => moment a 2 x - (2 * (1 / a)) * moment a 1 x) (Ioi 0) :=
      h2.sub hfirst
    rw [integral_add hdiff hlast, integral_sub h2 hfirst, integral_const_mul, integral_const_mul,
      integral_moment a ha 2, integral_moment a ha 1, integral_moment a ha 0]
    norm_num [Nat.factorial]
    field_simp
    <;> ring
