import OMAStatements.S_mo_457718
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open OMA.S_mo_457718
open MeasureTheory

namespace OMA.P_mo_457718

theorem oscillatory (a b : ℝ) (hab : a < b) (m : ℕ) (φ : ℝ → ℂ)
    (hd : ∀ r < m, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv^[r] φ) t)
    (hc : ∀ r ≤ m, ContinuousOn (deriv^[r] φ) (Set.Icc a b))
    (hz : ∀ r < m, deriv^[r] φ a = 0 ∧ deriv^[r] φ b = 0)
    (ω : ℝ) (hw : 0 < ω) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t‖ ≤
      ω⁻¹ ^ m * ∫ t in a..b, ‖deriv^[m] φ t‖ := by
  let A : ℂ := Complex.I * (ω : ℂ)
  let E : ℝ → ℂ := fun t => Complex.exp (A * (t : ℂ))
  let J : ℕ → ℂ := fun r => ∫ t in a..b, E t * deriv^[r] φ t
  have hE (t : ℝ) : HasDerivAt E (A * E t) t := by
    have h := (((hasDerivAt_id (t : ℂ)).const_mul A).cexp).comp_ofReal
    simpa [E, mul_comm] using h
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  have hEn (t : ℝ) : ‖E t‖ = 1 := by
    simpa only [E, A, mul_assoc, ← Complex.ofReal_mul] using
      Complex.norm_exp_I_mul_ofReal (ω * t)
  have hAn : ‖A‖ = ω := by simp [A, norm_mul, abs_of_pos hw]
  have hstep (r : ℕ) (hr : r < m) : ‖J r‖ = ω⁻¹ * ‖J (r + 1)‖ := by
    have hDr (t : ℝ) (ht : t ∈ Set.uIcc a b) :
        HasDerivAt (deriv^[r] φ) (deriv^[r + 1] φ t) t := by
      rw [Function.iterate_succ_apply']
      exact (hd r hr t (by simpa [Set.uIcc_of_le hab.le] using ht)).hasDerivAt
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => hE t) hDr
      ((continuous_const.mul hEc).continuousOn.intervalIntegrable (a := a) (b := b))
      ((hc (r + 1) (by omega)).intervalIntegrable_of_Icc hab.le)
    have hfactor :
        (∫ t in a..b, (A * E t) * deriv^[r] φ t) = A * J r := by
      simp only [mul_assoc, intervalIntegral.integral_const_mul, J]
    rw [hfactor, (hz r hr).1, (hz r hr).2, mul_zero, mul_zero, sub_self, zero_sub] at hparts
    have hn : ‖J (r + 1)‖ = ω * ‖J r‖ := by
      change ‖∫ t in a..b, E t * deriv^[r + 1] φ t‖ = _
      rw [hparts, norm_neg, norm_mul, hAn]
    rw [hn, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  have hprod (r : ℕ) (hr : r ≤ m) : ‖J 0‖ = ω⁻¹ ^ r * ‖J r‖ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ih (by omega), hstep r (by omega), pow_succ, mul_assoc]
  change ‖J 0‖ ≤ _
  rw [hprod m le_rfl]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [J, norm_mul, hEn, one_mul] using
    (intervalIntegral.norm_integral_le_integral_norm (f := fun t => E t * deriv^[m] φ t) hab.le)

end OMA.P_mo_457718

theorem OMA.solution : type_of% @OMA.S_mo_457718.main := by
  constructor
  · intro a b ha hab φ hc hn hpos
    have lower (lam : ℝ) :
        Real.exp (a * Real.sqrt lam) * (∫ t in a..b, φ t) ≤
          ∫ t in a..b, Real.exp (t * Real.sqrt lam) * φ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        ((continuousOn_const.mul hc).intervalIntegrable_of_Icc hab.le)
        (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.mul hc).intervalIntegrable_of_Icc hab.le) ?_
      intro t ht
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.1 (Real.sqrt_nonneg _))) (hn t ht)
    refine ⟨fun lam _ => lower lam, ?_⟩
    intro M
    let P := ∫ t in a..b, φ t
    let x := (|M| + 1) / P
    have hx : 0 ≤ x := div_nonneg (by positivity) hpos.le
    refine ⟨(x / a)^2, sq_nonneg _, lt_of_lt_of_le ?_ (lower _)⟩
    have hxa : a * (x / a) = x := by field_simp
    rw [Real.sqrt_sq (div_nonneg hx ha.le), hxa]
    have hxp : x * P = |M| + 1 := div_mul_cancel₀ _ hpos.ne'
    have hbound := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) hpos.le
    change M < Real.exp x * P
    rw [add_mul, one_mul, hxp] at hbound
    linarith [le_abs_self M]
  · intro a b hab m φ hd hc hz
    have hb := OMA.P_mo_457718.oscillatory a b hab m φ hd hc hz
    refine ⟨hb, ?_⟩
    intro d c ω hm hcp hs
    let K := ∫ t in a..b, ‖deriv^[m] φ t‖
    have hK : 0 ≤ K :=
      intervalIntegral.integral_nonneg hab.le fun _ _ => norm_nonneg _
    have hsum : Summable (fun k : ℕ => ((c ^ 2)⁻¹ * K) * ((k : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left _
    apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((summable_nat_add_iff 1).mpr hsum)
    intro k
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨hw, hW⟩ := hs (k + 1) (by omega)
    refine (hb _ hw).trans ?_
    change (ω (k + 1))⁻¹ ^ m * K ≤ ((c ^ 2)⁻¹ * K) * ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
    have hsq := pow_le_pow_left₀ (mul_nonneg hcp.le hk.le) hW 2
    have hi := one_div_le_one_div_of_le
      (show 0 < (c * ((k + 1 : ℕ) : ℝ)) ^ 2 by positivity) hsq
    simp only [one_div] at hi
    calc
      _ = ((ω (k + 1) ^ d) ^ 2)⁻¹ * K := by
        rw [hm, Nat.mul_comm, pow_mul]
        simp only [inv_pow]
      _ ≤ ((c * ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ * K :=
        mul_le_mul_of_nonneg_right hi hK
      _ = _ := by rw [mul_pow, mul_inv]; ring
