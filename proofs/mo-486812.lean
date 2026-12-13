import OMAStatements.S_mo_486812
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_486812
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_486812.main := by
  intro L μ f u u' u'' hL hμ hcont hu hu' h0 hEnd hEq
  have hle : (0 : ℝ) ≤ L := hL.le
  have hc : ContinuousOn u (Icc 0 L) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hc' : ContinuousOn u' (Icc 0 L) :=
    fun x hx => (hu' x hx).continuousAt.continuousWithinAt
  have hparts :
      (∫ x in (0 : ℝ)..L, u x * u'' x) = -(∫ x in (0 : ℝ)..L, u' x ^ 2) := by
    have hd : ∀ x ∈ Ioo (min (0 : ℝ) L) (max 0 L), HasDerivAt u (u' x) x := by
      rw [min_eq_left hle, max_eq_right hle]
      exact fun x hx => hu x ⟨hx.1.le, hx.2.le⟩
    have hd' : ∀ x ∈ Ioo (min (0 : ℝ) L) (max 0 L), HasDerivAt u' (u'' x) x := by
      rw [min_eq_left hle, max_eq_right hle]
      exact fun x hx => hu' x ⟨hx.1.le, hx.2.le⟩
    have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := u) (v := u') (u' := u') (v' := u'')
      (by simpa only [uIcc_of_le hle] using hc)
      (by simpa only [uIcc_of_le hle] using hc')
      hd hd' (hc'.intervalIntegrable_of_Icc hle) (hcont.intervalIntegrable_of_Icc hle)
    simpa only [h0, hEnd, zero_mul, sub_zero, zero_sub, pow_two] using hp
  let A := ∫ x in (0 : ℝ)..L, u'' x ^ 2
  let B := ∫ x in (0 : ℝ)..L, u' x ^ 2
  let C := ∫ x in (0 : ℝ)..L, u x ^ 2
  let F := ∫ x in (0 : ℝ)..L, f x ^ 2
  have hA : IntervalIntegrable (fun x => u'' x ^ 2) volume 0 L :=
    (hcont.pow 2).intervalIntegrable_of_Icc hle
  have hC : IntervalIntegrable (fun x => μ ^ 2 * u x ^ 2) volume 0 L :=
    (continuousOn_const.mul (hc.pow 2)).intervalIntegrable_of_Icc hle
  have hCross : IntervalIntegrable (fun x => (-2 * μ) * (u x * u'' x)) volume 0 L :=
    (continuousOn_const.mul (hc.mul hcont)).intervalIntegrable_of_Icc hle
  have henergy : A + 2 * μ * B + μ ^ 2 * C = F := by
    symm
    calc
      F = ∫ x in (0 : ℝ)..L, (u'' x ^ 2 + μ ^ 2 * u x ^ 2) +
          (-2 * μ) * (u x * u'' x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hle] at hx
        change f x ^ 2 = (u'' x ^ 2 + μ ^ 2 * u x ^ 2) + (-2 * μ) * (u x * u'' x)
        rw [← hEq x hx]
        ring
      _ = A + 2 * μ * B + μ ^ 2 * C := by
        rw [intervalIntegral.integral_add (hA.add hC) hCross,
          intervalIntegral.integral_add hA hC, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hparts]
        change A + μ ^ 2 * C + (-2 * μ) * (-B) = _
        ring
  have hAn : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hle (fun x => sq_nonneg (u'' x))
  have hBn : 0 ≤ B := intervalIntegral.integral_nonneg_of_forall hle (fun x => sq_nonneg (u' x))
  have hCn : 0 ≤ C := intervalIntegral.integral_nonneg_of_forall hle (fun x => sq_nonneg (u x))
  have hpos : 0 < 2 * μ := mul_pos (by norm_num) hμ
  have hsq : 0 < μ ^ 2 := pow_pos hμ 2
  have hBn' := mul_nonneg hpos.le hBn
  have hCn' := mul_nonneg hsq.le hCn
  have hAf : A ≤ F := by linarith
  have hBf : B ≤ F / (2 * μ) := by
    apply (le_div_iff₀ hpos).2
    rw [mul_comm B]
    linarith
  have hCf : C ≤ F / μ ^ 2 := by
    apply (le_div_iff₀ hsq).2
    rw [mul_comm C]
    linarith
  refine ⟨henergy, ?_⟩
  change A + B + C ≤ (1 + 1 / (2 * μ) + 1 / μ ^ 2) * F
  calc
    A + B + C ≤ F + F / (2 * μ) + F / μ ^ 2 := add_le_add (add_le_add hAf hBf) hCf
    _ = (1 + 1 / (2 * μ) + 1 / μ ^ 2) * F := by
      simp only [div_eq_mul_inv]
      ring
