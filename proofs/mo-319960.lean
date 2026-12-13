import OMAStatements.S_mo_319960
import Mathlib.MeasureTheory.Function.L2Space

open OMA.S_mo_319960
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_319960.main := by
  intro X _ μ K f hK hf hKsq hfsq hA hT
  let A (x : X) := ∫ y, (K x y) ^ 2 ∂μ
  let B := ∫ y, (f y) ^ 2 ∂μ
  let T (x : X) := ∫ y, K x y * f y ∂μ
  have hA0 (x : X) : 0 ≤ A x := integral_nonneg fun _ => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hfLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf).2 hfsq
  have hbound (x : X) : T x ^ 2 ≤ A x * B := by
    have hKLp : MemLp (K x) 2 μ :=
      (memLp_two_iff_integrable_sq (hK x)).2 (hKsq x)
    have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa only [ENNReal.ofReal_ofNat] using hKLp)
      (by simpa only [ENNReal.ofReal_ofNat] using hfLp)
    have hNorm : ‖T x‖ ≤ Real.sqrt (A x) * Real.sqrt B := by
      refine (norm_integral_le_integral_norm (μ := μ) fun y => K x y * f y).trans ?_
      simpa only [norm_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs,
        ← Real.sqrt_eq_rpow, A, B] using hHolder
    have hSquare := mul_le_mul hNorm hNorm (norm_nonneg (T x))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt (hA0 x), Real.sq_sqrt hB0,
      Real.norm_eq_abs, sq_abs] at hSquare
    exact hSquare
  have hAB : Integrable (fun x => A x * B) μ := hA.mul_const B
  have hTsq : Integrable (fun x => T x ^ 2) μ :=
    hAB.mono_nonneg (hT.pow 2) (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hbound)
  refine ⟨hTsq, ?_⟩
  change (∫ x, T x ^ 2 ∂μ) ≤ (∫ x, A x ∂μ) * B
  rw [← integral_mul_const]
  exact integral_mono hTsq hAB hbound
