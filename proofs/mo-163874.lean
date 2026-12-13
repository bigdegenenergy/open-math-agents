import OMAStatements.S_mo_163874
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OMA.S_mo_163874
open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_163874.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ μ f p B hp hB hbound h2 hpow
    have hp0 : 0 < p := by linarith
    have hd : 0 ≤ p - 2 := sub_nonneg.mpr hp
    have hle : (∫ x, |f x| ^ p ∂μ) ≤ (∫ x, |f x| ^ 2 ∂μ) * B ^ (p - 2) := by
      rw [← integral_mul_const]
      apply integral_mono hpow (h2.mul_const _)
      intro x
      change |f x| ^ p ≤ |f x| ^ 2 * B ^ (p - 2)
      calc
        |f x| ^ p = |f x| ^ 2 * |f x| ^ (p - 2) := by
          rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) hd]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (hbound x) hd) (sq_nonneg _)
    have hn : 0 ≤ (∫ x, |f x| ^ 2 ∂μ) := integral_nonneg fun x => sq_nonneg _
    calc
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) ≤
          ((∫ x, |f x| ^ 2 ∂μ) * B ^ (p - 2)) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
          hle (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hn (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
          ← Real.rpow_mul hn]
        rw [show (p - 2) * (1 / p) = 1 - 2 / p by field_simp <;> ring,
          show (1 / 2 : ℝ) * (2 / p) = 1 / p by ring]
  · intro M C t hM hC ht
    have ht0 : 0 ≤ t := by linarith
    constructor
    · rw [Real.mul_rpow hC (Real.rpow_nonneg ht0 _), ← Real.rpow_mul ht0]
      norm_num <;> ring
    · rw [Real.mul_rpow hC (Real.rpow_nonneg ht0 _), ← Real.rpow_mul ht0]
      norm_num <;> ring
  · have heq (R : ℝ) (hR : 1 ≤ R) :
        (∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2) =
          2 - 2 * R ^ (-(1 / 2 : ℝ)) := by
      calc
        _ = ∫ t in (1 : ℝ)..R, t ^ (-(3 / 2 : ℝ)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hR] at ht
          have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1).trans ht.1
          change (t ^ (-(3 / 4 : ℝ))) ^ 2 = t ^ (-(3 / 2 : ℝ))
          rw [← Real.rpow_two, ← Real.rpow_mul ht0]
          congr 1
          norm_num
        _ = _ := by
          rw [integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
          · rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.one_rpow]
            ring
          · rw [Set.uIcc_of_le hR]
            intro h
            exact (by norm_num : ¬ (1 : ℝ) ≤ 0) h.1
    refine ⟨heq, ?_⟩
    have hlim : Tendsto (fun R : ℝ => 2 - 2 * R ^ (-(1 / 2 : ℝ))) atTop (nhds 2) := by
      have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (h.const_mul (2 : ℝ))
    exact Tendsto.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR => (heq R hR).symm) hlim
