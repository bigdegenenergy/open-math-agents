import OMAStatements.S_oeis_a001250
import Mathlib.Tactic

open OMA.S_oeis_a001250
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a001250.main := by
  rintro ⟨T, Q, h, hg⟩
  have hc : constantCoeff generating = 1 := by
    norm_num [generating, count]
  have hcg : coeff 1 generating = 1 := by
    norm_num [generating, count]
  have htwo : constantCoeff (2 : Series) = 2 := by
    rw [show (2 : Series) = 1 + 1 by norm_num]
    simp
    norm_num
  have hd : constantCoeff (denominator Q 0) = -2 := by
    norm_num [denominator, numerator, htwo]
  have ht : constantCoeff (T 0) = 1 := by
    have e := congrArg (constantCoeff (R := ℚ)) hg
    norm_num [hc, htwo] at e
    linarith
  have hn : coeff 1 (numerator 0 * Q 1) = 0 := by
    simp [numerator, coeff_one_mul]
  have hz := congrArg (coeff (R := ℚ) 1) (h 0)
  rw [map_neg, hn] at hz
  simp only [coeff_one_mul, map_sub, map_one, map_neg, coeff_one, Nat.one_ne_zero,
    if_false, sub_zero, hd, ht, sub_self, mul_zero, add_zero] at hz
  rw [two_mul] at hg
  have he := congrArg (coeff (R := ℚ) 1) hg
  norm_num [coeff_one_mul, hc, hcg] at he
  linarith
