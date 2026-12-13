import OMAStatements.S_mo_478132
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

open OMA.S_mo_478132
open Filter Topology

namespace OMA.P_mo_478132

lemma ratio_limit (a : ℕ → ℝ) (hnonneg : ∀ d, 0 ≤ a d)
    (hbound : ∀ d : ℕ, 1 ≤ d → a d ≤ (3 * (d : ℝ)) ^ (4 * d)) :
    Tendsto (fun d : ℕ => a d / (3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall ?_) ?_
  · intro d
    exact div_nonneg (hnonneg d) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdpos : (0 : ℝ) < d := by linarith
    have hbase : (1 : ℝ) ≤ 3 * d := by linarith
    have hsq : d ≤ d ^ 2 := by
      simpa using (pow_le_pow_right₀ hd (show 1 ≤ (2 : ℕ) by decide))
    have hcube : d ≤ d ^ 3 := by
      simpa using (pow_le_pow_right₀ hd (show 1 ≤ (3 : ℕ) by decide))
    have hexp : 4 * d + 1 ≤ 3 * d ^ 3 + 3 * d ^ 2 := by omega
    have hpow := pow_le_pow_right₀ hbase hexp
    apply (div_le_div_iff₀ (by positivity) hdpos).2
    calc
      a d * (d : ℝ) ≤ (3 * (d : ℝ)) ^ (4 * d) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right (hbound d hd) hdpos.le
      _ ≤ (3 * (d : ℝ)) ^ (4 * d) * (3 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3 * (d : ℝ)) ^ (4 * d + 1) := (pow_succ _ _).symm
      _ ≤ 1 * (3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) := by
        simpa only [one_mul] using hpow

end OMA.P_mo_478132

open OMA.P_mo_478132

theorem OMA.solution : type_of% @OMA.S_mo_478132.main := by
  constructor
  · apply ratio_limit
    · intro d
      positivity
    · intro d hd
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hc := Fintype.card_le_of_surjective (Nat.Partition.ofComposition d)
        Nat.Partition.ofComposition_surj
      rw [composition_card] at hc
      calc
        (Fintype.card (Nat.Partition d) : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
          exact_mod_cast hc
        _ ≤ (3 * (d : ℝ)) ^ (d - 1) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) _
        _ ≤ (3 * (d : ℝ)) ^ (4 * d) :=
          pow_le_pow_right₀ (by linarith) (by omega)
  · apply ratio_limit
    · intro d
      positivity
    · intro d hd
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hdpos : (0 : ℝ) < d := by linarith
      have hs : Real.sqrt (2 * (d : ℝ) / 3) ≤ (d : ℝ) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨hdpos.le, ?_⟩
        nlinarith [mul_nonneg hdpos.le (sub_nonneg.mpr hdR)]
      have harg : Real.pi * Real.sqrt (2 * (d : ℝ) / 3) ≤ 4 * (d : ℝ) :=
        mul_le_mul Real.pi_lt_four.le hs (Real.sqrt_nonneg _) (by norm_num)
      have hden : (1 : ℝ) ≤ 4 * (d : ℝ) * Real.sqrt 3 := by
        have hroot : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
        nlinarith [mul_nonneg (sub_nonneg.mpr hdR) (sub_nonneg.mpr hroot)]
      calc
        _ ≤ 1 * Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 hden) (by positivity)
        _ ≤ Real.exp (4 * (d : ℝ)) := by
          rw [one_mul]
          exact Real.exp_le_exp.mpr harg
        _ = Real.exp 1 ^ (4 * d) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_one] using
            Real.exp_nat_mul 1 (4 * d)
        _ ≤ (3 * (d : ℝ)) ^ (4 * d) :=
          pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_three]) _
