import OMAStatements.S_mo_251256
import Mathlib.Analysis.PSeries

open OMA.S_mo_251256

theorem OMA.solution : type_of% @OMA.S_mo_251256.main := by
  intro d c lam s hd hc hgrowth hs
  have hdpos : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hspos : 0 < s.re := (div_pos hdpos (by norm_num)).trans hs
  have hp : (2 / (d : ℝ)) * (-s.re) < -1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdpos]
    linarith
  have hseries : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (2 / (d : ℝ) * (-s.re))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  have hmajor := hseries.mul_left (c ^ (-s.re))
  have habs : Summable (fun n : ℕ => ‖(lam n : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hmajor
    intro n
    have hbase : 0 < (n : ℝ) + 1 := by positivity
    have hpow := Real.rpow_pos_of_pos hbase (2 / (d : ℝ))
    have hlower := mul_pos hc hpow
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hlower.trans_le (hgrowth n)),
      Complex.neg_re]
    calc
      lam n ^ (-s.re) ≤ (c * ((n : ℝ) + 1) ^ (2 / (d : ℝ))) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos hlower (hgrowth n) (neg_nonpos.mpr hspos.le)
      _ = _ := by rw [Real.mul_rpow hc.le hpow.le, ← Real.rpow_mul hbase.le]
  exact ⟨habs, habs.of_norm⟩
