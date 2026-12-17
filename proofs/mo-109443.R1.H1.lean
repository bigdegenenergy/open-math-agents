import OMAReductions.R_mo_109443_R1
import Mathlib.Analysis.SpecialFunctions.Exponential

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_109443

noncomputable section

theorem OMA.solution : OMA.R_mo_109443_R1.H1 := by
  intro n hn z hz r
  let c : ℝ := 1 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2))
  let a : ℂ := -(((n : ℝ) / 2 : ℝ) : ℂ)
  let w : ℂ := -(r : ℂ) ^ 2 / (4 * z)
  have hc : 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * 2) = c := by
    rw [div_mul_eq_div_div_swap]
    norm_num [c]
  have hterm (k : ℕ) : radialTermAbove n 2 z r k =
      ((c : ℂ) * z ^ a) * (w ^ k / (k.factorial : ℂ)) := by
    have ha : ((n : ℝ) + 2 * (k : ℝ)) / 2 = (n : ℝ) / 2 + k := by ring
    have hΓ : Real.Gamma ((n : ℝ) / 2 + k) ≠ 0 := by
      apply (Real.Gamma_pos_of_pos _).ne'
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    have hp : z ^ (-(((n : ℝ) / 2 + k : ℝ) : ℂ)) = z ^ a / z ^ k := by
      push_cast
      rw [neg_add, ← sub_eq_add_neg, Complex.cpow_sub _ _ hz, Complex.cpow_natCast]
      dsimp only [a]
      push_cast
      rfl
    dsimp only [radialTermAbove]
    rw [ha, hc, div_mul_eq_div_div_swap, mul_div_cancel_right₀ _ hΓ, hp]
    push_cast
    dsimp [w]
    simp only [div_pow, mul_pow]
    ring
  simp_rw [hterm]
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp w).mul_left ((c : ℂ) * z ^ a)

end
