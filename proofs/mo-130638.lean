import OMAStatements.S_mo_130638

open OMA.S_mo_130638

namespace OMA.P_mo_130638

lemma centered (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    0 ≤ (agm β n).1 ∧ 0 ≤ (agm β n).2 ∧
    (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
    (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2 := by
  induction n with
  | zero => simpa [agm, magm] using hβ
  | succ n ih =>
    rcases ih with ⟨hx, hy, hξ, hη⟩
    have hxy := mul_nonneg hx hy
    have hs :
        Real.sqrt (((magm β n).1 - (magm β n).2.2) *
          ((magm β n).2.1 - (magm β n).2.2)) =
          2 ^ n * ((agm β n).1 * (agm β n).2) := by
      rw [hξ, hη]
      rw [show (2 : ℝ) ^ n * (agm β n).1 ^ 2 *
          (2 ^ n * (agm β n).2 ^ 2) =
          (2 ^ n * ((agm β n).1 * (agm β n).2)) ^ 2 by ring]
      exact Real.sqrt_sq (mul_nonneg (by positivity) hxy)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact div_nonneg (add_nonneg hx hy) (by norm_num)
    · exact Real.sqrt_nonneg _
    · simp only [agm, magm, hs, pow_succ (2 : ℝ) n]
      linear_combination hξ / 2 + hη / 2
    · simp only [agm, magm, hs, pow_succ (2 : ℝ) n, Real.sq_sqrt hxy]
      ring

end OMA.P_mo_130638

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  have hβ₀ : 0 ≤ β := by linarith
  induction n with
  | zero => simp [magm]
  | succ n ih =>
    obtain ⟨_, _, hξ, hη⟩ := OMA.P_mo_130638.centered β hβ₀ n
    simp only [Finset.sum_range_succ, magm]
    linear_combination ih - hξ / 2 + hη / 2
