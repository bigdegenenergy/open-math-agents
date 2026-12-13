import OMAStatements.S_mo_405376

open OMA.S_mo_405376

namespace OMA.P_mo_405376

lemma term_bound {p : ℕ} (hp : p.Prime) (j : ℕ) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ArithmeticFunction.vonMangoldt (p ^ (j + 3)) /
      (((p ^ (j + 3) : ℕ) : ℝ) ^ σ * Real.log ((p ^ (j + 3) : ℕ) : ℝ)) ≤
      (p : ℝ) ^ (-(3 / 2) : ℝ) * ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ j := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow : (1 : ℝ) < ((p ^ (j + 3) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact one_lt_pow₀ hp1 (by omega)
  have hlog := Real.log_pos hpow
  calc
    _ = (ArithmeticFunction.vonMangoldt (p ^ (j + 3)) /
          Real.log ((p ^ (j + 3) : ℕ) : ℝ)) /
          ((p ^ (j + 3) : ℕ) : ℝ) ^ σ := div_mul_eq_div_div_swap _ _ _
    _ ≤ 1 / ((p ^ (j + 3) : ℕ) : ℝ) ^ σ :=
      div_le_div_of_nonneg_right
        ((div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log)
        (by positivity)
    _ = (p : ℝ) ^ ((↑(j + 3) : ℝ) * -σ) := by
      rw [one_div, ← Real.rpow_neg (by positivity), Nat.cast_pow,
        Real.rpow_natCast_mul hp0.le]
    _ ≤ (p : ℝ) ^ ((↑(j + 3) : ℝ) * (-(1 / 2))) :=
      Real.rpow_le_rpow_of_exponent_le hp1.le
        (mul_le_mul_of_nonneg_left (neg_le_neg hσ) (by positivity))
    _ = (p : ℝ) ^ (-(3 / 2) : ℝ) * ((p : ℝ) ^ (-(1 / 2) : ℝ)) ^ j := by
      have hexp : (↑(j + 3) : ℝ) * (-(1 / 2)) = -(3 / 2) + (-(1 / 2)) * (j : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add hp0, Real.rpow_mul_natCast hp0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)) _) (by positivity)

end OMA.P_mo_405376

theorem OMA.solution : type_of% @OMA.S_mo_405376.main := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2) : ℝ)
  let G : ℝ := ∑' j : ℕ, r ^ j
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hG : 0 ≤ G := tsum_nonneg fun _ => pow_nonneg hr0 _
  let f : ℕ → ℝ := fun p => (p : ℝ) ^ (-(3 / 2) : ℝ)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨(∑' p, f p * G), ?_⟩
  intro σ hσ N M
  refine (Finset.sum_le_sum (g := fun p => f p * G) ?_).trans ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [Finset.sum_Ico_eq_sum_range]
    calc
      _ ≤ ∑ j ∈ Finset.range (M - 3), f p * r ^ j :=
        Finset.sum_le_sum fun j _ => by
          simpa only [Nat.add_comm 3 j] using OMA.P_mo_405376.term_bound hp' j hσ
      _ = f p * ∑ j ∈ Finset.range (M - 3), r ^ j := by rw [Finset.mul_sum]
      _ ≤ f p * G := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr0 j))
        (by dsimp [f]; positivity)
  · exact (hf.mul_right G).sum_le_tsum _ (fun p _ => mul_nonneg (by dsimp [f]; positivity) hG)
