import OMAStatements.S_mo_100223

open OMA.S_mo_100223

namespace OMA.P_mo_100223

lemma cos_bound (j : ℕ) (x : ℝ) : |iteratedDeriv j Real.cos x| ≤ 1 := by
  have h : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
  rcases h with h | h
  · rw [h, Real.iteratedDeriv_even_cos]
    simpa [Pi.mul_apply, Pi.pow_apply, abs_mul, abs_pow] using Real.abs_cos_le_one (x := x)
  · rw [h, Real.iteratedDeriv_odd_cos]
    simpa [Pi.mul_apply, Pi.pow_apply, abs_mul, abs_pow] using Real.abs_sin_le_one (x := x)

end OMA.P_mo_100223

open OMA.P_mo_100223

theorem OMA.solution : type_of% @OMA.S_mo_100223.main := by
  rintro ⟨q, ⟨K, C, hC⟩, h⟩
  obtain ⟨D, hD⟩ := h (2 * (K + 1))
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (|D| * |C|))
  let a : ℝ := (n : ℝ) * (2 * Real.pi)
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hna : (n : ℝ) ≤ a := by
    dsimp [a]
    calc
      (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (by positivity)
  have ha1 : 1 ≤ a := (le_of_lt hn1).trans hna
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hbig : |D| * |C| < a := (lt_of_le_of_lt (le_max_right _ _) hn).trans_le hna
  let f : V := ⟨fun t => Real.cos (a * t), by
    constructor
    · fun_prop
    · intro t
      change Real.cos (a * (t + 1)) = Real.cos (a * t)
      rw [mul_add, mul_one]
      exact Real.cos_add_nat_mul_two_pi (a * t) n⟩
  have hd (j : ℕ) (t : ℝ) :
      iteratedDeriv j (f : ℝ → ℝ) t = a ^ j * iteratedDeriv j Real.cos (a * t) := by
    change iteratedDeriv j (fun x => Real.cos (a * x)) t = _
    rw [iteratedDeriv_comp_const_mul Real.contDiff_cos a]
  have hb : q f ≤ |C| * a ^ K := by
    apply le_trans (hC f (a ^ K) ?_)
    · exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    · intro j hj t
      rw [hd, abs_mul, abs_of_nonneg (pow_nonneg ha0.le _)]
      calc
        a ^ j * |iteratedDeriv j Real.cos (a * t)| ≤ a ^ j * 1 :=
          mul_le_mul_of_nonneg_left (cos_bound _ _) (pow_nonneg ha0.le _)
        _ ≤ a ^ K := by rw [mul_one]; exact pow_le_pow_right₀ ha1 hj
  have he : |iteratedDeriv (2 * (K + 1)) (f : ℝ → ℝ) 0| = a ^ (2 * (K + 1)) := by
    rw [hd, Real.iteratedDeriv_even_cos]
    simp [Pi.mul_apply, Pi.pow_apply, abs_mul, abs_pow, abs_of_nonneg ha0.le]
  have hc : a ^ (2 * (K + 1)) ≤ |D| * (|C| * a ^ K) := by
    rw [← he]
    calc
      _ ≤ D * q f := hD f 0
      _ ≤ |D| * q f := mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (abs_nonneg D)
  have hp := (pow_le_pow_right₀ ha1 (show K + 1 ≤ 2 * (K + 1) by omega)).trans hc
  have hp' : a * a ^ K ≤ (|D| * |C|) * a ^ K := by
    calc
      a * a ^ K = a ^ (K + 1) := by rw [pow_succ, mul_comm]
      _ ≤ |D| * (|C| * a ^ K) := hp
      _ = _ := by ring
  have hk : 0 < a ^ K := pow_pos ha0 _
  exact (not_le_of_gt hbig) (le_of_mul_le_mul_right hp' hk)
