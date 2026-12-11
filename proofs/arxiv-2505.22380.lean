import OMAStatements.S_arxiv_2505_22380

open OMA.S_arxiv_2505_22380
open Filter
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_22380.main := by
  have h27 : (27 : ℝ≥0) ≠ 0 := by norm_num
  suffices h : Tendsto (fun n : ℕ ↦ ‖periodCoeff n.succ‖ / ‖periodCoeff n‖)
      atTop (𝓝 (27 : ℝ)) by
    have hr := FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto
      ℂ periodCoeff h27 (by simpa using h)
    rw [hr, ENNReal.coe_inv h27, one_div]
    rfl
  let q (a : ℝ) (n : ℕ) := (a + 3 * (n : ℝ)) / (1 + n)
  have hq (a : ℝ) : Tendsto (q a) atTop (𝓝 3) := by
    simpa [q] using
      (tendsto_add_mul_div_add_mul_atTop_nhds a (1 : ℝ) 3 (d := 1) one_ne_zero)
  have hnlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (1 + n)) atTop (𝓝 1) := by
    simpa [add_comm] using (tendsto_natCast_div_add_atTop (1 : ℝ))
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (1 + n) * q 1 n * q 2 n * q 3 n)
      atTop (𝓝 27) := by
    convert (((hnlim.mul (hq 1)).mul (hq 2)).mul (hq 3)) using 1 <;> norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  simp only [q, Nat.succ_eq_add_one, periodCoeff, norm_div, norm_mul, norm_pow,
    Complex.norm_natCast]
  rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega,
    Nat.factorial_succ (3 * n + 1 + 1), Nat.factorial_succ (3 * n + 1),
    Nat.factorial_succ (3 * n), Nat.factorial_succ n]
  push_cast
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hg : 0 < ((3 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (3 * n)
  field_simp <;> ring
