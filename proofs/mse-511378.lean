import OMAStatements.S_mse_511378

open OMA.S_mse_511378
open Filter

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)^3
  have hs : Summable f := by
    have hp := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ))
    simpa [f, Nat.cast_add] using (summable_nat_add_iff 1).2 hp
  have hlo : (6 : ℝ) / 5 < zetaThree := by
    have h := hs.sum_le_tsum (Finset.range 16) (fun n _ => show 0 ≤ f n by
      dsimp [f]
      positivity)
    refine lt_of_lt_of_le ?_ h
    norm_num [f, Finset.sum_range_succ]
  let g (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3))
  have hstep (n : ℕ) : f (n + 2) ≤ g n - g (n + 1) := by
    let x : ℝ := (n : ℝ) + 3
    have hx : 3 ≤ x := by
      dsimp [x]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp : 0 < (x - 1) * x * (x + 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have h₁ : (x - 1) ≠ 0 := by linarith
    have h₂ : x ≠ 0 := by linarith
    have h₃ : (x + 1) ≠ 0 := by linarith
    have heq : 1 / (2 * (x - 1) * x) - 1 / (2 * x * (x + 1)) =
        1 / ((x - 1) * x * (x + 1)) := by
      field_simp
      ring
    simp only [f, g, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have e₁ : (n : ℝ) + 2 + 1 = x := by dsimp [x]; ring
    have e₂ : (n : ℝ) + 2 = x - 1 := by dsimp [x]; ring
    have e₃ : (n : ℝ) + 1 + 2 = x := by dsimp [x]; ring
    have e₄ : (n : ℝ) + 1 + 3 = x + 1 := by dsimp [x]; ring
    rw [e₁, e₂, e₃, e₄, ← show (n : ℝ) + 3 = x from rfl, heq]
    exact div_le_div_of_nonneg_left zero_le_one hp (by nlinarith)
  have htail : (∑' n : ℕ, f (n + 2)) ≤ g 0 := by
    have hs' := (summable_nat_add_iff 2).2 hs
    refine le_of_tendsto' hs'.hasSum.tendsto_sum_nat fun k => ?_
    have hsum (j : ℕ) : (∑ n ∈ Finset.range j, (g n - g (n + 1))) =
        g 0 - g j := by
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih]; ring
    calc
      (∑ n ∈ Finset.range k, f (n + 2)) ≤
          ∑ n ∈ Finset.range k, (g n - g (n + 1)) :=
        Finset.sum_le_sum fun n _ => hstep n
      _ = g 0 - g k := hsum k
      _ ≤ g 0 := sub_le_self _ (by dsimp [g]; positivity)
  have hhi : zetaThree < (11 : ℝ) / 9 := by
    change (∑' n, f n) < _
    rw [← hs.sum_add_tsum_nat_add 2]
    norm_num [g] at htail
    norm_num [Finset.sum_range_succ, f] at *
    linarith
  refine ⟨hlo, hhi, ?_⟩
  intro a b hb hb₁₀ eq
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [eq] at hlo hhi
  have lo := (lt_div_iff₀ hbR).1 hlo
  have hi := (div_lt_iff₀ hbR).1 hhi
  have loR : 6 * (b : ℝ) < 5 * (a : ℝ) := by linarith
  have hiR : 9 * (a : ℝ) < 11 * (b : ℝ) := by linarith
  have loZ : 6 * (b : ℤ) < 5 * a := by exact_mod_cast loR
  have hiZ : 9 * a < 11 * (b : ℤ) := by exact_mod_cast hiR
  interval_cases b <;> norm_num at loZ hiZ <;> omega
