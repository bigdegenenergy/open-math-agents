import OMAStatements.S_arxiv_2004_06768

open OMA.S_arxiv_2004_06768

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_06768.main := by
  intro d _
  have h₃ : (∑ p ∈ d.divisorsAntidiagonal, (p.1 : ℤ) ^ 4 * (p.2 : ℤ)) =
      (d : ℤ) * (ArithmeticFunction.sigma 3 d : ℤ) := by
    rw [← Nat.map_div_right_divisors, Finset.sum_map, ArithmeticFunction.sigma_apply,
      Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have h : (a : ℤ) * ((d / a : ℕ) : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
    change (a : ℤ) ^ 4 * ((d / a : ℕ) : ℤ) = (d : ℤ) * ((a ^ 3 : ℕ) : ℤ)
    rw [Nat.cast_pow]
    calc
      _ = ((a : ℤ) * ((d / a : ℕ) : ℤ)) * (a : ℤ) ^ 3 := by ring
      _ = _ := congrArg (fun z : ℤ => z * (a : ℤ) ^ 3) h
  have h₁ : (∑ p ∈ d.divisorsAntidiagonal, (p.2 : ℤ)) =
      (ArithmeticFunction.sigma 1 d : ℤ) := by
    rw [← Nat.map_div_left_divisors, Finset.sum_map, ArithmeticFunction.sigma_apply,
      Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (a : ℤ) = ((a ^ 1 : ℕ) : ℤ)
    rw [pow_one]
  calc
    _ = 48 * ((∑ p ∈ d.divisorsAntidiagonal, (p.1 : ℤ) ^ 4 * (p.2 : ℤ)) -
        (∑ p ∈ d.divisorsAntidiagonal, (p.2 : ℤ))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [h₃, h₁]
