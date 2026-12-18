import OMAReductions.R_mse_2148523_R1

-- Credit: @bigdegenenergy.
open scoped BigOperators

private lemma adjacent_factorial_not_square (m x : ℕ) (hm : 2 ≤ m) :
    m.factorial ≠ x * x := by
  intro h
  obtain ⟨p, hp, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have hp₂ : 2 ≤ p := hp.two_le
  have hpm : p ≤ m := by omega
  have hmp : m < 2 * p := by omega
  have hpow : m < p ^ 2 := by nlinarith
  have hlog : Nat.log p m < 2 := Nat.log_lt_of_lt_pow (by omega) hpow
  have hdiv : m / p = 1 := by
    have hp₀ : 0 < p := hp.pos
    have hl : 1 ≤ m / p := (Nat.le_div_iff_mul_le hp₀).2 (by simpa using hpm)
    have hu : m / p < 2 := (Nat.div_lt_iff_lt_mul hp₀).2 hmp
    omega
  have hI : Finset.Ico (1 : ℕ) 2 = {1} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  have hval : m.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp hlog, hI, Finset.sum_singleton, pow_one, hdiv]
  have hx : x ≠ 0 := by
    intro hx
    exact (Nat.factorial_ne_zero m) (by simpa [hx] using h)
  rw [h, Nat.factorization_mul hx hx, Finsupp.add_apply] at hval
  omega

theorem OMA.solution : OMA.R_mse_2148523_R1.H1 := by
  intro n k hk h
  rw [← Nat.ascFactorial_eq_prod_range (n + 1) k] at h
  apply adjacent_factorial_not_square (n + k) n.factorial (by omega)
  rw [← Nat.factorial_mul_ascFactorial n k, h]
