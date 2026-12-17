import OMAReductions.R_oeis_a388012_R1_H1_R2

/-!
`u` has at most one prime factor, so `u = 1` or `u = p ^ k` with `p ≥ 17`.
Then `16 * σ (u^2) ≤ 17 * u^2` (geometric sum, `p ≥ 17`), and
`σ (u^2) * (13^(2b+1) - 1) < 169 * σ (u^2) * 13^(2b-1) < 180 * 13^(2b-1) * u^2`
because `169 * 17 = 2873 < 2880 = 180 * 16`.
-/

open ArithmeticFunction

namespace OMA.Sol_oeis_a388012_R1_H1_R2_H2

theorem geo_bound (p : ℕ) (hp : 17 ≤ p) :
    ∀ m, 16 * ∑ i ∈ Finset.range (m + 1), p ^ i ≤ 17 * p ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h : p ^ m * 17 ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hp
    omega

theorem key (u : ℕ) (hu : u ≠ 0) (h17 : ∀ p : ℕ, p.Prime → p ∣ u → 17 ≤ p)
    (h1 : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q)) :
    16 * sigma 1 (u ^ 2) ≤ 17 * u ^ 2 := by
  by_cases hu1 : u = 1
  · subst hu1
    simp
  obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ u → d = p := by
    intro d hd hdu
    by_contra hne
    exact h1 ⟨d, p, hd, hp, hdu, hpu, hne⟩
  obtain ⟨k, hk⟩ : ∃ k, u = p ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hu huniq⟩
  have hsq : u ^ 2 = p ^ (k * 2) := by
    rw [hk, ← pow_mul]
  rw [hsq, sigma_one_apply_prime_pow hp]
  exact geo_bound p (h17 p hp hpu) _

end OMA.Sol_oeis_a388012_R1_H1_R2_H2

theorem OMA.solution : OMA.R_oeis_a388012_R1_H1_R2.H2 := by
  intro u b hb hu _h3 _h5 _h13 h17 h1
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hu
  have hk := OMA.Sol_oeis_a388012_R1_H1_R2_H2.key u hu0 h17 h1
  have hU : 0 < u ^ 2 := by positivity
  have hT : 0 < 13 ^ (2 * b - 1) := by positivity
  have e0 : 13 ^ (2 * b + 1) = 13 ^ (2 * b - 1) * 169 := by
    rw [show 2 * b + 1 = (2 * b - 1) + 2 by omega, pow_add]
    norm_num
  rw [e0]
  generalize sigma 1 (u ^ 2) = S at hk ⊢
  generalize u ^ 2 = U at hk hU ⊢
  generalize 13 ^ (2 * b - 1) = T at hT ⊢
  have f1 : S * (T * 169 - 1) ≤ S * (T * 169) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have f2 : 16 * S * T ≤ 17 * U * T := Nat.mul_le_mul_right T hk
  have f3 : 0 < U * T := Nat.mul_pos hU hT
  have e1 : S * (T * 169) = 169 * (S * T) := by ring
  have e2 : 180 * T * U = 180 * (U * T) := by ring
  have e3 : 16 * S * T = 16 * (S * T) := by ring
  have e4 : 17 * U * T = 17 * (U * T) := by ring
  omega
