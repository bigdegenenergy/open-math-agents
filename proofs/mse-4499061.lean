import OMAStatements.S_mse_4499061

open OMA.S_mse_4499061

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h₂
  have hodd := hp.eq_two_or_odd.resolve_left h₂
  have hpmin := hp.two_le
  let k := (p - 1) / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hs : p - 1 = k + k := by dsimp [k]; omega
  let x : ℕ := 2 ^ k
  have hx : 0 < x := by dsimp [x]; positivity
  have hpow : (2 : ℕ) ^ (p - 1) = x * x := by
    rw [hs, pow_add]
  have hpow' : (2 : ℕ) ^ p = 2 * (x * x) := by
    conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add]
    rw [hpow, pow_one]
  change (2 ^ p - 1) - 2 ^ (p - 1) = (x + 1) * (x - 1) ∧
    (x + 1) - (x - 1) = 2 ∧ (x + 1).Coprime (x - 1)
  have hprod : (x + 1) * (x - 1) + 1 = x * x := by
    let y := x - 1
    have hy : y + 1 = x := by dsimp [y]; omega
    change (x + 1) * y + 1 = x * x
    rw [← hy]
    ring
  refine ⟨?_, by omega, ?_⟩
  · rw [hpow', hpow]
    omega
  · rw [show x + 1 = 2 + 1 * (x - 1) by omega, Nat.coprime_add_mul_right_left]
    apply Nat.coprime_two_left.mpr
    have heven : 2 ∣ x := dvd_pow_self 2 hk.ne'
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - 1, by omega⟩
