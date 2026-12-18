import OMAReductions.R_mo_374788_R2

-- Credit: @bigdegenenergy for the proof via the order of 4 and reduction modulo 3.

open OMA.S_mo_374788 (a)

private theorem ordarki_pow_iff (q m : ℕ) :
    (2 : ZMod q) ^ m = 1 ↔ q ∣ (2 : ℕ) ^ m - 1 := by
  have h : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_pow _ _ (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h, Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat, sub_eq_zero]

private theorem ordarki_dvd_iff (n m : ℕ) :
    (2 : ZMod (3 ^ (n + 1))) ^ m = 1 ↔ 2 * 3 ^ n ∣ m := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₂ : orderOf (2 : ZMod 3) = 2 :=
    orderOf_eq_prime (by decide : (2 : ZMod 3) ^ 2 = 1) (by decide)
  have h₄ : orderOf ((2 : ZMod (3 ^ (n + 1))) ^ 2) = 3 ^ n := by
    convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) n using 2
    norm_num
  constructor
  · intro hm
    have hdiv : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [pow_succ, Nat.mul_comm]⟩
    have hr : (2 : ZMod 3) ^ m = 1 := by
      simpa only [map_pow, map_ofNat, map_one] using congrArg (ZMod.castHom hdiv (ZMod 3)) hm
    have he : 2 ∣ m := by
      rw [← h₂, orderOf_dvd_iff_pow_eq_one]
      exact hr
    obtain ⟨t, rfl⟩ := he
    have ht : 3 ^ n ∣ t := by
      rw [← h₄, orderOf_dvd_iff_pow_eq_one, ← pow_mul]
      exact hm
    obtain ⟨u, rfl⟩ := ht
    exact ⟨u, by rw [Nat.mul_assoc]⟩
  · rintro ⟨t, rfl⟩
    rw [Nat.mul_assoc, pow_mul (2 : ZMod (3 ^ (n + 1))) 2,
      ← orderOf_dvd_iff_pow_eq_one, h₄]
    exact dvd_mul_right _ _

theorem OMA.solution : OMA.R_mo_374788_R2.H1 := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have ho : Odd ((3 : ℕ) ^ (n + 1)) := (by decide : Odd (3 : ℕ)).pow
  have hq : 2 * ((3 ^ (n + 1) - 1) / 2) + 1 = (3 : ℕ) ^ (n + 1) := by
    obtain ⟨t, ht⟩ := ho
    omega
  rw [a, hq, Nat.succ_sub_one]
  have hmem : 2 * 3 ^ n ∈ {m : ℕ | 1 ≤ m ∧ 3 ^ (n + 1) ∣ 2 ^ m - 1} := by
    exact ⟨Nat.succ_le_of_lt (by positivity), (ordarki_pow_iff _ _).mp ((ordarki_dvd_iff _ _).mpr dvd_rfl)⟩
  refine IsLeast.csInf_eq ⟨hmem, ?_⟩
  intro m hm
  exact Nat.le_of_dvd hm.1 ((ordarki_dvd_iff _ _).mp ((ordarki_pow_iff _ _).mpr hm.2))
