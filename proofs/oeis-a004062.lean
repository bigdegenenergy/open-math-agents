import OMAStatements.S_oeis_a004062

open OMA.S_oeis_a004062

theorem OMA.solution : type_of% @OMA.S_oeis_a004062.main := by
  intro k _
  have hd : 5 ∣ 6 ^ k - 1 := by
    exact Nat.sub_one_dvd_pow_sub_one 6 k
  obtain ⟨r, hr⟩ := hd
  have hrep : repunit6 k = r := by
    unfold repunit6
    rw [hr]
    omega
  rw [hrep, hr]
  constructor
  · intro hp
    exact ⟨5, r, by norm_num, hp, rfl⟩
  · rintro ⟨p, q, hp, hq, hpq⟩
    have h5 : (5 : ℕ) ∣ p * q := ⟨r, hpq.symm⟩
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h5 with h | h
    · have : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h).symm
      subst this
      have : r = q := by omega
      rw [this]; exact hq
    · have : q = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h).symm
      subst this
      have : r = p := by omega
      rw [this]; exact hp
