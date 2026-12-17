import OMAReductions.R_mo_235576_R3

-- Credit: @bigdegenenergy.

open ArithmeticFunction
open scoped BigOperators

theorem OMA.solution : OMA.R_mo_235576_R3.H1 := by
  intro p k q hp hodd hk hq h
  rw [← pow_mul, sigma_one_apply_prime_pow hp, Finset.sum_range_succ,
    Nat.add_sub_cancel] at h
  let s : ℕ := ∑ j ∈ Finset.range (k * 2), p ^ j
  change p ^ (k * 2) - 1 = q * s at h
  have hs : 0 < s := by
    have hmem : 0 ∈ Finset.range (k * 2) := Finset.mem_range.mpr (by omega)
    have hle : p ^ (0 : ℕ) ≤ s :=
      Finset.single_le_sum (f := fun j : ℕ => p ^ j) (fun _ _ => Nat.zero_le _) hmem
    rw [pow_zero] at hle
    omega
  have hgeom : s * (p - 1) = p ^ (k * 2) - 1 :=
    geom_sum_mul_of_one_le hp.one_lt.le (k * 2)
  have heq : q = p - 1 := (mul_right_cancel_iff_of_pos hs).mp (by
    calc
      q * s = p ^ (k * 2) - 1 := h.symm
      _ = s * (p - 1) := hgeom.symm
      _ = (p - 1) * s := Nat.mul_comm _ _)
  have hdvd : 2 ∣ q := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t, by omega⟩
  have htwo : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdvd).symm
  exact ⟨by omega, htwo⟩
