import OMAStatements.S_mo_402168

open OMA.S_mo_402168

theorem OMA.solution : type_of% @OMA.S_mo_402168.main := by
  intro G _ _ x ℓ n hp hd
  have hc : (addOrderOf x).Coprime (ℓ ^ n) := hp.coprime_pow_of_not_dvd hd
  refine ⟨(addOrderOf x).gcdB (ℓ ^ n) • x, ?_⟩
  have key := congrArg (fun k : ℤ => k • x) ((addOrderOf x).gcd_eq_gcd_ab (ℓ ^ n))
  change ((Nat.gcd (addOrderOf x) (ℓ ^ n) : ℕ) : ℤ) • x =
    ((addOrderOf x : ℤ) * (addOrderOf x).gcdA (ℓ ^ n) +
      ((ℓ ^ n : ℕ) : ℤ) * (addOrderOf x).gcdB (ℓ ^ n)) • x at key
  rw [hc.gcd_eq_one, Nat.cast_one, one_smul, add_smul,
    mul_comm (addOrderOf x : ℤ), ← smul_smul, natCast_zsmul,
    addOrderOf_nsmul_eq_zero, smul_zero, zero_add, ← smul_smul,
    natCast_zsmul] at key
  exact key.symm
