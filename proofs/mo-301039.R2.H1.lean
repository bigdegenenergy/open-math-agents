import OMAReductions.R_mo_301039_R2

-- Credit: @bigdegenenergy for the reduction and the quadratic reciprocity argument.

theorem OMA.solution : OMA.R_mo_301039_R2.H1 := by
  intro p a hp hmod hpow
  have hp3 : 3 < p := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (2 < p) := ⟨by omega⟩
  have hmod4 : p % 4 = 1 := by omega
  have hmod3 : p % 3 = 2 := by omega
  have hmod3' : (p : ℤ) % 3 = 2 := by exact_mod_cast hmod3
  have hleg : legendreSym p 3 = -1 := by
    change legendreSym p ((3 : ℕ) : ℤ) = -1
    rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3)
      hmod4 (by decide), legendreSym.mod 3 (p : ℤ)]
    change legendreSym 3 ((p : ℤ) % 3) = -1
    rw [hmod3', legendreSym.at_two (by decide : (3 : ℕ) ≠ 2)]
    decide
  have hne : (3 : ZMod p) ^ (p / 2) ≠ 1 := by
    have h := legendreSym.eq_pow p 3
    rw [hleg] at h
    have heq : (3 : ZMod p) ^ (p / 2) = -1 := by simpa using h.symm
    rw [heq]
    exact ZMod.neg_one_ne_one
  have hzero : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    exact (not_le_of_gt hp3) (Nat.le_of_dvd (by decide) hd)
  have hd := ZMod.orderOf_dvd_card_sub_one hzero
  rw [hpow] at hd
  obtain ⟨b, hba, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [hpow, hb]
  congr 1
  by_contra h
  cases a with
  | zero => omega
  | succ a =>
    have hhalf : p / 2 = 2 ^ a := by
      rw [pow_succ] at hpow
      omega
    apply hne
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hb, hhalf]
    exact pow_dvd_pow 2 (by omega)
