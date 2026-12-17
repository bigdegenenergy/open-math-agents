import OMAReductions.R_mo_141953_R2

-- Credit to @bigdegenenergy for the separating prime 7 in the case of 5.
private lemma five_support_ne {r b : ℕ} (hr : r.Prime) (hm : r % 4 = 1)
    (hb : 0 < b) (hd : r ∣ (5 : ℕ) ^ 2 + 1) :
    ((5 : ℕ) ^ 2 - 1).primeFactors ≠ ((r ^ b) ^ 2 - 1).primeFactors := by
  have hd' : r ∣ 2 * 13 := hd
  rcases hr.dvd_mul.mp hd' with h2 | h13
  · have he := (Nat.prime_two.dvd_iff_eq hr.ne_one).mp h2
    omega
  · have hp13 : Nat.Prime 13 := by norm_num
    have he := (hp13.dvd_iff_eq hr.ne_one).mp h13
    subst r
    have hgt : 1 < ((13 : ℕ) ^ b) ^ 2 :=
      one_lt_pow' (one_lt_pow' (by decide : 1 < (13 : ℕ)) hb.ne') (by decide)
    have hbase : Nat.ModEq 7 1 ((13 : ℕ) ^ 2) := by decide
    have hpow : Nat.ModEq 7 1 (((13 : ℕ) ^ b) ^ 2) := by
      simpa only [one_pow, ← pow_mul, Nat.mul_comm 2 b] using hbase.pow b
    have h7 : 7 ∈ (((13 : ℕ) ^ b) ^ 2 - 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, (Nat.modEq_iff_dvd' hgt.le).mp hpow, by omega⟩
    intro hs
    rw [← hs] at h7
    have hbad : ¬ (7 : ℕ) ∣ 24 := by decide
    exact hbad (Nat.dvd_of_mem_primeFactors h7)

theorem OMA.solution : OMA.R_mo_141953_R2.H1 := by
  unfold OMA.R_mo_141953_R2.H1
  intro p p' a b hp hp' hm hm' ha hb
  dsimp only
  intro hd hd' hf
  rcases hf with hf | hf
  · rw [hf] at hd' ⊢
    exact five_support_ne hp' hm' hb hd'
  · rw [hf] at hd ⊢
    exact (five_support_ne hp hm ha hd).symm
