import OMAReductions.R_mo_508114_R1

/- Credit: @bigdegenenergy. -/

private lemma eq_two_pow_of_two_dvd {n : ℕ} (hn : IsPrimePow n) (he : 2 ∣ n) :
    ∃ k : ℕ, 0 < k ∧ n = 2 ^ k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  have h : 2 = p := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp he
  exact ⟨k, hk, by rw [h]⟩

theorem OMA.solution : OMA.R_mo_508114_R1.H1 := by
  intro x y z hx hy hz
  constructor
  · rintro ⟨hs, hc⟩
    change Nat.Coprime x y at hc
    have hzodd : z % 2 = 1 := hz.eq_two_or_odd.resolve_left (by
      have hxlt := hx.one_lt
      have hylt := hy.one_lt
      omega)
    by_cases he : 2 ∣ x
    · obtain ⟨k, hk, rfl⟩ := eq_two_pow_of_two_dvd hx he
      have hyodd : Odd y :=
        Nat.coprime_two_left.mp ((Nat.coprime_pow_left_iff hk 2 y).mp hc)
      exact ⟨k, hk, Or.inl ⟨rfl, hyodd, by simpa [Nat.add_comm] using hs.symm⟩⟩
    · have hey : 2 ∣ y := by
        by_contra hny
        have hxo := Nat.two_dvd_ne_zero.mp he
        have hyo := Nat.two_dvd_ne_zero.mp hny
        omega
      obtain ⟨k, hk, rfl⟩ := eq_two_pow_of_two_dvd hy hey
      have hxodd : Odd x :=
        Nat.coprime_two_left.mp ((Nat.coprime_pow_left_iff hk 2 x).mp hc.symm)
      exact ⟨k, hk, Or.inr ⟨rfl, hxodd, hs.symm⟩⟩
  · rintro ⟨k, hk, h | h⟩
    · obtain ⟨rfl, hyodd, rfl⟩ := h
      exact ⟨Nat.add_comm _ _,
        (Nat.coprime_pow_left_iff hk 2 y).mpr (Nat.coprime_two_left.mpr hyodd)⟩
    · obtain ⟨rfl, hxodd, rfl⟩ := h
      exact ⟨rfl,
        ((Nat.coprime_pow_left_iff hk 2 x).mpr (Nat.coprime_two_left.mpr hxodd)).symm⟩
