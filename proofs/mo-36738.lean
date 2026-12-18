import OMAStatements.S_mo_36738

open OMA.S_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd n
  have hprod : n / n.minFac * n.minFac = n := Nat.div_mul_cancel hd
  constructor
  · rintro (h | ⟨a, b, ha, hb, hab⟩)
    · left
      rw [h.minFac_eq, Nat.div_self h.pos]
    · right
      have hdab : n.minFac ∣ a * b := hab ▸ hd
      rcases hp.dvd_or_dvd hdab with hda | hdb
      · have he := (Nat.prime_dvd_prime_iff_eq hp ha).mp hda
        rw [he, hab, Nat.mul_div_cancel_left _ ha.pos]
        exact hb
      · have he := (Nat.prime_dvd_prime_iff_eq hp hb).mp hdb
        rw [he, hab, mul_comm a b, Nat.mul_div_cancel_left _ hb.pos]
        exact ha
  · rintro (h | h)
    · left
      rw [h, one_mul] at hprod
      exact hprod ▸ hp
    · exact Or.inr ⟨n / n.minFac, n.minFac, h, hp, hprod.symm⟩
