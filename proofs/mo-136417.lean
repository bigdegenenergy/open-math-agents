import OMAStatements.S_mo_136417

open OMA.S_mo_136417

theorem OMA.solution : type_of% @OMA.S_mo_136417.main := by
  intro G _ _
  constructor
  · rintro ⟨hnt, hsub⟩
    letI : Nontrivial G := hnt
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Finite.one_lt_card (α := G)))
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hd
    have htop : Subgroup.zpowers g = ⊤ := by
      rcases hsub (Subgroup.zpowers g) with hb | ht
      · have he := Subgroup.zpowers_eq_bot.mp hb
        have ho := orderOf_eq_one_iff.mpr he
        exact (hp.ne_one (hg.symm.trans ho)).elim
      · exact ht
    have hcard : Nat.card G = p := by
      rw [← (Subgroup.card_eq_iff_eq_top (H := Subgroup.zpowers g)).mpr htop,
        Nat.card_zpowers, hg]
    have hall : ∀ x : G, x ∈ Subgroup.zpowers g := by
      intro x
      rw [htop]
      exact Subgroup.mem_top x
    exact ⟨p, hp, ⟨(zmodMulEquivOfGenerator hall hcard).symm⟩⟩
  · rintro ⟨p, hp, ⟨e⟩⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    have hcard : Nat.card G = p := by
      rw [Nat.card_congr e.toEquiv]
      simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    letI : Fact (Nat.card G).Prime := ⟨hcard.symm ▸ hp⟩
    exact ⟨Finite.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ hp.one_lt),
      fun H => H.eq_bot_or_eq_top_of_prime_card⟩
