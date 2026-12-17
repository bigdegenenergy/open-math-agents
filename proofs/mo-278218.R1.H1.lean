import OMAReductions.R_mo_278218_R1

/-! Credit: @bigdegenenergy. -/

open OMA.S_mo_278218 (Config)
open scoped Pointwise

private theorem config_card {G : Type*} [Group G] {p q : ℕ} {L M : Subgroup G}
    (h : Config G p q L M) : Nat.card M = p * q := by
  obtain ⟨hp, hq, _, _, ⟨φ, ⟨e⟩⟩, _, _⟩ := h
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  rw [Nat.card_congr e.toEquiv, SemidirectProduct.card]
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private theorem config_sylow {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p q : ℕ} {L M : Subgroup G} (h : Config G p q L M) :
    ∃ P : Sylow p G, (P : Subgroup G) = if p = q then M else L := by
  have hc := config_card h
  obtain ⟨hp, hq, hL, hm, _, hlm, hu⟩ := h
  letI : Fact p.Prime := ⟨hp⟩
  have proper (P : Sylow p G) : (P : Subgroup G) ≠ ⊤ := by
    intro ht
    have hPg := P.isPGroup'
    change IsPGroup p (P : Subgroup G) at hPg
    rw [ht] at hPg
    have he : IsPGroup p G := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hPg
      apply IsPGroup.of_card (n := n)
      exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm.trans hn
    have hz : Subgroup.center G = ⊤ := by
      rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with hb | ht'
      · exact (he.bot_lt_center.ne hb.symm).elim
      · exact ht'
    letI : IsMulCommutative G := Subgroup.center_eq_top_iff.mp hz
    rcases (inferInstance : M.Normal).eq_bot_or_eq_top with hb | ht'
    · exact (not_lt_of_ge (hb ▸ bot_le : M ≤ L)) hlm
    · exact hm.ne_top ht'
  by_cases hpq : p = q
  · have hMp : IsPGroup p M := IsPGroup.of_card (n := 2) (by rw [hc, ← hpq, pow_two])
    obtain ⟨P, hMP⟩ := hMp.exists_le_sylow
    exact ⟨P, by rw [if_pos hpq, hu P (hlm.trans_le hMP) (proper P)]⟩
  · have hLp : IsPGroup p L := IsPGroup.of_card (n := 1) (by simpa using hL)
    obtain ⟨P, hLP⟩ := hLp.exists_le_sylow
    refine ⟨P, ?_⟩
    rw [if_neg hpq]
    by_contra hne
    have hPM := hu P (lt_of_le_of_ne hLP (Ne.symm hne)) (proper P)
    have hPg := P.isPGroup'
    change IsPGroup p (P : Subgroup G) at hPg
    rw [hPM] at hPg
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hPg
    have hd : q ∣ p ^ n := by rw [← hn, hc]; exact dvd_mul_left q p
    exact hpq (Nat.prime_eq_prime_of_dvd_pow hq hp hd).symm

theorem OMA.solution : OMA.R_mo_278218_R1.H1 := by
  classical
  intro G _ _ hSimple p q s L M L' M' h h'
  letI : IsSimpleGroup G := hSimple
  letI : Fact p.Prime := ⟨h.1⟩
  obtain ⟨P, hP⟩ := config_sylow h
  obtain ⟨Q, hQ⟩ := config_sylow h'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  have hmap : (MulAut.conj g).mapSubgroup (P : Subgroup G) = (Q : Subgroup G) := by
    have hh := congrArg (fun S : Sylow p G => (S : Subgroup G)) hg
    rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at hh
    exact hh
  have hcard : Nat.card (P : Subgroup G) = Nat.card (Q : Subgroup G) :=
    Nat.card_congr (P.equiv Q).toEquiv
  have hlt : p < p * p := by
    simpa using Nat.mul_lt_mul_of_pos_left h.1.one_lt h.1.pos
  have hc := config_card h
  have hc' := config_card h'
  obtain ⟨_, _, hL, hm, _, hlm, _⟩ := h
  obtain ⟨_, _, hL', _, _, _, hu'⟩ := h'
  refine ⟨g, ?_⟩
  by_cases hpq : p = q <;> by_cases hps : p = s
  · simpa only [hP, hQ, if_pos hpq, if_pos hps] using hmap
  · rw [hP, hQ, if_pos hpq, if_neg hps, hc, ← hpq, hL'] at hcard
    exact (ne_of_gt hlt hcard).elim
  · rw [hP, hQ, if_neg hpq, if_pos hps, hL, hc', ← hps] at hcard
    exact (ne_of_lt hlt hcard).elim
  · rw [hP, hQ, if_neg hpq, if_neg hps] at hmap
    let e := (MulAut.conj g).mapSubgroup
    have hlt' : L' < e M := hmap ▸ e.strictMono hlm
    have hproper : e M ≠ ⊤ := by
      intro ht
      apply hm.ne_top
      apply e.injective
      exact ht.trans e.map_top.symm
    exact hu' (e M) hlt' hproper
