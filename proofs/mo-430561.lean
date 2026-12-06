import OMAStatements.S_mo_430561

open OMA.S_mo_430561

theorem OMA.solution : type_of% @OMA.S_mo_430561.main := by
  intro p n hp hn hex
  obtain ⟨f, hf⟩ := hex
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := Fintype.card_le_of_injective _ hf
  rw [ZMod.card, ZMod.card] at h
  have h2 : p ^ 1 < p ^ n := Nat.pow_lt_pow_right hp.one_lt hn
  rw [pow_one] at h2
  omega
