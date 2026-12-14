import OMAStatements.S_mo_380877

open OMA.S_mo_380877

theorem OMA.solution : type_of% @OMA.S_mo_380877.main := by
  intro F G _ _ _ h
  letI : NeZero (Nat.card G : F) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  infer_instance
