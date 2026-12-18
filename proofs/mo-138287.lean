import OMAStatements.S_mo_138287

open OMA.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u <;> cases v <;> cases w <;> simp_all [weight]
  · right
    linarith
  · left
    linarith
