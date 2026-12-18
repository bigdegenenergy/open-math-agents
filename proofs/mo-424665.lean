import OMAStatements.S_mo_424665

open OMA.S_mo_424665

theorem OMA.solution : type_of% @OMA.S_mo_424665.main := by
  refine ⟨id, ?_, ?_⟩
  · intro x
    change 2 * x = (x + 1) + (x - 1)
    ring
  · change (0 : ZMod 3) ≠ 1
    decide
