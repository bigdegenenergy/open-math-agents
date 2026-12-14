import OMAStatements.S_mo_495057

open OMA.S_mo_495057

theorem OMA.solution : type_of% @OMA.S_mo_495057.main := by
  intro M mem j ext preserves x y h
  apply ext x y
  intro z
  calc
    mem z x ↔ mem (j z) (j x) := preserves z x
    _ ↔ mem (j z) (j y) := by rw [h]
    _ ↔ mem z y := (preserves z y).symm
