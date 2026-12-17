import OMAStatements.S_mo_132059

open OMA.S_mo_132059

theorem OMA.solution : type_of% @OMA.S_mo_132059.main := by
  refine ⟨fun p _ n hn => GaloisField.card p n hn, fun F _ _ => ?_⟩
  have := Fintype.ofFinite F
  infer_instance
