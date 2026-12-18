import OMAStatements.S_mo_245013

open OMA.S_mo_245013

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨fun p hp => hp.2, ⟨(0, 1), ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
  intro p hp
  refine ⟨(p.1 - 1, p.2), (p.1 + 1, p.2), hp, hp, ?_, ?_, ?_⟩
  · intro h
    have hx := congrArg Prod.fst h
    change p.1 - 1 = p.1 + 1 at hx
    linarith
  · change p.1 = (p.1 - 1 + (p.1 + 1)) / 2
    ring
  · change p.2 = (p.2 + p.2) / 2
    ring
