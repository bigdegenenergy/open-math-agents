import OMAStatements.S_mo_409077

open OMA.S_mo_409077

theorem OMA.solution : type_of% @OMA.S_mo_409077.main := by
  intro X hX h
  obtain ⟨x⟩ := hX
  obtain ⟨del, copy, hnat, hcounit⟩ := h
  have hz : comp (fun (_ _ : X) => False) (del X) = del X :=
    hnat X X (fun _ _ => False)
  obtain ⟨p, _, hd, _⟩ := (hcounit x x).mpr rfl
  have hf : comp (fun (_ _ : X) => False) (del X) p.1 PUnit.unit := by
    rw [hz]
    exact hd
  obtain ⟨_, hf', _⟩ := hf
  exact hf'
