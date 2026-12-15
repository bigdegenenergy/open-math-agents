import OMAStatements.S_mo_435668

open OMA.S_mo_435668

theorem OMA.solution : type_of% @OMA.S_mo_435668.main := by
  intro h
  have hCCC : IsCCC Empty := by
    intro A _
    change Countable A
    exact ⟨⟨fun x => x.val.elim, fun x => x.val.elim⟩⟩
  have hlt : Cardinal.mk Empty < (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
    rw [Cardinal.mk_empty]
    exact Cardinal.power_pos _ (by norm_num)
  obtain ⟨G, hG, _⟩ := h Empty hCCC Empty hlt (fun i => i.elim) (fun i => i.elim)
  obtain ⟨x, _⟩ := hG.1
  exact x.elim
