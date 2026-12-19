import OMAStatements.S_mo_217558

-- Credit: @bigdegenenergy

open OMA.S_mo_217558 in
theorem OMA.solution : type_of% @OMA.S_mo_217558.main := by
  intro T B C u
  refine ⟨⟨fun hu A c hc => ⟨fun i x y => ?_, fun k i j e x => ?_⟩, fun h => ?_⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · show u i (c i (addCycle A i x y)) = addCycle C i (u i (c i x)) (u i (c i y))
    rw [hc.1, hu.1]
  · show u j (c j (A.op e x)) = C.op e (u i (c i x))
    rw [hc.2, hu.2]
  · exact h B (fun _ x => x) ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
