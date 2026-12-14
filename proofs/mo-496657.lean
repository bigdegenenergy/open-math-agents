import OMAStatements.S_mo_496657

open OMA.S_mo_496657

theorem OMA.solution : type_of% @OMA.S_mo_496657.main := by
  classical
  intro M _ h k
  obtain ⟨m, hm⟩ := h
  haveI := hm
  have hs : Subsingleton (M (m - (m - k))) :=
    ⟨fun a b => DirectSum.of_injective (β := fun n : ℤ => M (m - n)) (m - k)
      (Subsingleton.elim _ _)⟩
  simpa only [sub_sub_cancel] using hs
