import OMAStatements.S_mo_444174

open OMA.S_mo_444174

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444174.main) := by
  intro h
  have h1 := h 0 1 (by norm_num) (fun x => x) contDiff_id
  have h2 : (∫ x in (0:ℝ)..1, -deriv (fun x : ℝ => x) x) = -1 := by
    simp
  rw [h2] at h1
  norm_num at h1
