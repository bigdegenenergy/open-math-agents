import OMAStatements.S_mo_217567

open OMA.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x hx hx₁
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsub : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx₁)
  constructor
  · have h : 1 - (1 - x) = x := by ring
    simp only [g, h]
    congr 1 <;> ring
  · dsimp only [g]
    field_simp [hx0, hsub] <;> ring
