import OMAStatements.S_mo_332885

open OMA.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · refine ⟨⟨1, 1⟩, rfl, ?_⟩
    norm_num [Zsqrtd.norm_def]
  · rintro ⟨a, b⟩ h
    change a * a - 3 * b * b = -1 at h
    have he : a * a = -1 + 3 * (b * b) := by linarith
    have hm : (a * a) % 3 = 2 := by omega
    rw [Int.mul_emod] at hm
    have hr : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> norm_num [hr] at hm
