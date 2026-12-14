import OMAStatements.S_mo_475232

open OMA.S_mo_475232

theorem OMA.solution : type_of% @OMA.S_mo_475232.main := by
  intro N _
  constructor
  · intro A _ χ
    exact Abelianization.commutator_subset_ker χ
  · intro x
    constructor
    · intro hx A _ χ
      exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hx)
    · intro hx
      rw [← Abelianization.ker_of N]
      exact MonoidHom.mem_ker.mpr (hx (Abelianization N) Abelianization.of)
