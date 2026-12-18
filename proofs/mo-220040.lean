import OMAStatements.S_mo_220040

open OMA.S_mo_220040

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have h := LinearMap.finrank_le_finrank_of_surjective hf
  simp only [Module.finrank_fin_fun] at h
  omega
