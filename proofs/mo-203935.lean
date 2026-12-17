import OMAStatements.S_mo_203935

open OMA.S_mo_203935

theorem OMA.solution : type_of% @OMA.S_mo_203935.main := by
  intro Ω _ μ _ X hint hindep hident
  filter_upwards [ProbabilityTheory.strong_law_ae_real X hint hindep hident] with ω hω
  refine hω.congr (fun n => ?_)
  rw [div_eq_inv_mul]
