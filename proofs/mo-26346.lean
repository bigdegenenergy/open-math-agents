import OMAStatements.S_mo_26346

open OMA.S_mo_26346

theorem OMA.solution : type_of% @OMA.S_mo_26346.main := by
  intro v f k h hf
  have hlt : v < k + 2 := by omega
  have hltReal : (v : ℝ) < (k : ℝ) + 2 := by exact_mod_cast hlt
  exact (div_lt_one (by positivity)).2 hltReal
