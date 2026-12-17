import OMAStatements.S_mo_150851

open OMA.S_mo_150851

theorem OMA.solution : type_of% @OMA.S_mo_150851.main := by
  intro α β γ δ mα mβ mγ mδ ξ η κ
  exact ProbabilityTheory.Kernel.comp_assoc ξ η κ
