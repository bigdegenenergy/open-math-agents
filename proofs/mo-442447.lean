import OMAStatements.S_mo_442447

open OMA.S_mo_442447

theorem OMA.solution : type_of% @OMA.S_mo_442447.main := by
  change Pbar.card = 3 ∧ ∀ I ∈ Pbar, ∀ J ∈ Pbar, I ⊆ J ∨ J ⊆ I
  decide +kernel
