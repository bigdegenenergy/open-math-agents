import OMAStatements.S_mo_76583

open OMA.S_mo_76583
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_76583.main := by
  intro PreY PreX QY QX QCohY QCohX _ _ _ _ _ _ D
  exact ⟨D.colocal ⋙ D.fstar ⋙ D.qX, rfl, fun M => ⟨D.hH0colocal M⟩⟩
