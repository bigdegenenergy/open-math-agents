import OMAStatements.S_mo_498332

open OMA.S_mo_498332
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ hC hD L R hadj hFull hFaithful
  obtain ⟨adj⟩ := hadj
  have hY (Y : D) : L.obj (R.obj Y) = Y :=
    hD ⟨asIso (adj.counit.app Y)⟩
  refine ⟨⟨hY, ?_, fun X => hY (L.obj X), fun Y => congrArg R.obj (hY Y)⟩, ?_⟩
  · intro a b hab
    exact (hY a).symm.trans ((congrArg L.obj hab).trans (hY b))
  · intro hFullL hFaithfulL X
    exact (hC ⟨asIso (adj.unit.app X)⟩).symm
