import OMAStatements.S_mo_296792

open CategoryTheory OMA.S_mo_296792

theorem OMA.solution : type_of% @OMA.S_mo_296792.main := by
  intro X J _ A H B R inc res alg hol h ha hh hr
  haveI : QuasiIso alg := (HomologicalComplex.quasiIso_iff_evaluation alg).2 ha
  haveI : QuasiIso hol := (HomologicalComplex.quasiIso_iff_evaluation hol).2 hh
  haveI : QuasiIso res := (HomologicalComplex.quasiIso_iff_evaluation res).2 hr
  haveI : QuasiIso (inc ≫ hol) := h ▸ ‹QuasiIso alg›
  haveI : QuasiIso inc := quasiIso_of_comp_right inc hol
  infer_instance
