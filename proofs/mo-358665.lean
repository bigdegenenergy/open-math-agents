import OMAStatements.S_mo_358665
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

open OMA.S_mo_358665
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_358665.main := by
  intro C D _ _ F G adj full faithful reflects
  letI : G.Full := full
  letI : G.Faithful := faithful
  letI : F.ReflectsIsomorphisms := reflects
  letI (X : C) : IsIso (adj.unit.app X) :=
    isIso_of_reflects_iso (adj.unit.app X) F
  exact adj.toEquivalence.isEquivalence_functor
