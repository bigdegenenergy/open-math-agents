import OMAStatements.S_mo_402815
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module

open OMA.S_mo_402815

theorem OMA.solution : type_of% @OMA.S_mo_402815.main := by
  refine ⟨⟨monTypeEquivalenceMon⟩, ?_⟩
  intro R _
  exact ⟨ModuleCat.monModuleEquivalenceAlgebra⟩
