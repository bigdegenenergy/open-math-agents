import OMAStatements.S_mo_401697
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Adjunction.Limits

open OMA.S_mo_401697
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_401697.main := by
  letI : PreservesLimits nerveFunctor.{0, 0} :=
    nerveAdjunction.rightAdjoint_preservesLimits
  refine ⟨inferInstance, ?_⟩
  intro cartesian
  letI : BraidedCategory Cat.{0, 0} := .ofCartesianMonoidalCategory
  letI : BraidedCategory SSet.{0} := .ofCartesianMonoidalCategory
  exact ⟨Functor.Braided.ofChosenFiniteProducts _⟩
