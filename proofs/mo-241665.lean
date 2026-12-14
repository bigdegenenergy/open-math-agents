import OMAStatements.S_mo_241665
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

open OMA.S_mo_241665

theorem OMA.solution : type_of% @OMA.S_mo_241665.main := by
  intro M _ _ _
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  exact ⟨d, ⟨b.equivFun.toAddEquiv⟩⟩
